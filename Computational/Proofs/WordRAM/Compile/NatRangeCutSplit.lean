/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (`sok_split` runs `sok_walk` and its lemmas at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeCutTac
-- proof-setup: allow-public-import (the part store must be initialized wherever `sok_split` runs)
public meta import Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore
-- proof-setup: allow-public-import (`opIoOk`/`opGenOk`/`opNatDomOk` expose `NatRangePq` constants)
public import Computational.Proofs.WordRAM.Compile.NatRangePq

/-!
# `sok_split`: an `SOK` theorem as a tree of ordinary theorems (`NatRangeCutSplit`)

Untrusted proof automation splitting an `sok_walk` proof into top-level `theorem` parts (dry pass
via `sok_dry_part` to record abstracted subgoal statements, then bottom-up theorem emission via
`sok_stmt%` / `sok_part`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeCutSplit

open Lean Meta Elab Tactic Command
open Computational.Proofs.WordRAM.Compile.NatRangeCutTac (sokComp? normComp walkWith walk letCuts)
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore (SplitCfg PartData partStore
  cfgStore counterStore)

/-- Whether the program of an `SOK` goal is a split node. -/
meta def isNode (g : MVarId) (ls : Bool := false) : MetaM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  let ty ← if (sokComp? ty).isSome then pure ty else whnfR ty
  let some c := sokComp? ty | return false
  let c ← normComp (← instantiateMVars c)
  if ls && c.isAppOf ``ReductionDsl.Comp.ret then return (← letCuts c.appArg!) > 0
  return match c.getAppFn.constName? with
    | some ``ReductionDsl.Comp.bind | some ``ReductionDsl.Comp.ite
    | some ``ReductionDsl.Comp.caseOpt | some ``ReductionDsl.Comp.caseSum
    | some ``ReductionDsl.Comp.findM | some ``ReductionDsl.Comp.anyM
    | some ``ReductionDsl.Comp.mapM | some ``ReductionDsl.Comp.iter
    | some ``ReductionDsl.Comp.foldM => true
    | _ => false

/-- Non-auxiliary local context of `g`, abstracted over by parts. -/
meta def ctxFVars (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let mut fvars := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      if d.isLet then throwError "sok_split: `let` in the local context is not supported"
      fvars := fvars.push d.toExpr
  return fvars

/-- Defer a goal to a fresh metavariable during the discarded statement phase. -/
meta def defer (g : MVarId) : MetaM Unit := do g.assign (← mkFreshExprMVar (← g.getType))

/-- Tactic form of `defer` for the statement phase. -/
elab "sok_dry" : tactic => do defer (← getMainGoal)

/-- Statement step for one part: take one walk step with side goals deferred and record children. -/
meta def dryStep (cfg : SplitCfg) (pd : PartData) : TermElabM (Array (Name × PartData)) := do
  let m ← mkFreshExprMVar pd.type
  let (_, g) ← m.mvarId!.introNP pd.nIntro
  let gs ← if pd.depth == 0 then Tactic.run g (evalTactic cfg.pre) else pure [g]
  let kids ← IO.mkRef (#[] : Array (Name × PartData))
  let dry ← `(tactic| sok_dry)
  let child (B N e : Term) (g' : MVarId) : TacticM Unit := do
    if pd.depth < cfg.maxDepth && (← isNode g' cfg.letSplit) then
      let k ← counterStore.modifyGet fun cs =>
        let k := (cs.find? pd.root).getD 0; (k, cs.insert pd.root (k + 1))
      let nm := pd.root.str s!"part{k}"
      let fvars ← ctxFVars g'
      let T' ← g'.withContext do instantiateMVars (← mkForallFVars fvars (← g'.getType))
      if T'.hasMVar || T'.hasLevelParam then
        throwError "sok_split: part statement has metavariables or universe parameters{indentExpr T'}"
      let kd : PartData :=
        { type := T', nIntro := fvars.size, B, N, e, depth := pd.depth + 1,
          root := pd.root, children := #[] }
      kids.modify (·.push (nm, kd))
    defer g'
  for g in gs do
    discard <| Tactic.run g
      (walkWith cfg.H cfg.hH cfg.cap dry dry dry child pd.B pd.N pd.e g cfg.letSplit)
  kids.get

/-- Internal statement step command emitted by `sok_split`. -/
syntax (name := sokDryPartCmd) "sok_dry_part " ident : command

/-- Elaborator for `sok_dry_part`. -/
@[command_elab sokDryPartCmd] meta def elabSokDryPart : CommandElab := fun stx => do
  let nm := stx[1].getId
  let some pd := (← partStore.get).find? nm | throwError "sok_dry_part: unknown part {nm}"
  let some cfg := (← cfgStore.get).find? pd.root | throwError "sok_dry_part: unknown root {pd.root}"
  let kids ← liftTermElabM <| withEnableInfoTree false <| dryStep cfg pd
  partStore.modify fun ps =>
    (kids.foldl (fun ps (k, kd) => ps.insert k kd) ps).insert nm { pd with children := kids.map (·.1) }

/-- `sok_stmt% n`: the recorded statement of part `n`. -/
elab "sok_stmt% " id:ident : term => do
  let some pd := (← partStore.get).find? id.getId
    | throwError "sok_stmt%: unknown part {id.getId}"
  return pd.type

/-- `sok_part n`: prove the recorded statement of part `n`. -/
elab "sok_part " id:ident : tactic => do
  let some pd := (← partStore.get).find? id.getId | throwError "sok_part: unknown part {id.getId}"
  let some cfg := (← cfgStore.get).find? pd.root | throwError "sok_part: unknown root {pd.root}"
  let stage ← IO.mkRef "intro"
  tryCatchRuntimeEx (do
    let (_, g) ← (← getMainGoal).introNP pd.nIntro
    stage.set "pre"
    let gs ← if pd.depth == 0 then g.withContext do setGoals [g]; evalTactic cfg.pre; getGoals
      else pure [g]
    let idx ← IO.mkRef 0
    let child (B N e : Term) (g' : MVarId) : TacticM Unit := do
      stage.set "isNode"
      if pd.depth < cfg.maxDepth && (← isNode g' cfg.letSplit) then
        let i ← idx.modifyGet fun i => (i, i + 1)
        let some cn := pd.children[i]? | throwError "sok_part: more child parts than recorded"
        g'.withContext do
          let c := mkAppN (mkConst cn) (← ctxFVars g')
          stage.set s!"isDefEq {cn}"
          unless ← withReducible (isDefEq (← inferType c) (← g'.getType)) do
            throwError "sok_part: child part {cn} does not match its subgoal:\
              {indentExpr (← inferType c)}\nvs{indentExpr (← g'.getType)}"
          g'.assign c; stage.set s!"after child {cn}"
      else
        stage.set "inline walk"
        walk cfg.H cfg.hH cfg.cap B N e cfg.leaf cfg.cond cfg.caps g' cfg.letSplit
        stage.set "inline walk done"
    for g in gs do
      stage.set "walkWith"
      g.withContext <|
        walkWith cfg.H cfg.hH cfg.cap cfg.leaf cfg.cond cfg.caps child pd.B pd.N pd.e g cfg.letSplit
    stage.set "end"
    unless (← idx.get) == pd.children.size do
      throwError "sok_part: fewer child parts than recorded"
    setGoals []) fun ex => do
    throwError "sok_part {id.getId}: runtime exception at stage {← stage.get}:\n{ex.toMessageData}"

/-- `sok_split name binders : statement sok_pre tac sok_with H hH cap B N e using leaf ; [cond] ;
caps sok_depth D [let_split]`. -/
syntax (name := sokSplitCmd) (docComment)? "sok_split " ident (ppSpace bracketedBinder)*
  " : " term " sok_pre " tactic " sok_with " term:max term:max term:max term:max term:max
  term:max " using " tactic " ; " (tactic)? " ; " tactic " sok_depth " num (" let_split")? : command

/-- The `cond` slot of `sok_split`, or a failing placeholder when empty. -/
meta def condOr (s : Syntax) : CommandElabM (TSyntax `tactic) :=
  if s.isNone then `(tactic| fail "sok_split: a cond side goal arose, but the cond slot is empty")
  else pure ⟨s[0]⟩

/-- Elaborator for `sok_split`. -/
@[command_elab sokSplitCmd] meta def elabSokSplit : CommandElab := fun stx => do
  let doc? := stx[0].getOptional?
  let id := stx[2]; let bs := stx[3].getArgs; let ty : Term := ⟨stx[5]⟩
  let some d := stx[22].isNatLit? | throwError "sok_split: depth must be a numeral"
  let cfg : SplitCfg :=
    { pre := ⟨stx[7]⟩, H := ⟨stx[9]⟩, hH := ⟨stx[10]⟩, cap := ⟨stx[11]⟩,
      leaf := ⟨stx[16]⟩, cond := ← condOr stx[18], caps := ⟨stx[20]⟩, maxDepth := d,
      letSplit := !stx[23].isNone }
  let B : Term := ⟨stx[12]⟩; let N : Term := ⟨stx[13]⟩; let e : Term := ⟨stx[14]⟩
  let root := (← getCurrNamespace) ++ id.getId
  cfgStore.modify (·.insert root cfg)
  counterStore.modify (·.insert root 0)
  let (T, n) ← liftTermElabM <| withEnableInfoTree false do
    Term.elabBinders bs fun xs => do
      let t ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let T ← instantiateMVars (← mkForallFVars xs t)
      if T.hasMVar || T.hasLevelParam then
        throwError "sok_split: statement has metavariables or universe parameters"
      return (T, xs.size)
  partStore.modify (·.insert root
    { type := T, nIntro := n, B, N, e, depth := 0, root, children := #[] })
  let mut order : Array Name := #[]
  let mut todo : List Name := [root]
  while !todo.isEmpty do
    let nm := todo.head!; todo := todo.tail!; order := order.push nm
    elabCommand (← `(command| sok_dry_part $(mkIdent nm)))
    let some pd := (← partStore.get).find? nm | throwError "sok_split: lost part {nm}"
    todo := pd.children.toList ++ todo
  for nm in order.reverse do
    let nmId := mkIdent (`_root_ ++ nm); let key := mkIdent nm
    if nm == root then
      match doc? with
      | some doc => elabCommand (← `(command| $(⟨doc⟩):docComment theorem $nmId :
          sok_stmt% $key := by sok_part $key))
      | none => elabCommand (← `(command| theorem $nmId : sok_stmt% $key := by sok_part $key))
    else
      elabCommand (← `(command| theorem $nmId : sok_stmt% $key := by sok_part $key))

/-! ## Uniform `USOK` / `UEOK` closed-`Nat`, `pqAtomicOps`, and MetaM utilities -/

open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Expr Iface Ty Var pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB)
open Computational.Proofs.WordRAM.Compile.NatRangePq (isLenOp pbW pqOpHooks pqOpHooks_opIo)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif Ty.maxW Ty.natFree)
open Computational.Proofs.WordRAM.Compile.NatRangeCutTac (UEOK USOK ueok_add ueok_and ueok_anyB
  ueok_anyB_same ueok_bool ueok_eqN ueok_inl ueok_inr ueok_len ueok_lt ueok_nat ueok_nat_self
  ueok_nil ueok_none ueok_not ueok_sub ueok_unit ueok_var usok_anyM usok_anyM_same usok_ret)

theorem le_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem add_le_add_of_ble (x : Nat) {a b : Nat} (h : Nat.ble a b = true) : x + a ≤ x + b :=
  Nat.add_le_add_left (Nat.le_of_ble_eq_true h) x

theorem add_le_of_le_ble {x y a b : Nat} (hxy : x ≤ y) (h : Nat.ble a b = true) : x + a ≤ y + b :=
  Nat.add_le_add hxy (Nat.le_of_ble_eq_true h)

theorem add_lit_le_add (x a k c : Nat) (h : Nat.ble (a + k) c = true) : x + a + k ≤ x + c := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true h) x

theorem add_lit_le_add2 (x a k1 k2 c : Nat) (h : Nat.ble (a + k1 + k2) c = true) :
    x + a + k1 + k2 ≤ x + c := by
  have := Nat.le_of_ble_eq_true h; omega

theorem lit_add_le_add (k x a c : Nat) (h : Nat.ble (k + a) c = true) : k + (x + a) ≤ x + c := by
  have := Nat.le_of_ble_eq_true h; omega

theorem loop_add_le {X Z o d M c0 lim c : Nat} (hlim : X + lim ≤ Z) (ho : o + d ≤ M * d)
    (hcd : Nat.ble c d = true) (hsum : Nat.ble (c0 + M * d) lim = true) :
    (X + c0) + o + c ≤ Z := by
  have := Nat.le_of_ble_eq_true hcd; have := Nat.le_of_ble_eq_true hsum; omega

theorem loop_base_le {Y X c0 o c : Nat} (hYX : Y ≤ X) : Y ≤ (X + c0) + o + c := by omega

theorem loop_end_le {X c0 M d c' : Nat} (h : Nat.ble (c0 + M * d) c' = true) :
    (X + c0) + M * d ≤ X + c' := by
  have := Nat.le_of_ble_eq_true h; omega

@[expose] def tyNoNatList : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool => true
  | .nat | .list _ => false
  | .opt t | .tbl t => tyNoNatList t
  | .prod t u | .sum t u => tyNoNatList t && tyNoNatList u

@[expose] def tyNoList : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool | .nat => true
  | .list _ => false
  | .opt t | .tbl t => tyNoList t
  | .prod t u | .sum t u => tyNoList t && tyNoList u

theorem fitB_unif_of_noNatList (cap : pqAtomicSig.Base → Nat → Nat) (B N : Nat) :
    ∀ (t : Ty pqAtomicSig), tyNoNatList t = true → fitB t (Shp.unif cap B N t) ≤ B
  | .base _, _ => Nat.le_refl B
  | .unit, _ | .bool, _ => Nat.zero_le B
  | .nat, h | .list _, h => by cases h
  | .opt t, h | .tbl t, h => fitB_unif_of_noNatList cap B N t h
  | .prod t u, h | .sum t u, h => by
      simp only [tyNoNatList, Bool.and_eq_true] at h
      exact Nat.max_le.2 ⟨fitB_unif_of_noNatList cap B N t h.1, fitB_unif_of_noNatList cap B N u h.2⟩

theorem fitB_unif_of_noList (cap : pqAtomicSig.Base → Nat → Nat) (B N M : Nat)
    (hB : B ≤ M) (hN : _root_.ReductionDsl.bits N ≤ M) :
    ∀ (t : Ty pqAtomicSig), tyNoList t = true → fitB t (Shp.unif cap B N t) ≤ M
  | .base _, _ => hB
  | .unit, _ | .bool, _ => Nat.zero_le M
  | .nat, _ => hN
  | .list _, h => by cases h
  | .opt t, h | .tbl t, h => fitB_unif_of_noList cap B N M hB hN t h
  | .prod t u, h | .sum t u, h => by
      simp only [tyNoList, Bool.and_eq_true] at h
      exact Nat.max_le.2 ⟨fitB_unif_of_noList cap B N M hB hN t h.1,
        fitB_unif_of_noList cap B N M hB hN u h.2⟩

@[expose] def tyIoLin : Ty pqAtomicSig → Option (Nat × Nat)
  | .base (.pbytes wd) | .base (.bytes wd) => some ((wd.val + 31) / 32, 1)
  | .base .pu32 | .base .u8 | .base .u32 | .base .u64 | .base .bv128 | .base .bv256 | .base .pt =>
      some (0, 1)
  | .base .plain | .base (.fin _) => some (1, 1)
  | .base .bv512 | .base .pk | .base .idKey => some (0, 2)
  | .base .ghostSt | .base .binSt => none
  | .unit | .bool => some (0, 1)
  | .nat => some (1, 1)
  | .opt t => (tyIoLin t).map fun (s, c) => (s, c + 1)
  | .prod t u => match tyIoLin t, tyIoLin u with
      | some (s1, c1), some (s2, c2) => some (s1 + s2, c1 + c2 + 1)
      | _, _ => none
  | .sum t u => match tyIoLin t, tyIoLin u with
      | some (s1, c1), some (s2, c2) => some (max s1 s2, max c1 c2 + 1)
      | _, _ => none
  | .list _ => none
  | .tbl _ => some (0, 0)

private theorem div32_le_mul_ceil (wd W : Nat) : (wd * W + 31) / 32 ≤ ((wd + 31) / 32) * W := by
  have h1 : wd ≤ 32 * ((wd + 31) / 32) := by omega
  have h2 : wd * W + 31 ≤ 32 * (((wd + 31) / 32) * W) + 31 := by
    have := Nat.mul_le_mul_right W h1; rw [Nat.mul_assoc] at this; omega
  exact Nat.le_trans (Nat.div_le_div_right h2) (by omega)

theorem tyIoCap_le_lin : ∀ (t : Ty pqAtomicSig) (W s c : Nat),
    tyIoLin t = some (s, c) → t.ioCap W ≤ s * W + c
  | .base b, W, s, c, h => by
      cases b with
      | pbytes wd | bytes wd =>
          simp only [tyIoLin, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp only [Ty.ioCap, AtomicSort.ioCap]; have := div32_le_mul_ceil wd.val W; omega
      | ghostSt | binSt => cases h
      | pu32 | u8 | u32 | u64 | bv128 | bv256 | pt | plain | bv512 | pk | idKey | fin _ =>
          simp only [tyIoLin, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp only [Ty.ioCap, AtomicSort.ioCap]; omega
  | .unit, _, _, _, h | .bool, _, _, _, h => by
      simp only [tyIoLin, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp [Ty.ioCap]
  | .nat, W, _, _, h => by
      simp only [tyIoLin, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Ty.ioCap]; omega
  | .opt t, W, s, c, h => by
      simp only [tyIoLin] at h
      cases ht : tyIoLin t with
      | none => simp [ht] at h
      | some sc =>
          simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; have ih := tyIoCap_le_lin t W sc.1 sc.2 ht
          simp only [Ty.ioCap]; omega
  | .prod t u, W, s, c, h => by
      simp only [tyIoLin] at h
      cases ht : tyIoLin t with
      | none => simp [ht] at h
      | some sc1 =>
          cases hu : tyIoLin u with
          | none => simp [ht, hu] at h
          | some sc2 =>
              simp only [ht, hu, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              have ih1 := tyIoCap_le_lin t W sc1.1 sc1.2 ht; have ih2 := tyIoCap_le_lin u W sc2.1 sc2.2 hu
              simp only [Ty.ioCap]; rw [Nat.add_mul]; omega
  | .sum t u, W, s, c, h => by
      simp only [tyIoLin] at h
      cases ht : tyIoLin t with
      | none => simp [ht] at h
      | some sc1 =>
          cases hu : tyIoLin u with
          | none => simp [ht, hu] at h
          | some sc2 =>
              simp only [ht, hu, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              have ih1 := tyIoCap_le_lin t W sc1.1 sc1.2 ht; have ih2 := tyIoCap_le_lin u W sc2.1 sc2.2 hu
              have hm1 : sc1.1 * W ≤ max sc1.1 sc2.1 * W := Nat.mul_le_mul_right W (Nat.le_max_left _ _)
              have hm2 : sc2.1 * W ≤ max sc1.1 sc2.1 * W := Nat.mul_le_mul_right W (Nat.le_max_right _ _)
              simp only [Ty.ioCap]; omega
  | .list _, _, _, _, h => by cases h
  | .tbl _, _, _, _, h => by
      simp only [tyIoLin, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp [Ty.ioCap]

@[expose] def opIoOk (o : AtomicPureOp) : Bool :=
  match tyIoLin (pqAtomicOps.dom o), tyIoLin (pqAtomicOps.cod o) with
  | some (s1, c1), some (s2, c2) =>
      Nat.ble (s1 + s2) 99 && Nat.ble (c1 + c2 + s2 * pqAtomicOps.cost o) 67108864
  | _, _ => false

theorem opIo_le_100Bm (cap : pqAtomicSig.Base → Nat → Nat) {o : AtomicPureOp}
    (ho : opIoOk o = true) {s : Shp (pqAtomicOps.dom o)} {Bm : Nat}
    (h67 : 67108864 ≤ Bm) (hf : fitB _ s ≤ Bm) :
    (pqOpHooks cap).opIo o s ≤ 100 * Bm := by
  rw [pqOpHooks_opIo]; simp only [opIoOk] at ho
  cases hd : tyIoLin (pqAtomicOps.dom o) with
  | none => simp [hd] at ho
  | some sc1 =>
      cases hc : tyIoLin (pqAtomicOps.cod o) with
      | none => simp [hd, hc] at ho
      | some sc2 =>
          simp only [hd, hc, Bool.and_eq_true] at ho
          have hs : sc1.1 + sc2.1 ≤ 99 := Nat.le_of_ble_eq_true ho.1
          have hco : sc1.2 + sc2.2 + sc2.1 * pqAtomicOps.cost o ≤ 67108864 := Nat.le_of_ble_eq_true ho.2
          have h1 := tyIoCap_le_lin _ (fitB _ s) sc1.1 sc1.2 hd
          have h2 := tyIoCap_le_lin _ (fitB _ s + pqAtomicOps.cost o) sc2.1 sc2.2 hc
          have h1' : sc1.1 * fitB _ s ≤ sc1.1 * Bm := Nat.mul_le_mul_left _ hf
          have h2' : sc2.1 * (fitB _ s + pqAtomicOps.cost o) ≤ sc2.1 * Bm + sc2.1 * pqAtomicOps.cost o := by
            rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hf) _
          have hsum : (sc1.1 + sc2.1) * Bm ≤ 99 * Bm := Nat.mul_le_mul_right Bm hs
          rw [Nat.add_mul] at hsum; omega

@[expose] def opGenOk (o : AtomicPureOp) : Bool :=
  !isLenOp o && tyNoNatList (pqAtomicOps.dom o) && Ty.natFree (pqAtomicOps.cod o) &&
    Nat.ble (Ty.maxW pbW (pqAtomicOps.cod o)) 65536 && opIoOk o

@[expose] def opNatDomOk (o : AtomicPureOp) : Bool :=
  !isLenOp o && tyNoList (pqAtomicOps.dom o) && Ty.natFree (pqAtomicOps.cod o) &&
    Nat.ble (Ty.maxW pbW (pqAtomicOps.cod o)) 65536 && opIoOk o

section AtWrappers
variable {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
  {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}

theorem ueok_var_at (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (Γ : List (Ty pqAtomicSig)) (t : Ty pqAtomicSig)
    (B N : Nat) (v : Var Γ t) : UEOK w enc cap B N (.var (O := pqAtomicOps) v) B N := ueok_var v

theorem ueok_unit_at (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (Γ : List (Ty pqAtomicSig)) (B N : Nat) :
    UEOK w enc cap B N (.unit : Expr pqAtomicOps Γ .unit) B N := ueok_unit

theorem ueok_bool_at (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (Γ : List (Ty pqAtomicSig)) (B N : Nat) (x : Bool) :
    UEOK w enc cap B N (.bool x : Expr pqAtomicOps Γ .bool) B N := ueok_bool x

theorem ueok_none_at (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (Γ : List (Ty pqAtomicSig)) (t : Ty pqAtomicSig) (B N : Nat) :
    UEOK w enc cap B N (.none : Expr pqAtomicOps Γ (.opt t)) B N := ueok_none

theorem ueok_nil_at (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (Γ : List (Ty pqAtomicSig)) (t : Ty pqAtomicSig) (B N : Nat) :
    UEOK w enc cap B N (.nil : Expr pqAtomicOps Γ (.list t)) B N := ueok_nil

theorem ueok_nat_self_at (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (Γ : List (Ty pqAtomicSig)) (B N n : Nat)
    (hf : MainSecurity.Fits w n) : UEOK w enc cap B N (.nat n : Expr pqAtomicOps Γ .nat) B n :=
  ueok_nat_self n hf

theorem ueok_nat_at (w : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (Γ : List (Ty pqAtomicSig)) (B N n : Nat)
    (hf : MainSecurity.Fits w n) (hle : n ≤ N) :
    UEOK w enc cap B N (.nat n : Expr pqAtomicOps Γ .nat) B N := ueok_nat n hf hle

theorem ueok_add_at {Γ : List (Ty pqAtomicSig)} {B N Ba Na Bb Nb N' : Nat}
    {a b : Expr pqAtomicOps Γ .nat} (ha : UEOK w enc cap B N a Ba Na)
    (hb : UEOK w enc cap B N b Bb Nb) (hf : MainSecurity.Fits w (Na + Nb)) (hle : Na + Nb ≤ N') :
    UEOK w enc cap B N (.add a b) B N' := ueok_add ha hb hf hle

theorem ueok_sub_at {Γ : List (Ty pqAtomicSig)} {B N Ba Bb Nb N' : Nat}
    {a b : Expr pqAtomicOps Γ .nat} (ha : UEOK w enc cap B N a Ba N')
    (hb : UEOK w enc cap B N b Bb Nb) : UEOK w enc cap B N (.sub a b) B N' := ueok_sub ha hb

theorem ueok_len_at {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {B N Bl N' : Nat}
    {l : Expr pqAtomicOps Γ (.list t)} (hl : UEOK w enc cap B N l Bl N') :
    UEOK w enc cap B N (.len l) B N' := ueok_len hl

theorem ueok_lt_at {Γ : List (Ty pqAtomicSig)} {B N Ba Na Bb Nb : Nat}
    {a b : Expr pqAtomicOps Γ .nat} (ha : UEOK w enc cap B N a Ba Na)
    (hb : UEOK w enc cap B N b Bb Nb) : UEOK w enc cap B N (.lt a b) B N := ueok_lt ha hb

theorem ueok_eqN_at {Γ : List (Ty pqAtomicSig)} {B N Ba Na Bb Nb : Nat}
    {a b : Expr pqAtomicOps Γ .nat} (ha : UEOK w enc cap B N a Ba Na)
    (hb : UEOK w enc cap B N b Bb Nb) : UEOK w enc cap B N (.eqN a b) B N := ueok_eqN ha hb

theorem ueok_and_at {Γ : List (Ty pqAtomicSig)} {B N Ba Na Bb Nb : Nat}
    {a b : Expr pqAtomicOps Γ .bool} (ha : UEOK w enc cap B N a Ba Na)
    (hb : UEOK w enc cap B N b Bb Nb) : UEOK w enc cap B N (.and a b) B N := ueok_and ha hb

theorem ueok_not_at {Γ : List (Ty pqAtomicSig)} {B N Ba Na : Nat}
    {a : Expr pqAtomicOps Γ .bool} (ha : UEOK w enc cap B N a Ba Na) :
    UEOK w enc cap B N (.not a) B N := ueok_not ha

theorem ueok_inl_at {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (u : Ty pqAtomicSig)
    {B N B' N' : Nat} {a : Expr pqAtomicOps Γ t} (ha : UEOK w enc cap B N a B' N') :
    UEOK w enc cap B N (.inl (u := u) a) B' N' := ueok_inl ha

theorem ueok_inr_at {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig) {u : Ty pqAtomicSig}
    {B N B' N' : Nat} {a : Expr pqAtomicOps Γ u} (ha : UEOK w enc cap B N a B' N') :
    UEOK w enc cap B N (.inr (t := t) a) B' N' := ueok_inr ha

theorem ueok_anyB_same_at {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {B N Bp Np : Nat}
    (K : Nat) {l : Expr pqAtomicOps Γ (.list t)} {p : Expr pqAtomicOps (t :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : UEOK w enc cap B N l B N) (hp : UEOK w enc cap B N p Bp Np) :
    UEOK w enc cap B N (.anyB K l p) B N := ueok_anyB_same K hK hl hp

theorem ueok_anyB_at (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {B N B₁ N₁ Bp Np : Nat} (K : Nat)
    {l : Expr pqAtomicOps Γ (.list t)} {p : Expr pqAtomicOps (t :: Γ) .bool}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hp : UEOK w enc cap B₁ N₁ p Bp Np) :
    UEOK w enc cap B N (.anyB K l p) B N := ueok_anyB hm K hB hN hK hl hp

theorem usok_ret_at {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (A : AnsPred I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {B N B' N' : Nat} {e : Expr pqAtomicOps Γ t}
    (he : UEOK w enc cap B N e B' N') : USOK w enc A cap B N (.ret e) B' N' := usok_ret he

theorem usok_anyM_same_at {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} {B N Bp Np : Nat} (K : Nat)
    {l : Expr pqAtomicOps Γ (.list a)} {p : Comp pqAtomicOps I (a :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : UEOK w enc cap B N l B N) (hp : USOK w enc A cap B N p Bp Np) :
    USOK w enc A cap B N (.anyM K l p) B N := usok_anyM_same K hK hl hp

theorem usok_anyM_at {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {B N B₁ N₁ Bp Np : Nat} (K : Nat) {l : Expr pqAtomicOps Γ (.list a)}
    {p : Comp pqAtomicOps I (a :: Γ) .bool} (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hp : USOK w enc A cap B₁ N₁ p Bp Np) :
    USOK w enc A cap B N (.anyM K l p) B N := usok_anyM hm K hB hN hK hl hp

end AtWrappers

meta def rflBoolTrue : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

meta def mkBle (a b : Nat) : MetaM Lean.Expr := do
  if a > b then throwError "usok_arm: closed Nat inequality {a} ≤ {b} failed"
  if a == b then return mkApp (mkConst ``Nat.le_refl) (mkNatLit a)
  return mkApp3 (mkConst ``le_ble) (mkNatLit a) (mkNatLit b) rflBoolTrue

meta partial def natExprLit? (e : Lean.Expr) : MetaM (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  if let some n := e.nat? then return some n
  let e' ← whnf e
  if let some n := e'.rawNatLit? then return some n
  if let some n := e'.nat? then return some n
  if e'.isConstOf ``Nat.zero then return some 0
  if e'.isAppOfArity ``Nat.succ 1 then
    return (← natExprLit? e'.appArg!).map (· + 1)
  return none

meta def mkAddNat (base : Lean.Expr) (c : Nat) : MetaM Lean.Expr :=
  mkAppM ``HAdd.hAdd #[base, mkNatLit c]

meta def mkAddLeAdd (base : Lean.Expr) (a b : Nat) : MetaM Lean.Expr := do
  if a > b then throwError "usok_arm: offset {a} ≤ {b} failed"
  if a == b then return mkApp (mkConst ``Nat.le_refl) (← mkAddNat base a)
  return mkApp4 (mkConst ``add_le_add_of_ble) base (mkNatLit a) (mkNatLit b) rflBoolTrue

meta def evalNatConst (e : Lean.Expr) : MetaM Nat := do
  let some k ← natExprLit? e | throwError "usok_arm: expected closed Nat, got{indentExpr e}"
  return k

meta def evalBoolConst (e : Lean.Expr) : MetaM Bool := do
  let e' ← whnf e
  if e'.isConstOf ``Bool.true then return true
  if e'.isConstOf ``Bool.false then return false
  throwError "usok_arm: expected closed Bool, got{indentExpr e}"

meta def eqnStepRhs? (n : Name) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some eqns ← getEqnsFor? n | return none
  for eqn in eqns do
    let info ← getConstInfo eqn
    let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
    let (_, _, ty) ← forallMetaTelescopeReducing (info.type.instantiateLevelParams info.levelParams lvls)
    let some (_, lhs, rhs) := ty.eq? | continue
    if ← withReducible (isDefEq lhs e) then
      let rhs ← instantiateMVars rhs
      if !rhs.hasExprMVar then return some rhs
  return none

meta structure BaseInfo where
  baseB : Lean.Expr
  baseN : Lean.Expr
  slack : Nat
  mkLeBm : Nat → MetaM Lean.Expr
  mkLeNm : Nat → MetaM Lean.Expr
  mkBkLe : Nat → MetaM Lean.Expr
  mkNkLe : Nat → MetaM Lean.Expr
  mkLeNk67 : Nat → MetaM Lean.Expr
  mkBLeN : Nat → Nat → MetaM Lean.Expr

meta inductive OutB where
  | off (cB cN : Nat)
  | lit (cB k : Nat)
  | nm

meta def unfoldToHead (stops : List Name) (extraStop : Lean.Expr → Bool := fun _ => false)
    (opExprName : Name := .anonymous) (e : Lean.Expr) : MetaM Lean.Expr :=
  go 200 e
where
  go : Nat → Lean.Expr → MetaM Lean.Expr
  | 0, e => throwError "usok_arm: unfoldToHead fuel exhausted on{indentExpr e}"
  | fuel + 1, e => do
    let e := e.cleanupAnnotations.headBeta
    if extraStop e then return e
    if let some n := e.getAppFn.constName? then
      if stops.contains n then return e
    let e1 ← whnfCore e
    if e1 != e then return ← go fuel e1
    if let some n := e.getAppFn.constName? then
      if let some eqns ← getEqnsFor? n then
        if eqns.size > 1 then
          let args := e.getAppArgs
          if !args.isEmpty then
            let e' ←
              if n == opExprName && args.size ≥ 2 then
                let o' ← whnf args[args.size - 2]!
                pure (mkAppN e.getAppFn (args.set! (args.size - 2) o'))
              else
                let last' ← go fuel args.back!
                pure (mkAppN e.getAppFn (args.set! (args.size - 1) last'))
            if let some rhs ← eqnStepRhs? n e' then
              return ← go fuel rhs
            let e'' ← whnf e'
            if e'' != e then return ← go fuel e''
            return e'
      if let some e2 ← unfoldDefinition? e then
        if e2 != e then return ← go fuel e2
      if let some (.recInfo ri) := (← getEnv).find? n then
        let args := e.getAppArgs
        if ri.getMajorIdx < args.size then
          let major := args[ri.getMajorIdx]!
          let major' ← whnf major
          if major' != major then
            let e'' ← whnfCore (mkAppN e.getAppFn (args.set! ri.getMajorIdx major'))
            if e'' != e then return ← go fuel e''
    if e.isProj then
      let s := e.projExpr!
      let s' ← whnf s
      if s' != s then
        let e'' ← whnfCore (e.updateProj! s')
        if e'' != e then return ← go fuel e''
    let e3 ← whnf e
    if e3 != e then return ← go fuel e3
    return e

end Computational.Proofs.WordRAM.Compile.NatRangeCutSplit
