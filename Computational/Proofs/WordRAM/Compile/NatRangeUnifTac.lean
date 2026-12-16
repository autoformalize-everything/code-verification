/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif  -- proof-setup: allow-public-import

/-!
# `unif_close`: closing `NatRange` residuals against uniform shapes
-/

open Computational.Proofs.WordRAM.Compile.NatRange (Caps Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (caps_of_le ofB_le_unif unif_mono zero_le_unif)
open ReductionDsl (Sig Ty)

public section

namespace Computational.Proofs.WordRAM.Compile.NatRangeUnifTac

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif Ty.maxW Ty.natFree)

variable {S : Sig} (cap : S.Base → Nat → Nat) {B n : Nat}

theorem le_unif_base {b : S.Base} {a : Shp (.base b)} (h1 : (show Nat × Nat from a).1 ≤ B)
    (h2 : (show Nat × Nat from a).2 ≤ cap b B) :
    Shp.Le (.base b) a (Shp.unif cap B n (.base b)) := ⟨h1, h2⟩

theorem le_unif_nat {a : Shp (S := S) .nat} (h : (show Nat from a) ≤ n) :
    Shp.Le .nat a (Shp.unif cap B n .nat) := h

theorem le_unif_unit {a : Shp (S := S) .unit} :
    Shp.Le .unit a (Shp.unif cap B n .unit) := trivial

theorem le_unif_bool {a : Shp (S := S) .bool} :
    Shp.Le .bool a (Shp.unif cap B n .bool) := trivial

theorem le_unif_opt {t : Ty S} {a : Shp (.opt t)} (h : Shp.Le t a (Shp.unif cap B n t)) :
    Shp.Le (.opt t) a (Shp.unif cap B n (.opt t)) := h

theorem le_unif_tbl {t : Ty S} {a : Shp (.tbl t)} (h : Shp.Le t a (Shp.unif cap B n t)) :
    Shp.Le (.tbl t) a (Shp.unif cap B n (.tbl t)) := h

theorem le_unif_prod {t u : Ty S} {a : Shp (.prod t u)}
    (h1 : Shp.Le t (show Shp t × Shp u from a).1 (Shp.unif cap B n t))
    (h2 : Shp.Le u (show Shp t × Shp u from a).2 (Shp.unif cap B n u)) :
    Shp.Le (.prod t u) a (Shp.unif cap B n (.prod t u)) := ⟨h1, h2⟩

theorem le_unif_sum {t u : Ty S} {a : Shp (.sum t u)}
    (h1 : Shp.Le t (show Shp t × Shp u from a).1 (Shp.unif cap B n t))
    (h2 : Shp.Le u (show Shp t × Shp u from a).2 (Shp.unif cap B n u)) :
    Shp.Le (.sum t u) a (Shp.unif cap B n (.sum t u)) := ⟨h1, h2⟩

theorem le_unif_list {t : Ty S} {a : Shp (.list t)}
    (h1 : (show Nat × Shp t from a).1 ≤ n)
    (h2 : Shp.Le t (show Nat × Shp t from a).2 (Shp.unif cap B n t)) :
    Shp.Le (.list t) a (Shp.unif cap B n (.list t)) := ⟨h1, h2⟩

theorem caps_via_unif (w : Nat) {Bm Nm : Nat}
    (hCM : ∀ t : Ty S, Caps w t (Shp.unif cap Bm Nm t))
    (t : Ty S) (s : Shp t) (h : Shp.Le t s (Shp.unif cap Bm Nm t)) : Caps w t s :=
  caps_of_le w t s _ h (hCM t)

theorem caps_via_unifW (w : Nat) {Bm Nm : Nat} {bw : S.Base → Nat} {K : Nat}
    (hCM : ∀ t : Ty S, Ty.maxW bw t ≤ K → Caps w t (Shp.unif cap Bm Nm t))
    (t : Ty S) (s : Shp t) (hK : Ty.maxW bw t ≤ K)
    (h : Shp.Le t s (Shp.unif cap Bm Nm t)) : Caps w t s :=
  caps_of_le w t s _ h (hCM t hK)

theorem unif_mono' (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {B B' n n' : Nat} (t : Ty S)
    (hB : B ≤ B') (hn : n ≤ n') :
    Shp.Le t (Shp.unif cap B n t) (Shp.unif cap B' n' t) :=
  unif_mono cap hm hB hn t

theorem ofB_le_unif' (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {B' B n : Nat} (t : Ty S)
    (ht : Ty.natFree t = true) (hB : B' ≤ B) (hn : B' ≤ n) :
    Shp.Le t (NatRangeHooks.ofB cap B' t) (Shp.unif cap B n t) :=
  ofB_le_unif cap hm hB hn t ht

theorem cap_le (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {b : S.Base} {B B' : Nat}
    (h : B ≤ B') : cap b B ≤ cap b B' := hm b B B' h

namespace NatrUnif

open Lean Meta Elab Tactic

structure Cfg where
  cap : Expr
  hm : Expr
  hCM : Expr
  hCMW : Bool := false
  Bm : Expr
  Nm : Expr
  hL : Expr
  simpIds : Array Ident
  fvars : Array FVarId := #[]
  leafCache : IO.Ref (Std.HashMap Expr Expr)
  leCache : IO.Ref (Std.HashMap (Expr × Nat) (Option Expr))

@[expose] meta def shapeHeads : List Name :=
  [``Computational.Proofs.WordRAM.Compile.NatRange.Shp.max,
   ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero,
   ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif,
   ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB]

@[expose] meta def fieldOfCtor? (x : Expr) (i : Nat) : MetaM (Option Expr) := do
  let .const c _ := x.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  let args := x.getAppArgs
  if args.size == ci.numParams + ci.numFields && i < ci.numFields then
    return some args[ci.numParams + i]!
  return none

@[expose] meta def normGoal (g : MVarId) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  let ty' ← Meta.transform ty (post := fun e => do
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
    if e.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get then
      if let some e1 ← unfoldDefinition? e then
        let e2 ← whnfCore e1
        if e2 != e then return .visit e2
    if let .proj sn i s := e then
      if sn != ``Prod then
        if let some f := (getStructureFields (← getEnv) sn)[i]? then
          let e' ← mkProjection s f
          if e' != e then return .done e'
    if e.isProj || e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      let e' ← whnfR e
      if e' != e then return .visit e'
      let x := if e.isProj then e.projExpr! else e.appArg!
      if shapeHeads.any (x.isAppOf ·) then
        let i := if e.isProj then e.projIdx! else if e.isAppOfArity ``Prod.fst 3 then 0 else 1
        if let some f ← fieldOfCtor? (← whnfD x) i then return .visit f
    return .continue)
  if ty' == ty then return g else g.replaceTargetDefEq ty'

@[expose] meta def applyC (g : MVarId) (c : Name) (args : Array (Option Expr)) :
    MetaM (List MVarId) := do
  g.apply (← mkAppOptM' (← mkConstWithFreshMVarLevels c) args)
    (cfg := { allowSynthFailures := true })

@[expose] meta def bigLit? (e : Expr) : Bool :=
  match e.nat? with
  | some n => n ≥ 256
  | none => match e with | .lit (.natVal n) => n ≥ 256 | _ => false

@[expose] meta def isBigOffset (s : Expr) : Bool :=
  (s.isAppOfArity ``HAdd.hAdd 6 || s.isAppOfArity ``HMul.hMul 6) &&
    (s.getArg! 0).isConstOf ``Nat && (s.getArg! 4).isFVar && bigLit? (s.getArg! 5)

@[expose] meta partial def bigOffsets (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) : StateRefT (Std.HashSet Expr × Array Expr) MetaM Unit := do
    if (← get).1.contains e then return
    modify fun (v, r) => (v.insert e, r)
    if isBigOffset e then modify fun (v, r) => (v, r.push e); return
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return
  return (← (go e).run ({}, #[])).2.2

@[expose] meta def abstractBig (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasExprMVar then return g
  let ss ← bigOffsets ty
  if ss.isEmpty then return g
  let decls ← ss.mapM fun _ => return ((← mkFreshUserName `lv),
    (fun _ => pure (mkConst ``Nat) : Array Expr → MetaM Expr))
  let tNew ← withLocalDeclsD decls fun xs => do
    let m : Std.HashMap Expr Expr := (ss.zip xs).foldl (fun m (s, x) => m.insert s x) {}
    let body := ty.replace fun e => m.get? e
    let hdecls ← (ss.zip xs).mapM fun (s, x) => return ((← mkFreshUserName `hlv),
      (fun _ => mkEq s x : Array Expr → MetaM Expr))
    withLocalDeclsD hdecls fun hs => mkForallFVars (xs ++ hs) body
  let gNew ← mkFreshExprSyntheticOpaqueMVar tNew (← g.getTag)
  g.assign (mkAppN gNew (ss ++ (← ss.mapM mkEqRefl)))
  return (← gNew.mvarId!.introN (2 * ss.size)).2

@[expose] meta partial def idxProducts (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let rec go (e : Expr) : StateRefT (Std.HashSet Expr × Array (Expr × Expr)) MetaM Unit := do
    if (← get).1.contains e then return
    modify fun (v, r) => (v.insert e, r)
    if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat && (e.getArg! 4).nat?.isNone &&
        !(e.getArg! 4).hasLooseBVars && !(e.getArg! 4).isAppOf ``HMul.hMul &&
        (e.getArg! 5).nat?.isNone then
      modify fun (v, r) => (v, r.push (e.getArg! 4, e.getArg! 5))
    match e with
    | .app f a => go f; go a
    | .mdata _ b => go b
    | _ => return
  return (← (go e).run ({}, #[])).2.2

@[expose] meta def omegaLe (a c : Expr) : TacticM (Option Expr) := do
  let hm ← mkFreshExprMVar (← mkAppM ``LE.le #[a, c])
  try
    let gs ← Tactic.run hm.mvarId! (Tactic.withoutRecover (evalTactic (← `(tactic| omega))))
    if gs.isEmpty then return some (← instantiateMVars hm) else return none
  catch _ => return none

@[expose] meta def fvarsWithin (fvs : Array FVarId) (e : Expr) : Bool :=
  !e.hasAnyFVar (fun f => !fvs.contains f)

@[expose] meta def omegaLeC (cfg : Cfg) (a : Expr) (c : Nat) : TacticM (Option Expr) := do
  let sameCtx := (← getLCtx).getFVarIds == cfg.fvars
  if sameCtx then if let some r := (← cfg.leCache.get).get? (a, c) then return r
  let r ← omegaLe a (mkNatLit c)
  if sameCtx && (r.all (fvarsWithin cfg.fvars ·)) then cfg.leCache.modify (·.insert (a, c) r)
  return r

@[expose] meta def boundIdxProducts (cfg : Cfg) (g : MVarId) : TacticM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasExprMVar then return g
  let mut g := g
  let mut todo : Array (Expr × Expr) := #[]
  for (a, x) in ← idxProducts ty do
    if a.isAppOfArity ``HAdd.hAdd 6 && (a.getArg! 5).nat?.isSome then
      let pf ← mkAppM ``Nat.add_mul #[a.getArg! 4, a.getArg! 5, x]
      g := (← (← g.assert (← mkFreshUserName `hIdxS) (← inferType pf) pf).intro1P).2
      todo := todo.push (a.getArg! 4, x)
    todo := todo.push (a, x)
  for (a, x) in todo do
    let r ← g.withContext do
      let some h ← omegaLeC cfg a 65536 | return none
      let mut best := h
      for c in [512, 1] do
        match ← omegaLeC cfg a c with | some h' => best := h' | none => break
      return some (← mkAppM ``Nat.mul_le_mul_right #[x, best])
    if let some pf := r then
      g ← g.withContext do
        return (← (← g.assert (← mkFreshUserName `hIdx) (← inferType pf) pf).intro1P).2
  return g

@[expose] meta def runLeaf (cfg : Cfg) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 3).getAppFn.isMVar then
    if (← observing? (g.apply (← mkConstWithFreshMVarLevels ``Nat.le_refl))).isSome then return
  let key? := if !ty.hasMVar && (← g.getDecl).lctx.getFVarIds == cfg.fvars then some ty else none
  if let some k := key? then
    if let some pf := (← cfg.leafCache.get).get? k then g.assign pf; return
  let g0 := g
  let g ← boundIdxProducts cfg (← abstractBig g)
  let ids : Array Ident := cfg.simpIds ++ #[mkIdent ``MainSecurity.Fits, mkIdent ``PNat.val_ofNat,
    mkIdent ``List.length_nil, mkIdent ``List.length_cons, mkIdent ``Nat.add_zero,
    mkIdent ``Nat.zero_add]
  let ids : Array (TSyntax ``Parser.Tactic.simpLemma) ← ids.mapM fun i =>
    `(Parser.Tactic.simpLemma| $i:ident)
  let tac ← `(tactic| first
    | omega
    | (dsimp only [$ids,*] at * <;> omega)
    | ((try dsimp only [$ids,*] at *) <;> simp only [$ids,*] at * <;> omega))
  let gs ← try Term.withoutErrToSorry (Tactic.run g (Tactic.withoutRecover (evalTactic tac))) catch e =>
    throwError "unif_close: leaf failed:{indentD (MessageData.ofGoal g)}\n{e.toMessageData}"
  unless gs.isEmpty do
    throwError "unif_close: leaf tactic left goals:{indentD (MessageData.joinSep (gs.map (m!"{·}")) "\n")}"
  if let some k := key? then
    let pf ← instantiateMVars (mkMVar g0)
    if !pf.hasMVar then cfg.leafCache.modify (·.insert k pf)

@[expose] meta def defaultCapLe (cfg : Cfg) (g : MVarId) : TacticM Unit := do
  match ← observing? (applyC g ``cap_le #[none, some cfg.cap, some cfg.hm]) with
  | some gs => gs.forM (runLeaf cfg)
  | none => runLeaf cfg g

@[expose] meta partial def walk (cfg : Cfg) (g : MVarId)
    (onCap : Cfg → MVarId → TacticM Unit := defaultCapLe) (fallback : Bool := false) :
    TacticM Unit := do
  if ← g.isAssigned then return
  let g ← normGoal g
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let args := ty.getAppArgs
  match ty.getAppFn.constName? with
  | some ``And => (← g.apply (mkConst ``And.intro)).forM (walk cfg · onCap fallback)
  | some ``True => g.assign (mkConst ``True.intro)
  | some ``Caps =>
      if cfg.hCMW then
        let gs ← applyC g ``caps_via_unifW
          #[none, some cfg.cap, some args[1]!, none, none, none, none, some cfg.hCM,
            some args[2]!, some args[3]!]
        for g' in gs do
          let ty' ← instantiateMVars (← g'.getType)
          if ty'.isAppOfArity ``LE.le 4 &&
              (ty'.getArg! 2).isAppOf ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW then
            let r ← try Term.withoutErrToSorry (Tactic.run g' (Tactic.withoutRecover
                (evalTactic (← `(tactic| decide))))) catch e =>
              throwError "unif_close: width bound failed:{indentD (MessageData.ofGoal g')}\n{e.toMessageData}"
            unless r.isEmpty do throwError "unif_close: width bound left goals"
          else walk cfg g' onCap fallback
      else
        (← applyC g ``caps_via_unif
          #[none, some cfg.cap, some args[1]!, none, none, some cfg.hCM,
            some args[2]!, some args[3]!]).forM (walk cfg · onCap fallback)
  | some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le => walkLe cfg g args
  | some ``MainSecurity.Fits =>
      let e := args[1]!
      if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 4).isAppOfArity ``HMul.hMul 6 &&
          ((e.getArg! 4).getArg! 4).isConstOf ``Computational.Proofs.WordRAM.Compile.Interface.opFitsK then
        (← g.apply cfg.hL).forM (runLeaf cfg)
      else runLeaf cfg g
  | _ => runLeaf cfg g
where
  tryOr (g : MVarId) (t : Expr) (act : TacticM (List MVarId))
      (k : List MVarId → TacticM Unit) : TacticM Unit := do
    if fallback then
      match ← observing? act with | some gs => k gs | none => walkTy cfg g t
    else k (← act)
  walkLe (cfg : Cfg) (g : MVarId) (args : Array Expr) : TacticM Unit := do
    let t := args[1]!; let s ← instantiateMVars args[2]!
    match s.getAppFn.constName? with
    | some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.max =>
        tryOr g t (g.apply (← mkConstWithFreshMVarLevels ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.max_le))
          (·.forM (walk cfg · onCap fallback))
    | some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero =>
        tryOr g t (g.apply (← mkConstWithFreshMVarLevels ``zero_le_unif)) (·.forM (runLeaf cfg))
    | some ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif =>
        let sa := s.getAppArgs; let u ← instantiateMVars args[3]!
        tryOr g t (if u.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif 5 then
            let ua := u.getAppArgs
            applyC g ``unif_mono' #[none, some cfg.cap, some cfg.hm, some sa[2]!, some ua[2]!,
              some sa[3]!, some ua[3]!]
          else applyC g ``unif_mono' #[none, some cfg.cap, some cfg.hm]) (·.forM (runLeaf cfg))
    | some ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB =>
        match ← observing? do
          let gs ← applyC g ``ofB_le_unif' #[none, some cfg.cap, some cfg.hm]
          match gs with | gNF :: rest => gNF.refl; pure rest | [] => pure [] with
        | some rest => rest.forM (runLeaf cfg)
        | none => walkTy cfg g t
    | _ => walkTy cfg g t
  walkTy (cfg : Cfg) (g : MVarId) (t : Expr) : TacticM Unit := do
    let lem := match (← whnfD t).getAppFn.constName? with
      | some ``ReductionDsl.Ty.base => some ``le_unif_base
      | some ``ReductionDsl.Ty.nat => some ``le_unif_nat
      | some ``ReductionDsl.Ty.unit => some ``le_unif_unit
      | some ``ReductionDsl.Ty.bool => some ``le_unif_bool
      | some ``ReductionDsl.Ty.opt => some ``le_unif_opt
      | some ``ReductionDsl.Ty.tbl => some ``le_unif_tbl
      | some ``ReductionDsl.Ty.prod => some ``le_unif_prod
      | some ``ReductionDsl.Ty.sum => some ``le_unif_sum
      | some ``ReductionDsl.Ty.list => some ``le_unif_list
      | _ => none
    match lem with
    | none => runLeaf cfg g
    | some l =>
        for g' in ← applyC g l #[none, some cfg.cap] do
          if ← g'.isAssigned then continue
          let g' ← normGoal g'
          if (← whnfR (← instantiateMVars (← g'.getType))).isAppOf
              ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le then
            walk cfg g' onCap fallback
          else onCap cfg g'

@[expose] meta def runUnifClose (cap hm hCM Bm Nm hL : Term) (ids : Array Ident)
    (onCap : Cfg → MVarId → TacticM Unit := defaultCapLe) (fallback : Bool := false) :
    TacticM Unit := do
  let cfg0 : Cfg := {
    cap := ← elabTerm cap none, hm := ← elabTerm hm none, hCM := ← elabTerm hCM none,
    Bm := ← elabTerm Bm none, Nm := ← elabTerm Nm none, hL := ← elabTerm hL none,
    simpIds := ids, leafCache := ← IO.mkRef {}, leCache := ← IO.mkRef {} }
  let hCMW ← forallTelescopeReducing (← inferType cfg0.hCM) fun xs _ => pure (decide (xs.size ≥ 2))
  let cfg0 := { cfg0 with hCMW }
  for g in ← getUnsolvedGoals do
    let g ← abstractBig g
    let cfg : Cfg := { cfg0 with
      fvars := (← g.getDecl).lctx.getFVarIds, leafCache := ← IO.mkRef {}, leCache := ← IO.mkRef {} }
    walk cfg g onCap fallback
  setGoals []

syntax "unif_close " term:max term:max term:max term:max term:max term:max " [" ident,* "]" : tactic
elab_rules : tactic
  | `(tactic| unif_close $cap $hm $hCM $Bm $Nm $hL [$ids,*]) =>
      runUnifClose cap hm hCM Bm Nm hL ids.getElems

end NatrUnif

end Computational.Proofs.WordRAM.Compile.NatRangeUnifTac
