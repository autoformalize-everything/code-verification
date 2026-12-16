/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Core
import ProofLib.Logic.SepPropCore
public meta import Lean
public meta import ProofLib.Sep.TacticsCore

/-!
# Architecture-Neutral Invariant Opening/Packing, Spatial Partitioning, & `sym_bupd` Core (`ProofLib.SymExec.InvFrameCore`)

- **Layer / Role**: Untrusted proof automation core (`ProofLib:Proof`, zero ISA-specific imports).
- **Purpose**: Extracts the ISA-neutral separation-logic kernel congruence lemmas and `SepOpsNames`-
  parameterized `MetaM` automation engines behind `sym_open_inv`, `sym_pack_post`,
  `sym_frame_keep`, and `sym_bupd`:
  1. Generic `[IpmLogic Prop_]` entailment / basic-update / existential bridge lemmas.
  2. `InvFrameOps` descriptor + environment registry (`registerInvFrameOps`, `getAllInvFrameOps`)
     connecting any `SepOpsNames` separation logic to its existential/pure/bupd/optional `Reaches`
     and `ExecAt` combinators.
  3. Selective local-`let` / global-constant unfolding (`expandSingleLetFVar`, `resolveInvTargets`,
     `unfoldSelectedInSepOps`), existential hoisting (`hoistSepExistsInExprOps?`), pure `∧`-splitting
     (`collectAndPropLeaves`, `splitIntroducedPureHyp`), and RHS auto-unfolding.
  4. Generic `symOpenInvOnGoalOpsCore`, `symPackPostEntailsOpsCore`, `symFrameKeepOpsCore`,
     and the complete `sym_bupd` engine (`classifyBupdGoalOps?`, `unpackBupdPayloadOps`,
     `symBupdBareOpsCore`, `symBupdLemmaOpsCore`, `applySymBupdBinders`).
-/

public section

set_option autoImplicit false

namespace AtomSep

open AtomSep.IPM

/-! ## 1. Generic `[IpmLogic Prop_]` Kernel Congruence & Basic-Update Bridge Lemmas -/

section GenericInvFrame

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Rewrite the LHS of an entailment `L.Entails P Q` along `heq : P = P'`. -/
theorem invFrame_entails_lhs_eqG {P P' Q : Prop_}
    (heq : P = P') (h : L.Entails P' Q) :
    L.Entails P Q :=
  heq ▸ h

/-- Rewrite the RHS of an entailment `L.Entails P Q` along `heq : Q = Q'`. -/
theorem invFrame_entails_rhs_eqG {P Q Q' : Prop_}
    (heq : Q = Q') (h : L.Entails P Q') :
    L.Entails P Q :=
  heq ▸ h

/-- Rewrite the inner RHS of a basic-update entailment `L.Entails P (L.bupd Q)` along `heq : Q = Q'`. -/
theorem invFrame_entails_bupd_rhs_eqG {P Q Q' : Prop_}
    (heq : Q = Q') (h : L.Entails P (L.bupd Q')) :
    L.Entails P (L.bupd Q) :=
  heq ▸ h

/-- Instantiate a top-level `Type 0` existential `L.sepExistsT Φ` under `L.bupd` on the RHS. -/
theorem invFrame_entails_bupd_existsT_introG {α : Type} {P : Prop_}
    (Φ : α → Prop_) (w : α) (h : L.Entails P (L.bupd (Φ w))) :
    L.Entails P (L.bupd (L.sepExistsT Φ)) :=
  L.entails_trans h (L.bupd_mono (L.sepExistsT_intro Φ w))

/-- Instantiate a top-level `Type 0` existential `L.sepExistsT Φ` on the RHS of a plain entailment. -/
theorem invFrame_entails_plain_existsT_introG {α : Type} {P : Prop_}
    (Φ : α → Prop_) (w : α) (h : L.Entails P (Φ w)) :
    L.Entails P (L.sepExistsT Φ) :=
  L.entails_trans h (L.sepExistsT_intro Φ w)

/-- Universe-polymorphic existential introduction under `L.bupd` on the RHS. -/
theorem invFrame_entails_bupd_exists_intro_polyG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex_intro : ∀ (Ψ : α → Prop_) (x : α), L.Entails (Ψ x) (ex Ψ))
    {P : Prop_} (Φ : α → Prop_) (w : α) (h : L.Entails P (L.bupd (Φ w))) :
    L.Entails P (L.bupd (ex Φ)) :=
  L.entails_trans h (L.bupd_mono (hex_intro Φ w))

/-- Universe-polymorphic existential introduction on the RHS of a plain entailment. -/
theorem invFrame_entails_plain_exists_intro_polyG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex_intro : ∀ (Ψ : α → Prop_) (x : α), L.Entails (Ψ x) (ex Ψ))
    {P : Prop_} (Φ : α → Prop_) (w : α) (h : L.Entails P (Φ w)) :
    L.Entails P (ex Φ) :=
  L.entails_trans h (hex_intro Φ w)

/-- Eliminate a basic update modality `L.bupd P` on the left of a separating conjunction in a
    `L.Entails LHS (L.bupd Q)` goal. -/
theorem invFrame_entails_bupd_elim_preG {P R Q : Prop_}
    (h : L.Entails (L.sepConj P R) (L.bupd Q)) :
    L.Entails (L.sepConj (L.bupd P) R) (L.bupd Q) :=
  L.entails_trans (L.bupd_frame_r P R) (bupd_bindG h)

/-- Apply a frame-preserving basic update `hupd : L.Entails A (L.bupd B)` to a left-pulled
    sub-assertion `A` (`hpull : L.Entails P (L.sepConj A Pre)`) in a `L.Entails P (L.bupd Q)` goal. -/
theorem invFrame_entails_bupd_in_pre_leftG {P Pre A B Q : Prop_}
    (hpull : L.Entails P (L.sepConj A Pre))
    (hupd : L.Entails A (L.bupd B))
    (hcont : L.Entails (L.sepConj B Pre) (L.bupd Q)) :
    L.Entails P (L.bupd Q) :=
  L.entails_trans hpull
    (L.entails_trans (IpmLogic.sepConj_mono_left Pre hupd)
      (L.entails_trans (L.bupd_frame_r B Pre) (bupd_bindG hcont)))

/-- Eliminate a nested `L.bupd A` inside the left payload `(A ∗ B)` while preserving the
    `(payload ∗ Frame)` boundary on an `L.Entails _ (L.bupd Q)` goal. -/
theorem invFrame_entails_bupd_in_leftG {A B Frame Q : Prop_}
    (h : L.Entails (L.sepConj (L.sepConj A B) Frame) (L.bupd Q)) :
    L.Entails (L.sepConj (L.sepConj (L.bupd A) B) Frame) (L.bupd Q) := by
  rw [L.sepConj_assoc]
  exact invFrame_entails_bupd_elim_preG (by rwa [← L.sepConj_assoc])

/-- Commute `L.sepExistsT` out of the right operand of `L.sepConj`. -/
theorem sepExistsT_sepConj_rightG {α : Type} (P : Prop_) (Φ : α → Prop_) :
    L.sepConj P (L.sepExistsT Φ) = L.sepExistsT (fun x => L.sepConj P (Φ x)) := by
  rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
  exact sepExistsT_congrG fun x => L.sepConj_comm (Φ x) P

end GenericInvFrame

end AtomSep

end

/-! ## 2. ISA-Neutral `InvFrameOps` Registry & `MetaM` Engines -/

@[expose] public meta section

namespace AtomSep

open Lean Meta Elab Tactic

/-- Per-logic descriptor connecting a `SepOpsNames` separation logic to its existential, pure,
    basic-update, and optional `Reaches`/`ExecAt` framing combinators.
    When `ipmInst?` is `none`, combinators are applied directly without `[IpmLogic]` prefix
    arguments; when `some instNm`, `#[mkConst sepOps.propTy, mkConst instNm]` is prepended to
    generic `IpmLogic` combinators. -/
structure InvFrameOps where
  sepOps : SepOpsNames
  ipmInst? : Option Name := none
  sepExists : Name
  sepExistsIsPoly : Bool := true
  sepExistsSepConjLeft : Name
  sepExistsSepConjRight : Name
  sepExistsElim : Name
  sepConjAssoc : Name
  sepConjEmp : Name
  pureSepConjElimLeft : Name
  bupdBind : Name
  entailsLhsEq : Name
  entailsRhsEq : Name
  entailsBupdRhsEq : Name
  entailsBupdExistsIntro : Name
  entailsPlainExistsIntro : Name
  entailsBupdElimPre : Name
  entailsBupdInPreLeft : Name
  entailsBupdInLeft : Name
  -- Optional `Reaches` combinators (when `sepOps.reaches?` is `some _`)
  reachesEqPre? : Option Name := none
  reachesExistsLeft? : Option Name := none
  reachesPureLeft? : Option Name := none
  reachesBupdElim? : Option Name := none
  reachesBupdElimPre? : Option Name := none
  reachesBupdInLeft? : Option Name := none
  reachesBupdInPreLeft? : Option Name := none
  -- Optional `ExecAt` combinators (when `sepOps.execAt?` is `some _`)
  execAtBupdElim? : Option Name := none
  execAtBupdElimPre? : Option Name := none
  execAtBupdInLeft? : Option Name := none
  execAtBupdInPreLeft? : Option Name := none
  -- Optional register-file ownership predicate kept near the front by `sym_frame_keep`
  regsOwn? : Option Name := none
  -- Extra `pure` head aliases (e.g. `AtomSep.pure` vs `pure`)
  extraPureNames : Array Name := #[]
  -- Compound connective heads skipped when auto-unfolding existential atoms on RHS
  skipAutoUnfoldHeads : Array Name := #[]
  deriving Inhabited, BEq

/-- Construct an `InvFrameOps` descriptor automatically for any registered `SepOpsNames` backed
    by an `IpmLogic` instance `instNm`. -/
def InvFrameOps.ofIpmLogic (sepOps : SepOpsNames) (instNm : Name) : InvFrameOps := {
  sepOps := sepOps
  ipmInst? := some instNm
  sepExists := ``AtomSep.IPM.IpmLogic.sepExistsT
  sepExistsIsPoly := false
  sepExistsSepConjLeft := ``AtomSep.IPM.IpmLogic.sepExistsT_sepConj_left
  sepExistsSepConjRight := ``AtomSep.sepExistsT_sepConj_rightG
  sepExistsElim := ``AtomSep.IPM.IpmLogic.sepExistsT_elim
  sepConjAssoc := ``AtomSep.IPM.IpmLogic.sepConj_assoc
  sepConjEmp := ``AtomSep.IPM.IpmLogic.sepConj_emp
  pureSepConjElimLeft := ``AtomSep.IPM.IpmLogic.pure_sepConj_elim_left
  bupdBind := ``AtomSep.bupd_bindG
  entailsLhsEq := ``AtomSep.invFrame_entails_lhs_eqG
  entailsRhsEq := ``AtomSep.invFrame_entails_rhs_eqG
  entailsBupdRhsEq := ``AtomSep.invFrame_entails_bupd_rhs_eqG
  entailsBupdExistsIntro := ``AtomSep.invFrame_entails_bupd_existsT_introG
  entailsPlainExistsIntro := ``AtomSep.invFrame_entails_plain_existsT_introG
  entailsBupdElimPre := ``AtomSep.invFrame_entails_bupd_elim_preG
  entailsBupdInPreLeft := ``AtomSep.invFrame_entails_bupd_in_pre_leftG
  entailsBupdInLeft := ``AtomSep.invFrame_entails_bupd_in_leftG
  skipAutoUnfoldHeads := #[sepOps.emp, sepOps.pure, sepOps.sepConj, sepOps.bupd]
}

initialize invFrameOpsExt : SimplePersistentEnvExtension InvFrameOps (Array InvFrameOps) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun arr entry =>
      if arr.any (fun e => e.sepOps.propTy == entry.sepOps.propTy) then arr else arr.push entry
    addImportedFn := fun arrays => Id.run do
      let mut out : Array InvFrameOps := #[]
      for a in arrays do
        for e in a do
          if !out.any (fun x => x.sepOps.propTy == e.sepOps.propTy) then
            out := out.push e
      return out
  }

/-- Register an `InvFrameOps` descriptor for `ops.sepOps.propTy`. -/
def registerInvFrameOps (ops : InvFrameOps) : CoreM Unit :=
  modifyEnv (invFrameOpsExt.addEntry · ops)

/-- Return all registered `InvFrameOps` descriptors. -/
def getAllInvFrameOps : CoreM (Array InvFrameOps) := do
  return invFrameOpsExt.getState (← getEnv)

/-- Find the registered `InvFrameOps` descriptor for a given separation-logic carrier type name. -/
def findInvFrameOps? (propTy : Name) : CoreM (Option InvFrameOps) := do
  return (← getAllInvFrameOps).find? (fun e => e.sepOps.propTy == propTy)

namespace InvFrameOps

@[inline] def mkPropTy (iops : InvFrameOps) : Expr := mkConst iops.sepOps.propTy

@[inline] def mkEmp (iops : InvFrameOps) : Expr := mkConst iops.sepOps.emp

@[inline] def mkSepConj (iops : InvFrameOps) (a b : Expr) : Expr :=
  mkApp2 (mkConst iops.sepOps.sepConj) a b

@[inline] def mkEntails (iops : InvFrameOps) (a b : Expr) : Expr :=
  mkApp2 (mkConst iops.sepOps.entails) a b

@[inline] def mkBupd (iops : InvFrameOps) (a : Expr) : Expr :=
  mkApp (mkConst iops.sepOps.bupd) a

@[inline] def mkComb (iops : InvFrameOps) (nm : Name) (lvls : List Level := []) : Expr :=
  match iops.ipmInst? with
  | some instNm => mkApp2 (mkConst nm lvls) (mkConst iops.sepOps.propTy) (mkConst instNm)
  | none => mkConst nm lvls

@[inline] def isReachesApp (iops : InvFrameOps) (c : Expr) : Bool :=
  match iops.sepOps.reaches? with
  | some rNm => c.isAppOfArity rNm 4
  | none => false

@[inline] def isExecAtApp (iops : InvFrameOps) (c : Expr) : Bool :=
  match iops.sepOps.execAt? with
  | some eNm => c.isAppOfArity eNm 2
  | none => false

@[inline] def isEntailsApp (iops : InvFrameOps) (c : Expr) : Bool :=
  c.isAppOfArity iops.sepOps.entails 2

@[inline] def isBupdApp? (iops : InvFrameOps) (c : Expr) : Option Expr :=
  if c.isAppOfArity iops.sepOps.bupd 1 then some (c.getArg! 0) else none

@[inline] def isPureApp? (iops : InvFrameOps) (c : Expr) : Option Expr :=
  if c.isAppOfArity iops.sepOps.pure 1 then
    some (c.getArg! 0)
  else if iops.extraPureNames.any (fun nm => c.isAppOfArity nm 1) then
    some (c.getArg! 0)
  else none

@[inline] def asSepExists? (iops : InvFrameOps) (c : Expr) : Option (Expr × Expr) :=
  match iops.ipmInst? with
  | none =>
    if c.isAppOfArity iops.sepExists 2 then some (c.getArg! 0, c.getArg! 1) else none
  | some _ =>
    if c.isAppOfArity iops.sepExists 4 &&
       (c.getArg! 0).cleanupAnnotations.isConstOf iops.sepOps.propTy then
      some (c.getArg! 2, c.getArg! 3)
    else none

@[inline] def mkSepExists (iops : InvFrameOps) (uLvl : Level) (dom fn : Expr) : Expr :=
  let lvls := if iops.sepExistsIsPoly then [uLvl] else []
  mkApp2 (iops.mkComb iops.sepExists lvls) dom fn

@[inline] def mkSepExistsSepConjLeft (iops : InvFrameOps) (uLvl : Level) (dom fn r : Expr) : Expr :=
  let lvls := if iops.sepExistsIsPoly then [uLvl] else []
  mkApp3 (iops.mkComb iops.sepExistsSepConjLeft lvls) dom fn r

@[inline] def mkSepExistsSepConjRight (iops : InvFrameOps) (uLvl : Level) (dom l fn : Expr) : Expr :=
  let lvls := if iops.sepExistsIsPoly then [uLvl] else []
  mkApp3 (iops.mkComb iops.sepExistsSepConjRight lvls) dom l fn

@[inline] def mkSepExistsElim (iops : InvFrameOps) (uLvl : Level) (dom fn q h : Expr) : Expr :=
  let lvls := if iops.sepExistsIsPoly then [uLvl] else []
  mkApp4 (iops.mkComb iops.sepExistsElim lvls) dom fn q h

end InvFrameOps

namespace InvFrameCoreImpl

/-! ### 2.1 Shared Expression Inspection, Existential Hoisting, & Selective Unfolding -/

/-- Expand a single local `let`-bound free variable `fid := val` everywhere inside `e`
    (judgmentally equal by `Eq.refl`). -/
partial def expandSingleLetFVar (e : Expr) (fid : FVarId) (val : Expr) : Expr × Bool :=
  if !e.hasFVar then
    (e, false)
  else
    match e with
    | .fvar id =>
      if id == fid then (val, true) else (e, false)
    | .app f a =>
      let (f', bf) := expandSingleLetFVar f fid val
      let (a', ba) := expandSingleLetFVar a fid val
      if bf || ba then (mkApp f' a', true) else (e, false)
    | .lam nm ty body bi =>
      let (ty', bt) := expandSingleLetFVar ty fid val
      let (body', bb) := expandSingleLetFVar body fid val
      if bt || bb then (.lam nm ty' body' bi, true) else (e, false)
    | .forallE nm ty body bi =>
      let (ty', bt) := expandSingleLetFVar ty fid val
      let (body', bb) := expandSingleLetFVar body fid val
      if bt || bb then (.forallE nm ty' body' bi, true) else (e, false)
    | .letE nm ty v body nonDep =>
      let (ty', bt) := expandSingleLetFVar ty fid val
      let (v', bv) := expandSingleLetFVar v fid val
      let (body', bb) := expandSingleLetFVar body fid val
      if bt || bv || bb then (.letE nm ty' v' body' nonDep, true) else (e, false)
    | .mdata md b =>
      let (b', bb) := expandSingleLetFVar b fid val
      if bb then (.mdata md b', true) else (e, false)
    | .proj tn idx s =>
      let (s', bs) := expandSingleLetFVar s fid val
      if bs then (.proj tn idx s', true) else (e, false)
    | _ => (e, false)

/-- Expand all local `let`-bound free variables inside `e` (bounded depth) for persistence checks. -/
partial def expandLocalLetsCore (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  if fuel == 0 || !e.hasFVar then return e
  let lctx ← getLCtx
  let mut cur := e
  let mut changed := false
  for decl in lctx do
    if let some val := decl.value? then
      let (next, c) := expandSingleLetFVar cur decl.fvarId val
      if c then
        cur := next
        changed := true
  if changed then expandLocalLetsCore cur (fuel - 1) else return cur

/-- Synthesize persistence for `atom` under `ops`, falling back to expanding local `let` bindings. -/
def synthSepPersistentOps? (atom : Expr) (ops : SepOpsNames) : MetaM (Option Expr) := do
  if let some inst ← isSepPersistentOps atom ops then
    return some inst
  let expanded ← expandLocalLetsCore atom
  if expanded != atom then
    if let some inst ← isSepPersistentOps expanded ops then
      return some (← mkExpectedTypeHint inst (mkApp (mkConst ops.persistentClass) atom))
  return none

/-- Resolve user-supplied invariant identifiers to either local `let`-bound `FVarId`s or global
    declaration `Name`s. -/
def resolveInvTargets (ids : Array Ident) : MetaM (Array (FVarId × Expr) × Array Name) := do
  let lctx ← getLCtx
  let mut letTargets : Array (FVarId × Expr) := #[]
  let mut constTargets : Array Name := #[]
  for id in ids do
    if let some decl := lctx.findFromUserName? id.getId then
      if let some val := decl.value? then
        letTargets := letTargets.push (decl.fvarId, val)
      else
        throwErrorAt id "sym_open_inv / sym_pack_post: local variable `{id.getId}` is not a `let` definition"
    else
      let nm ← realizeGlobalConstNoOverloadWithInfo id
      constTargets := constTargets.push nm
  return (letTargets, constTargets)

/-- Unfold ONLY the specified local `let` bindings and global definitions inside `sepExpr`,
    optionally applying `postClean` (e.g., ISA register-projection cleanup), returning
    `(sepExpr', some hEq)` when changed (or `(sepExpr, none)` when unchanged). -/
def unfoldSelectedInSepOps (iops : InvFrameOps) (sepExpr : Expr)
    (letTargets : Array (FVarId × Expr)) (constTargets : Array Name)
    (postClean : Expr → MetaM (Expr × Option Expr) := fun e => Pure.pure (e, none)) :
    MetaM (Expr × Option Expr) := do
  let mut cur := sepExpr
  let mut hAcc? : Option Expr := none
  let mut didLet := false
  for (fid, val) in letTargets do
    let (next, changed) := expandSingleLetFVar cur fid val
    if changed then
      cur := next
      didLet := true
  if didLet then
    let eqTy ← mkEq sepExpr cur
    let prf ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) iops.mkPropTy cur) eqTy
    hAcc? := some prf
  for _ in [0 : 3] do
    let mut passChanged := false
    for nm in constTargets do
      if (cur.find? fun sub => sub.isConstOf nm).isSome then
        let saved ← saveState
        let unf? ← try
            let res ← Lean.Meta.unfold cur nm
            Pure.pure (some res)
          catch _ =>
            restoreState saved
            Pure.pure none
        if let some res := unf? then
          if res.expr != cur then
            let hStep ← res.getProof
            hAcc? ← match hAcc? with
              | none => Pure.pure (some hStep)
              | some hPrev => some <$> mkEqTrans hPrev hStep
            cur := res.expr
            passChanged := true
    if !passChanged then
      break
  if hAcc?.isSome then
    let (curClean, hProj?) ← postClean cur
    if let some hProj := hProj? then
      hAcc? ← match hAcc? with
        | none => Pure.pure (some hProj)
        | some hPrev => some <$> mkEqTrans hPrev hProj
      cur := curClean
  return (cur, hAcc?)

/-- Rewrite the spatial precondition `P` of a `Reaches` or `Entails` goal along `hEq : P = P'`. -/
def rewriteGoalPreEqOps (iops : InvFrameOps) (mvarId : MVarId) (newP hEq : Expr) : MetaM MVarId :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    if iops.isReachesApp goalTy then
      let some rNm := iops.sepOps.reaches?
        | throwError "internal error: missing `reaches?` in `InvFrameOps`"
      let some eqPreNm := iops.reachesEqPre?
        | throwError "internal error: missing `reachesEqPre?` in `InvFrameOps`"
      let onExit := goalTy.getArg! 0
      let pc := goalTy.getArg! 1
      let oldP := goalTy.getArg! 2
      let post := goalTy.getArg! 3
      let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst rNm) onExit pc newP post)
      let hCast ← mkExpectedTypeHint hEq (← mkEq oldP newP)
      mvarId.assign (mkApp7 (mkConst eqPreNm) onExit pc oldP newP post hCast mNext)
      return mNext.mvarId!
    else if iops.isEntailsApp goalTy then
      let oldP := goalTy.getArg! 0
      let Q := goalTy.getArg! 1
      let mNext ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails newP Q)
      let hCast ← mkExpectedTypeHint hEq (← mkEq oldP newP)
      mvarId.assign (mkApp5 (iops.mkComb iops.entailsLhsEq) oldP newP Q hCast mNext)
      return mNext.mvarId!
    else
      throwError "internal error: expected `Reaches` or `Entails` goal, got `{goalTy}`"

/-- Rewrite the RHS (either `|==> innerRhs` when `isBupd = true` or plain `innerRhs`) of an
    `Entails` goal along `hEq : oldRhs = newRhs`. -/
def rewriteEntailsRhsEqOps (iops : InvFrameOps) (mvarId : MVarId) (isBupd : Bool)
    (newRhs hEq : Expr) : MetaM MVarId :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless iops.isEntailsApp goalTy do
      throwError "internal error: expected `Entails` goal, got `{goalTy}`"
    let P := goalTy.getArg! 0
    let fullRhs := (goalTy.getArg! 1).cleanupAnnotations
    if isBupd then
      let oldRhs := fullRhs.getArg! 0
      let mNext ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails P (iops.mkBupd newRhs))
      let hCast ← mkExpectedTypeHint hEq (← mkEq oldRhs newRhs)
      mvarId.assign (mkApp5 (iops.mkComb iops.entailsBupdRhsEq) P oldRhs newRhs hCast mNext)
      return mNext.mvarId!
    else
      let oldRhs := fullRhs
      let mNext ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails P newRhs)
      let hCast ← mkExpectedTypeHint hEq (← mkEq oldRhs newRhs)
      mvarId.assign (mkApp5 (iops.mkComb iops.entailsRhsEq) P oldRhs newRhs hCast mNext)
      return mNext.mvarId!

/-- Hoist the leftmost `∃ₛ x, Φ x` out of arbitrary `sepConj` (and `let`) nesting inside `e`,
    preserving the original binder name on the hoisted `sepExists` lambda and returning
    `some (sepExists dom fn', hEq : e = sepExists dom fn')`. Never unfolds sealed atoms. -/
partial def hoistSepExistsInExprOps? (iops : InvFrameOps) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let c := (← instantiateMVars e).cleanupAnnotations
  if (iops.asSepExists? c).isSome then
    let hRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) iops.mkPropTy e
    return some (c, hRefl)
  if let .letE _ _ val body _ := c then
    let inst := body.instantiate1 val
    if let some (exInst, hInst) ← hoistSepExistsInExprOps? iops inst then
      let hCast ← mkExpectedTypeHint hInst (← mkEq e exInst)
      return some (exInst, hCast)
    return none
  if c.isAppOfArity iops.sepOps.sepConj 2 then
    let l := c.getArg! 0
    let r := c.getArg! 1
    if let some (exL, hL) ← hoistSepExistsInExprOps? iops l then
      let some (dom, fn) := iops.asSepExists? exL | return none
      let uLvl ← getLevel dom
      let congFn := Expr.lam `_s iops.mkPropTy (iops.mkSepConj (.bvar 0) r) .default
      let hCong ← mkCongrArg congFn hL
      let hLift := iops.mkSepExistsSepConjLeft uLvl dom fn r
      let fnClean := match fn.cleanupAnnotations with
        | .lam nm bTy body bi =>
          Expr.lam nm bTy (iops.mkSepConj body r) bi
        | _ =>
          Expr.lam `x dom (iops.mkSepConj (mkApp fn (.bvar 0)) r) .default
      let exOut := iops.mkSepExists uLvl dom fnClean
      let hJoined ← mkEqTrans hCong hLift
      let hCast ← mkExpectedTypeHint hJoined (← mkEq e exOut)
      return some (exOut, hCast)
    if let some (exR, hR) ← hoistSepExistsInExprOps? iops r then
      let some (dom, fn) := iops.asSepExists? exR | return none
      let uLvl ← getLevel dom
      let congFn := Expr.lam `_s iops.mkPropTy (iops.mkSepConj l (.bvar 0)) .default
      let hCong ← mkCongrArg congFn hR
      let hLift := iops.mkSepExistsSepConjRight uLvl dom l fn
      let fnClean := match fn.cleanupAnnotations with
        | .lam nm bTy body bi =>
          Expr.lam nm bTy (iops.mkSepConj l body) bi
        | _ =>
          Expr.lam `x dom (iops.mkSepConj l (mkApp fn (.bvar 0))) .default
      let exOut := iops.mkSepExists uLvl dom fnClean
      let hJoined ← mkEqTrans hCong hLift
      let hCast ← mkExpectedTypeHint hJoined (← mkEq e exOut)
      return some (exOut, hCast)
  return none

/-- Sanitize a binder name by stripping macro scopes and falling back to `fallback` when anonymous. -/
def cleanBinderBaseName (nm : Name) (fallback : Name) : Name :=
  let erased := nm.eraseMacroScopes
  if erased.isAnonymous || erased == `_ then fallback else erased

/-- Obtain an unused user-facing binder name in the current `LocalContext`. -/
def freshUserName (base : Name) : MetaM Name := do
  return (← getLCtx).getUnusedName base

/-- Run `act` with `maxRecDepth` raised to at least `65536`. -/
def withInvFrameRecDepth {m : Type → Type} [MonadWithOptions m] {α : Type} (act : m α) : m α :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) act

/-! ### 2.2 Pure Hypothesis Splitting & `sym_open_inv` Generic Precondition Unpacking -/

/-- Collect atomic `Prop` leaves of a nested `And` tree `(prf : ty)` in left-to-right order. -/
partial def collectAndPropLeaves (prf ty : Expr) (acc : Array (Expr × Expr) := #[]) :
    MetaM (Array (Expr × Expr)) := do
  let tyC := (← instantiateMVars ty).cleanupAnnotations
  if tyC.isAppOfArity ``And 2 then
    let a := tyC.getArg! 0
    let b := tyC.getArg! 1
    let acc ← collectAndPropLeaves (mkApp3 (mkConst ``And.left) a b prf) a acc
    collectAndPropLeaves (mkApp3 (mkConst ``And.right) a b prf) b acc
  else
    return acc.push (tyC, prf)

/-- Replace an introduced `fvarId : φ` with atomic `∧`-split hypotheses named from `userNames`
    (starting at `qIdx`) or fresh `hinv` names. -/
def splitIntroducedPureHyp (mvarId : MVarId) (fvarId : FVarId)
    (userNames : Array Name) (qIdx : Nat) : MetaM (MVarId × Nat) :=
  mvarId.withContext do
    let hypTy ← fvarId.getType
    let leaves ← collectAndPropLeaves (mkFVar fvarId) hypTy
    if leaves.size == 1 then
      let (leafTy, _) := leaves[0]!
      if leafTy.isConstOf ``True && qIdx >= userNames.size then
        let g' ← try mvarId.clear fvarId catch _ => Pure.pure mvarId
        return (g', qIdx)
      let nextIdx := if qIdx < userNames.size then qIdx + 1 else qIdx
      return (mvarId, nextIdx)
    let mut curGoal := mvarId
    let mut curIdx := qIdx
    for (leafTy, leafPrf) in leaves do
      if leafTy.isConstOf ``True && curIdx >= userNames.size then
        Pure.pure ()
      else
        let hName ← curGoal.withContext do
          if curIdx < userNames.size && !userNames[curIdx]!.isAnonymous && userNames[curIdx]! != `_ then
            Pure.pure userNames[curIdx]!
          else if curIdx < userNames.size then
            freshUserName `_hinv
          else
            freshUserName `hinv
        if curIdx < userNames.size then
          curIdx := curIdx + 1
        let gAssert ← curGoal.assert hName leafTy leafPrf
        let (_, gIntro) ← gAssert.intro1P
        curGoal := gIntro
    curGoal ← try curGoal.clear fvarId catch _ => Pure.pure curGoal
    return (curGoal, curIdx)

/-- ISA-neutral precondition-opening core for `sym_open_inv` on a `Reaches` or `Entails` goal:
    1. Selectively unfolds `invIds` ONLY in the spatial precondition `P`.
    2. Hoists and eliminates every `∃ₛ` binder in `P` (using `binderIds` or clean binder names).
    3. Extracts every `⌜φ⌝` pure atom in `P` and splits `∧` conjuncts into atomic local hypotheses.
    4. Right-associates `P` cleanly. -/
def symOpenInvOnGoalOpsCore (iops : InvFrameOps) (mvarId0 : MVarId)
    (invIds : Array Ident) (binderIds : Array Ident)
    (postClean : Expr → MetaM (Expr × Option Expr) := fun e => Pure.pure (e, none)) :
    MetaM MVarId :=
  withInvFrameRecDepth do
  let ops := iops.sepOps
  let userNames := binderIds.map (·.getId)
  let mut curGoal := mvarId0
  let mut qIdx : Nat := 0

  curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless iops.isReachesApp gTy || iops.isEntailsApp gTy do
      throwError "sym_open_inv: expected `AbiCallOk`, `Reaches`, or `Entails` goal, got:\n  {gTy}"

  -- Unfold requested invariants in precondition ONLY
  if !invIds.isEmpty then
    curGoal ← curGoal.withContext do
      let (letTargets, constTargets) ← resolveInvTargets invIds
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let P := if iops.isReachesApp gTy then gTy.getArg! 2 else gTy.getArg! 0
      let (newP, hEq?) ← unfoldSelectedInSepOps iops P letTargets constTargets postClean
      match hEq? with
      | some hEq => rewriteGoalPreEqOps iops curGoal newP hEq
      | none => Pure.pure curGoal

  -- Repeatedly hoist and eliminate all `∃ₛ` binders in `P`
  let mut exFuel : Nat := 128
  while exFuel > 0 do
    exFuel := exFuel - 1
    let step? ← curGoal.withContext do
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let isReaches := iops.isReachesApp gTy
      let P := if isReaches then gTy.getArg! 2 else gTy.getArg! 0
      let some (exExpr, hHoist) ← hoistSepExistsInExprOps? iops P
        | return none
      let some (dom, fn) := iops.asSepExists? exExpr
        | return none
      let uLvl ← getLevel dom
      let rawBinderNm := match fn.cleanupAnnotations with
        | .lam nm _ _ _ => nm
        | _ => `x
      let gHoisted ← if P == exExpr then
          Pure.pure curGoal
        else
          rewriteGoalPreEqOps iops curGoal exExpr hHoist
      gHoisted.withContext do
        let introNm ←
          if qIdx < userNames.size && !userNames[qIdx]!.isAnonymous && userNames[qIdx]! != `_ then
            Pure.pure userNames[qIdx]!
          else
            freshUserName (cleanBinderBaseName rawBinderNm `x)
        let nextQIdx := if qIdx < userNames.size then qIdx + 1 else qIdx
        let ghTy := (← instantiateMVars (← gHoisted.getType)).cleanupAnnotations
        if isReaches then
          let some rNm := ops.reaches?
            | throwError "internal error: missing `reaches?` in `InvFrameOps`"
          let some exLeftNm := iops.reachesExistsLeft?
            | throwError "internal error: missing `reachesExistsLeft?` in `InvFrameOps`"
          let onExit := ghTy.getArg! 0
          let pc := ghTy.getArg! 1
          let post := ghTy.getArg! 3
          let forallTy := Expr.forallE introNm dom
            (mkApp4 (mkConst rNm) onExit pc ((mkApp fn (.bvar 0)).headBeta) post) .default
          let mForall ← mkFreshExprSyntheticOpaqueMVar forallTy
          let lvls := if iops.sepExistsIsPoly then [uLvl] else []
          gHoisted.assign (mkApp6 (mkConst exLeftNm lvls) dom onExit pc fn post mForall)
          let (_, gAfterIntro) ← mForall.mvarId!.intro1P
          return some (gAfterIntro, nextQIdx)
        else
          let Q := ghTy.getArg! 1
          let forallTy := Expr.forallE introNm dom
            (iops.mkEntails ((mkApp fn (.bvar 0)).headBeta) Q) .default
          let mForall ← mkFreshExprSyntheticOpaqueMVar forallTy
          gHoisted.assign (iops.mkSepExistsElim uLvl dom fn Q mForall)
          let (_, gAfterIntro) ← mForall.mvarId!.intro1P
          return some (gAfterIntro, nextQIdx)
    match step? with
    | some (gNext, nextQ) =>
      curGoal := gNext
      qIdx := nextQ
    | none =>
      break

  -- Repeatedly extract all `⌜φ⌝` pure atoms in `P` and split `∧` conjuncts
  let mut pureFuel : Nat := 128
  while pureFuel > 0 do
    pureFuel := pureFuel - 1
    let step? ← curGoal.withContext do
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let isReaches := iops.isReachesApp gTy
      let P := if isReaches then gTy.getArg! 2 else gTy.getArg! 0
      let flat ← flattenSepConjOps P ops
      let mut foundIdx? : Option (Nat × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        let a := flat.atoms[i]!
        let ac := a.cleanupAnnotations
        if let some phi := iops.isPureApp? ac then
          foundIdx? := some (i, a, phi)
          break
      let some (pIdx, pureAtom, phiExpr) := foundIdx?
        | return none
      let mut remAtoms : Array Expr := Array.mkEmpty (flat.atoms.size - 1)
      for i in [0 : flat.atoms.size] do
        if i != pIdx then
          remAtoms := remAtoms.push flat.atoms[i]!
      let (restExpr, _) := unflattenSepBigOps remAtoms ops
      let targetP := iops.mkSepConj pureAtom restExpr
      let hPerm ← do
        if remAtoms.isEmpty && P == pureAtom then
          mkEqSymm (mkApp (iops.mkComb iops.sepConjEmp) pureAtom)
        else
          let some prf ← SepTacImpl.proveSepPermEqOps P targetP ops
            | throwError "sym_open_inv: internal pure-atom permutation failed on `{P}`"
          Pure.pure prf
      let gPulled ← if P == targetP then
          Pure.pure curGoal
        else
          rewriteGoalPreEqOps iops curGoal targetP hPerm
      gPulled.withContext do
        let initHypNm ← if phiExpr.cleanupAnnotations.isAppOfArity ``And 2 then
            freshUserName `_hinv_tmp
          else if qIdx < userNames.size && !userNames[qIdx]!.isAnonymous && userNames[qIdx]! != `_ then
            Pure.pure userNames[qIdx]!
          else if qIdx < userNames.size then
            freshUserName `_hinv
          else
            freshUserName `hinv
        let gpTy := (← instantiateMVars (← gPulled.getType)).cleanupAnnotations
        if isReaches then
          let some rNm := ops.reaches?
            | throwError "internal error: missing `reaches?` in `InvFrameOps`"
          let some pureLeftNm := iops.reachesPureLeft?
            | throwError "internal error: missing `reachesPureLeft?` in `InvFrameOps`"
          let onExit := gpTy.getArg! 0
          let pc := gpTy.getArg! 1
          let post := gpTy.getArg! 3
          let impTy := Expr.forallE initHypNm phiExpr
            (mkApp4 (mkConst rNm) onExit pc restExpr post) .default
          let mImp ← mkFreshExprSyntheticOpaqueMVar impTy
          gPulled.assign (mkApp6 (mkConst pureLeftNm) onExit pc phiExpr restExpr post mImp)
          let (fid, gIntro) ← mImp.mvarId!.intro1P
          let (gSplit, nextQ) ← splitIntroducedPureHyp gIntro fid userNames qIdx
          return some (gSplit, nextQ)
        else
          let Q := gpTy.getArg! 1
          let impTy := Expr.forallE initHypNm phiExpr
            (iops.mkEntails restExpr Q) .default
          let mImp ← mkFreshExprSyntheticOpaqueMVar impTy
          gPulled.assign (mkApp4 (iops.mkComb iops.pureSepConjElimLeft) phiExpr restExpr Q mImp)
          let (fid, gIntro) ← mImp.mvarId!.intro1P
          let (gSplit, nextQ) ← splitIntroducedPureHyp gIntro fid userNames qIdx
          return some (gSplit, nextQ)
    match step? with
    | some (gNext, nextQ) =>
      curGoal := gNext
      qIdx := nextQ
    | none =>
      break

  -- Right-associate the spatial precondition `P` cleanly
  curGoal ← curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    let P := if iops.isReachesApp gTy then gTy.getArg! 2 else gTy.getArg! 0
    let flat ← flattenSepConjOps P ops
    let (canonP, _) := unflattenSepBigOps flat.atoms ops
    if canonP == P then
      return curGoal
    if let some hEq ← SepTacImpl.proveSepPermEqOps P canonP ops then
      return (← rewriteGoalPreEqOps iops curGoal canonP hEq)
    return curGoal

  return curGoal

/-! ### 2.3 `sym_pack_post` Generic RHS Packing & Pure-Subgoal Discharge -/

/-- Auto-detect and unfold a single user invariant definition on `rhs` when witnesses remain to be
    supplied and no `∃ₛ` is yet exposed on `rhs`. Prefers atoms not syntactically present in
    `lhsAtoms` so framed auxiliary invariants stay untouched. -/
def tryAutoUnfoldExistentialAtomOnRhsOps? (iops : InvFrameOps) (lhsAtoms : Array Expr) (rhs : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let ops := iops.sepOps
  let flatR ← flattenSepConjOps rhs ops
  for pass in [0 : 2] do
    for a in flatR.atoms do
      let inLhs := lhsAtoms.any (fun la => la.cleanupAnnotations == a.cleanupAnnotations)
      if (pass == 0 && !inLhs) || (pass == 1 && inLhs) then
        if SepTacImpl.atomFamilyOps? a ops == none then
          let ac := a.cleanupAnnotations
          if ac.isFVar then
            if let some letVal ← ac.fvarId!.getValue? then
              if (letVal.find? fun sub => sub.isConstOf iops.sepExists).isSome then
                let (nextRhs, changed) := expandSingleLetFVar rhs ac.fvarId! letVal
                if changed then
                  let hEq ← mkExpectedTypeHint
                    (mkApp2 (mkConst ``Eq.refl [Level.one]) iops.mkPropTy nextRhs)
                    (← mkEq rhs nextRhs)
                  return some (nextRhs, hEq)
          else if let some headNm := ac.getAppFn.constName? then
            if !iops.skipAutoUnfoldHeads.contains headNm then
              let saved ← saveState
              let unf? ← try
                  let res ← Lean.Meta.unfold a headNm
                  Pure.pure (some res.expr)
                catch _ =>
                  restoreState saved
                  Pure.pure none
              if let some aUnf := unf? then
                if (aUnf.find? fun sub => sub.isConstOf iops.sepExists).isSome then
                  let resFull ← Lean.Meta.unfold rhs headNm
                  let hEq ← resFull.getProof
                  return some (resFull.expr, hEq)
  return none

/-- Recursively split `⊢ A ∧ B` pure subgoals via `And.intro` and try discharging atomic leaves
    via `Eq.refl`, closed `decide`, local `assumption`, `SepTacImpl.tryClosePureBasic`, or an
    optional `proveSideProp?` callback. -/
partial def splitAndTryClosePureGoalOps (iops : InvFrameOps) (g : MVarId)
    (proveSideProp? : Expr → MetaM (Option Expr) := fun _ => Pure.pure none) :
    MetaM (List MVarId) := do
  if ← g.isAssigned then
    return []
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if iops.isEntailsApp ty || iops.isReachesApp ty then
      return [g]
    if ty.isConstOf ``True then
      g.assign (mkConst ``True.intro)
      return []
    if ty.isAppOfArity ``And 2 then
      let a := ty.getArg! 0
      let b := ty.getArg! 1
      let mA ← mkFreshExprSyntheticOpaqueMVar a
      let mB ← mkFreshExprSyntheticOpaqueMVar b
      g.assign (mkApp4 (mkConst ``And.intro) a b mA mB)
      let gsA ← splitAndTryClosePureGoalOps iops mA.mvarId! proveSideProp?
      let gsB ← splitAndTryClosePureGoalOps iops mB.mvarId! proveSideProp?
      return gsA ++ gsB
    if !ty.hasExprMVar then
      if (← SepTacImpl.tryClosePureBasic g) then
        return []
    else
      if ty.isAppOfArity ``Eq 3 then
        let saved ← saveState
        if ← isDefEq (ty.getArg! 1) (ty.getArg! 2) then
          let eqTy := ty.getArg! 0
          let u ← getLevel eqTy
          let prf := mkApp2 (mkConst ``Eq.refl [u]) eqTy (ty.getArg! 1)
          if ← isTypeCorrect prf then
            g.assign prf
            return []
        restoreState saved
      let lctx ← getLCtx
      for decl in lctx do
        if !decl.isImplementationDetail then
          let saved ← saveState
          if ← isDefEq decl.type ty then
            g.assign (mkFVar decl.fvarId)
            return []
          restoreState saved
    if !ty.hasFVar && !ty.hasMVar then
      let saved ← saveState
      let closed? ← try
          let prf ← mkDecideProof ty
          Pure.pure (some prf)
        catch _ =>
          restoreState saved
          Pure.pure none
      if let some prf := closed? then
        g.assign prf
        return []
    if let some prf ← proveSideProp? ty then
      g.assign prf
      return []
    return [g]

/-- ISA-neutral RHS packing core for `sym_pack_post` on an `Entails P (|==> innerRhs)` or
    `Entails P innerRhs` goal:
    1. Selectively unfolds `invIds` ONLY on `innerRhs`.
    2. Hoists `∃ₛ` binders out of `sepConj` on `innerRhs` and instantiates `[w1, w2, ...]`.
    3. Runs `sepFrameCore` and splits/discharges pure obligations into minimal `Prop` goals. -/
def symPackPostEntailsOpsCore (iops : InvFrameOps) (mvarId0 : MVarId)
    (invIds : Array Ident) (witnessStxs : Array Term)
    (postClean : Expr → MetaM (Expr × Option Expr) := fun e => Pure.pure (e, none))
    (proveSideProp? : Expr → MetaM (Option Expr) := fun _ => Pure.pure none) :
    TacticM (List MVarId) :=
  withInvFrameRecDepth do
  let ops := iops.sepOps
  let mut curGoal := mvarId0
  let isBupd ← curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless iops.isEntailsApp gTy do
      throwError "sym_pack_post: expected `Reaches` or `Entails` goal, got:\n  {gTy}"
    Pure.pure (iops.isBupdApp? (gTy.getArg! 1).cleanupAnnotations).isSome

  if !invIds.isEmpty then
    curGoal ← curGoal.withContext do
      let (letTargets, constTargets) ← resolveInvTargets invIds
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let fullRhs := (gTy.getArg! 1).cleanupAnnotations
      let innerRhs := if isBupd then fullRhs.getArg! 0 else fullRhs
      let (newRhs, hEq?) ← unfoldSelectedInSepOps iops innerRhs letTargets constTargets postClean
      match hEq? with
      | some hEq => rewriteEntailsRhsEqOps iops curGoal isBupd newRhs hEq
      | none => Pure.pure curGoal

  let mut witnessHoles : Array MVarId := #[]
  for wStx in witnessStxs do
    let (gNext, newHoles) ← curGoal.withContext do
      let mut gWork := curGoal
      let readLhsRhs : MVarId → MetaM (Expr × Expr) := fun g => g.withContext do
        let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
        let P := gTy.getArg! 0
        let fullR := (gTy.getArg! 1).cleanupAnnotations
        let innerR := if isBupd then fullR.getArg! 0 else fullR
        return (P, innerR)
      let (P0, rhs0) ← readLhsRhs gWork
      let mut hoisted? ← hoistSepExistsInExprOps? iops rhs0
      if hoisted?.isNone then
        let flatL ← flattenSepConjOps P0 ops
        if let some (rhsUnf, hUnf) ← tryAutoUnfoldExistentialAtomOnRhsOps? iops flatL.atoms rhs0 then
          gWork ← rewriteEntailsRhsEqOps iops gWork isBupd rhsUnf hUnf
          let (_, rhs1) ← readLhsRhs gWork
          hoisted? ← hoistSepExistsInExprOps? iops rhs1
      let some (exExpr, hHoist) := hoisted?
        | let (_, curR) ← readLhsRhs gWork
          throwErrorAt wStx "sym_pack_post: no existential `∃ₛ` binder left in postcondition RHS for witness `{wStx}`:\n  RHS: {curR}"
      let (_, rhsCur) ← readLhsRhs gWork
      if rhsCur != exExpr then
        gWork ← rewriteEntailsRhsEqOps iops gWork isBupd exExpr hHoist
      setGoals [gWork]
      gWork.withContext do
        let (P, _) ← readLhsRhs gWork
        let some (dom, fn) := iops.asSepExists? exExpr
          | throwErrorAt wStx "sym_pack_post: internal existential extraction failed"
        let uLvl ← getLevel dom
        let lvls := if iops.sepExistsIsPoly then [uLvl] else []
        let (wExpr, wHoles) ← elabTermWithHoles wStx (some dom) `sym_pack_post
          (allowNaturalHoles := true)
        let instBody0 := (mkApp fn wExpr).headBeta
        if isBupd then
          let mSub ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails P (iops.mkBupd instBody0))
          gWork.assign (mkApp5 (iops.mkComb iops.entailsBupdExistsIntro lvls) dom P fn wExpr mSub)
          let (instClean, hClean?) ← postClean instBody0
          let gOut ← match hClean? with
            | some hClean => rewriteEntailsRhsEqOps iops mSub.mvarId! true instClean hClean
            | none => Pure.pure mSub.mvarId!
          return (gOut, List.toArray wHoles)
        else
          let mSub ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails P instBody0)
          gWork.assign (mkApp5 (iops.mkComb iops.entailsPlainExistsIntro lvls) dom P fn wExpr mSub)
          let (instClean, hClean?) ← postClean instBody0
          let gOut ← match hClean? with
            | some hClean => rewriteEntailsRhsEqOps iops mSub.mvarId! false instClean hClean
            | none => Pure.pure mSub.mvarId!
          return (gOut, List.toArray wHoles)
    curGoal := gNext
    witnessHoles := witnessHoles ++ newHoles

  let frameSubgoals ← sepFrameCore curGoal
  let mut openGoals : List MVarId := []
  for sg in frameSubgoals do
    let rem ← splitAndTryClosePureGoalOps iops sg proveSideProp?
    openGoals := openGoals ++ rem
  for h in witnessHoles do
    if !(← h.isAssigned) && !openGoals.contains h then
      let rem ← splitAndTryClosePureGoalOps iops h proveSideProp?
      openGoals := openGoals ++ rem
  return openGoals

/-! ### 2.4 `sym_frame_keep` Spatial Partitioning & Opaque `let`-Frame Binding -/

/-- Compiled selector pattern for `sym_frame_keep [...]`. -/
inductive FrameKeepPattern where
  | fvar (fid : FVarId)
  | constHead (nm : Name)
  | subexpr (pat : Expr)
  deriving Inhabited

/-- Elaborate user-supplied `sym_frame_keep` pattern terms into `FrameKeepPattern`s. -/
def compileFrameKeepPatterns (stxs : Array Term) : TacticM (Array FrameKeepPattern) := do
  let lctx ← getLCtx
  let mut out : Array FrameKeepPattern := Array.mkEmpty stxs.size
  for t in stxs do
    if let `($id:ident) := t then
      if let some decl := lctx.findFromUserName? id.getId then
        out := out.push (.fvar decl.fvarId)
      else
        let saved ← saveState
        let cNm? ← try
            some <$> realizeGlobalConstNoOverloadWithInfo id
          catch _ =>
            restoreState saved
            Pure.pure none
        if let some cNm := cNm? then
          out := out.push (.constHead cNm)
        else
          let (patE, _) ← elabTermWithHoles t none `sym_frame_keep (allowNaturalHoles := true)
          out := out.push (.subexpr patE)
    else
      let (patE, _) ← elabTermWithHoles t none `sym_frame_keep (allowNaturalHoles := true)
      out := out.push (.subexpr patE)
  return out

/-- Test whether any subterm of `atom` matches `pat` (without retaining metavariable assignments). -/
partial def exprHasSubtermMatching (atom pat : Expr) : MetaM Bool := do
  let ac := atom.cleanupAnnotations
  let pc := pat.cleanupAnnotations
  if !pc.hasMVar then
    if (ac.find? fun sub => sub.cleanupAnnotations == pc).isSome then
      return true
  let saved ← saveState
  let okHere ← SepTacImpl.matchSubexprControlled pc ac
  restoreState saved
  if okHere then
    return true
  match ac with
  | .app f a =>
    if ← exprHasSubtermMatching f pc then return true
    exprHasSubtermMatching a pc
  | _ => return false

/-- Check whether spatial atom `atom` matches at least one `FrameKeepPattern`. -/
def atomMatchesAnyKeepPattern (atom : Expr) (pats : Array FrameKeepPattern) : MetaM Bool := do
  for p in pats do
    match p with
    | .fvar fid =>
      if (atom.find? fun sub => sub.isFVar && sub.fvarId! == fid).isSome then
        return true
    | .constHead nm =>
      if (atom.find? fun sub => sub.isConstOf nm).isSome then
        return true
    | .subexpr pat =>
      if ← exprHasSubtermMatching atom pat then
        return true
  return false

/-- ISA-neutral core implementation of `sym_frame_keep`:
    Partitions `P`'s spatial atoms into `persAtoms ++ regsAtoms ++ activeAtoms` and `framedAtoms`
    in `O(n log n)` via `SepTacImpl.proveSepPermEntailsOps` (never `ac_rfl`), optionally binding
    `let frameName : Prop_ := FrameRest` as an opaque local definition. -/
def symFrameKeepOpsCore (iops : InvFrameOps) (mvarId : MVarId) (patStxs : Array Term)
    (frameId? : Option Ident) : TacticM MVarId :=
  withInvFrameRecDepth do
  let ops := iops.sepOps
  mvarId.withContext do
    let pats ← compileFrameKeepPatterns patStxs
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let isReaches := iops.isReachesApp goalTy
    let isEntails := iops.isEntailsApp goalTy
    unless isReaches || isEntails do
      throwError "sym_frame_keep: expected `Reaches` or `Entails` goal, got:\n  {goalTy}"
    let P := if isReaches then goalTy.getArg! 2 else goalTy.getArg! 0
    let flat ← flattenSepConjOps P ops

    let mut persAtoms : Array Expr := #[]
    let mut regsAtoms : Array Expr := #[]
    let mut activeAtoms : Array Expr := #[]
    let mut framedAtoms : Array Expr := #[]

    for a in flat.atoms do
      let ac := a.cleanupAnnotations
      let isRegs := match iops.regsOwn? with
        | some rNm => ac.isAppOfArity rNm 1
        | none => false
      if isRegs then
        regsAtoms := regsAtoms.push a
      else if (← synthSepPersistentOps? a ops).isSome && (iops.isPureApp? ac).isNone then
        persAtoms := persAtoms.push a
      else if ← atomMatchesAnyKeepPattern a pats then
        activeAtoms := activeAtoms.push a
      else
        framedAtoms := framedAtoms.push a

    let keptPrefix := persAtoms ++ regsAtoms ++ activeAtoms

    match frameId? with
    | none =>
      let allOrdered := keptPrefix ++ framedAtoms
      let (targetPre, _) := unflattenSepBigOps allOrdered ops
      if targetPre == P then
        return mvarId
      let some hEnt ← SepTacImpl.proveSepPermEntailsOps P targetPre ops
        | throwError "sym_frame_keep: spatial permutation failed:\n  from: {P}\n  to:   {targetPre}"
      if isReaches then
        let some rNm := ops.reaches?
          | throwError "internal error: missing `reaches?` in `InvFrameOps`"
        let some monoNm := ops.reachesMonoPre?
          | throwError "internal error: missing `reachesMonoPre?` in `InvFrameOps`"
        let onExit := goalTy.getArg! 0
        let pc := goalTy.getArg! 1
        let post := goalTy.getArg! 3
        let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst rNm) onExit pc targetPre post)
        mvarId.assign (mkApp7 (mkConst monoNm) onExit pc P targetPre post hEnt mNext)
        return mNext.mvarId!
      else
        let Q := goalTy.getArg! 1
        let mNext ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails targetPre Q)
        mvarId.assign (mkApp5 (ops.mkComb ops.entailsTrans) P targetPre Q hEnt mNext)
        return mNext.mvarId!

    | some frameIdent =>
      let (frameVal, _) := unflattenSepBigOps framedAtoms ops
      let gDef ← mvarId.define frameIdent.getId iops.mkPropTy frameVal
      let (frameFVarId, gIntro) ← gDef.intro1P
      gIntro.withContext do
        let giTy := (← instantiateMVars (← gIntro.getType)).cleanupAnnotations
        let Pcur := if isReaches then giTy.getArg! 2 else giTy.getArg! 0
        let frameFVar := mkFVar frameFVarId
        let (letTargetPre, hEnt) ← do
          if framedAtoms.isEmpty && !keptPrefix.isEmpty then
            let (rawActive, _) := unflattenSepBigOps keptPrefix ops
            let some hAct ← SepTacImpl.proveSepPermEntailsOps Pcur rawActive ops
              | throwError "sym_frame_keep: spatial permutation failed on `{Pcur}`"
            let rawWithEmp := iops.mkSepConj rawActive iops.mkEmp
            let letPre := iops.mkSepConj rawActive frameFVar
            let hAddEmp := mkApp3 (ops.mkComb ops.entailsOfEq) rawActive rawWithEmp
              (← mkEqSymm (mkApp (iops.mkComb iops.sepConjEmp) rawActive))
            let hCombined := mkApp5 (ops.mkComb ops.entailsTrans) Pcur rawActive rawWithEmp hAct hAddEmp
            let hCast ← mkExpectedTypeHint hCombined (iops.mkEntails Pcur letPre)
            Pure.pure (letPre, hCast)
          else
            let (rawTargetPre, _) := unflattenSepBigOps (keptPrefix ++ framedAtoms) ops
            let (letPre, _) := unflattenSepBigOps (keptPrefix.push frameFVar) ops
            let some hRaw ← SepTacImpl.proveSepPermEntailsOps Pcur rawTargetPre ops
              | throwError "sym_frame_keep: spatial permutation failed:\n  from: {Pcur}\n  to:   {rawTargetPre}"
            let hCast ← mkExpectedTypeHint hRaw (iops.mkEntails Pcur letPre)
            Pure.pure (letPre, hCast)
        if isReaches then
          let some rNm := ops.reaches?
            | throwError "internal error: missing `reaches?` in `InvFrameOps`"
          let some monoNm := ops.reachesMonoPre?
            | throwError "internal error: missing `reachesMonoPre?` in `InvFrameOps`"
          let onExit := giTy.getArg! 0
          let pc := giTy.getArg! 1
          let post := giTy.getArg! 3
          let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst rNm) onExit pc letTargetPre post)
          gIntro.assign (mkApp7 (mkConst monoNm) onExit pc Pcur letTargetPre post hEnt mNext)
          return mNext.mvarId!
        else
          let Q := giTy.getArg! 1
          let mNext ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails letTargetPre Q)
          gIntro.assign (mkApp5 (ops.mkComb ops.entailsTrans) Pcur letTargetPre Q hEnt mNext)
          return mNext.mvarId!

/-! ### 2.5 Basic Update Elimination & Framing (`sym_bupd` Core) -/

/-- Supported goal shapes for `sym_bupd`: `Reaches`, `P ⊢ ExecAt`, or `P ⊢ |==> Q`. -/
inductive BupdGoalKind where
  | reaches (onExit pc pre post : Expr)
  | execAt (onExit pc pre : Expr)
  | entailsBupd (pre rhs : Expr)

/-- Extract the spatial precondition `pre` from a classified `BupdGoalKind`. -/
def BupdGoalKind.pre : BupdGoalKind → Expr
  | .reaches _ _ pre _ => pre
  | .execAt _ _ pre => pre
  | .entailsBupd pre _ => pre

/-- Classify `goalTy` as `Reaches`, `P ⊢ ExecAt`, or `P ⊢ |==> Q` under `iops` (unfolding
    reducible wrappers such as `ReachesAt` if needed). -/
def classifyBupdGoalOps? (iops : InvFrameOps) (goalTy : Expr) : MetaM (Option BupdGoalKind) := do
  let g0 := (← instantiateMVars goalTy).cleanupAnnotations
  let matchDirect (g : Expr) : MetaM (Option BupdGoalKind) := do
    if iops.isReachesApp g then
      return some (.reaches (g.getArg! 0) (g.getArg! 1) (g.getArg! 2) (g.getArg! 3))
    if iops.isEntailsApp g then
      let pre := g.getArg! 0
      let rhs0 := (g.getArg! 1).cleanupAnnotations
      if iops.isExecAtApp rhs0 then
        return some (.execAt (rhs0.getArg! 0) (rhs0.getArg! 1) pre)
      if let some inner := iops.isBupdApp? rhs0 then
        return some (.entailsBupd pre inner)
      let rhsW := (← withReducible (whnf rhs0)).cleanupAnnotations
      if iops.isExecAtApp rhsW then
        return some (.execAt (rhsW.getArg! 0) (rhsW.getArg! 1) pre)
      if let some inner := iops.isBupdApp? rhsW then
        return some (.entailsBupd pre inner)
    return none
  if let some k ← matchDirect g0 then
    return some k
  let gW := (← withReducible (whnf g0)).cleanupAnnotations
  matchDirect gW

/-- Build the updated goal type with precondition `newPre` for a given `BupdGoalKind` under `iops`. -/
def BupdGoalKind.mkGoalTypeOps (iops : InvFrameOps) (kind : BupdGoalKind) (newPre : Expr) : Expr :=
  match kind with
  | .reaches onExit pc _ post =>
    mkApp4 (mkConst iops.sepOps.reaches?.get!) onExit pc newPre post
  | .execAt onExit pc _ =>
    iops.mkEntails newPre (mkApp2 (mkConst iops.sepOps.execAt?.get!) onExit pc)
  | .entailsBupd _ rhs =>
    iops.mkEntails newPre (iops.mkBupd rhs)

/-- Eliminate `|==> innerX` (standalone or on the left of `(|==> innerX) ∗ restExpr`) on
    `curGoal` matching `kind`. -/
def applyBupdElimOnGoalOps (iops : InvFrameOps) (curGoal : MVarId) (kind : BupdGoalKind)
    (innerX : Expr) (restExpr? : Option Expr) : MetaM MVarId :=
  curGoal.withContext do
    match restExpr? with
    | none =>
      let mNext ← mkFreshExprSyntheticOpaqueMVar (kind.mkGoalTypeOps iops innerX)
      match kind with
      | .reaches onExit pc _ post =>
        let some nm := iops.reachesBupdElim?
          | throwError "internal error: missing `reachesBupdElim?` in `InvFrameOps`"
        curGoal.assign (mkApp5 (mkConst nm) onExit pc innerX post mNext)
      | .execAt onExit pc _ =>
        let some nm := iops.execAtBupdElim?
          | throwError "internal error: missing `execAtBupdElim?` in `InvFrameOps`"
        curGoal.assign (mkApp4 (mkConst nm) onExit pc innerX mNext)
      | .entailsBupd _ rhs =>
        curGoal.assign (mkApp3 (iops.mkComb iops.bupdBind) innerX rhs mNext)
      return mNext.mvarId!
    | some restExpr =>
      let newPre := iops.mkSepConj innerX restExpr
      let mNext ← mkFreshExprSyntheticOpaqueMVar (kind.mkGoalTypeOps iops newPre)
      match kind with
      | .reaches onExit pc _ post =>
        let some nm := iops.reachesBupdElimPre?
          | throwError "internal error: missing `reachesBupdElimPre?` in `InvFrameOps`"
        curGoal.assign (mkApp6 (mkConst nm) onExit pc innerX restExpr post mNext)
      | .execAt onExit pc _ =>
        let some nm := iops.execAtBupdElimPre?
          | throwError "internal error: missing `execAtBupdElimPre?` in `InvFrameOps`"
        curGoal.assign (mkApp5 (mkConst nm) onExit pc innerX restExpr mNext)
      | .entailsBupd _ rhs =>
        curGoal.assign (mkApp4 (iops.mkComb iops.entailsBupdElimPre) innerX restExpr rhs mNext)
      return mNext.mvarId!

/-- Eliminate `|==> innerA` inside the left payload `((|==> innerA) ∗ remB) ∗ frame` while
    preserving the `(payload ∗ frame)` boundary. -/
def applyBupdInLeftOnGoalOps (iops : InvFrameOps) (curGoal : MVarId) (kind : BupdGoalKind)
    (innerA remB frame : Expr) : MetaM MVarId :=
  curGoal.withContext do
    let newPre := iops.mkSepConj (iops.mkSepConj innerA remB) frame
    let mNext ← mkFreshExprSyntheticOpaqueMVar (kind.mkGoalTypeOps iops newPre)
    match kind with
    | .reaches onExit pc _ post =>
      let some nm := iops.reachesBupdInLeft?
        | throwError "internal error: missing `reachesBupdInLeft?` in `InvFrameOps`"
      curGoal.assign (mkAppN (mkConst nm) #[onExit, pc, innerA, remB, frame, post, mNext])
    | .execAt onExit pc _ =>
      let some nm := iops.execAtBupdInLeft?
        | throwError "internal error: missing `execAtBupdInLeft?` in `InvFrameOps`"
      curGoal.assign (mkAppN (mkConst nm) #[onExit, pc, innerA, remB, frame, mNext])
    | .entailsBupd _ rhs =>
      curGoal.assign (mkApp5 (iops.mkComb iops.entailsBupdInLeft) innerA remB frame rhs mNext)
    return mNext.mvarId!

/-- Apply `hupd : aInst ⊢ |==> bInst` via `hpull : preI ⊢ aInst ∗ preFrame`, continuing on
    `bInst ∗ preFrame`. -/
def applyBupdInPreLeftOnGoalOps (iops : InvFrameOps) (curGoal : MVarId) (kind : BupdGoalKind)
    (preI preFrame aInst bInst hpull hupd : Expr) : MetaM MVarId :=
  curGoal.withContext do
    let newPre := iops.mkSepConj bInst preFrame
    let mCont ← mkFreshExprSyntheticOpaqueMVar (kind.mkGoalTypeOps iops newPre)
    match kind with
    | .reaches onExit pc _ post =>
      let some nm := iops.reachesBupdInPreLeft?
        | throwError "internal error: missing `reachesBupdInPreLeft?` in `InvFrameOps`"
      curGoal.assign (mkAppN (mkConst nm)
        #[onExit, pc, preI, preFrame, aInst, bInst, post, hpull, hupd, mCont])
    | .execAt onExit pc _ =>
      let some nm := iops.execAtBupdInPreLeft?
        | throwError "internal error: missing `execAtBupdInPreLeft?` in `InvFrameOps`"
      curGoal.assign (mkAppN (mkConst nm)
        #[onExit, pc, preI, preFrame, aInst, bInst, hpull, hupd, mCont])
    | .entailsBupd _ rhs =>
      curGoal.assign (mkAppN (iops.mkComb iops.entailsBupdInPreLeft)
        #[preI, preFrame, aInst, bInst, rhs, hpull, hupd, mCont])
    return mCont.mvarId!

/-- Record of an unpacked `∃ₛ` binder or `⌜φ⌝` pure hypothesis introduced by `sym_bupd`. -/
structure UnpackedBupdItem where
  /-- Current local-context user name of the introduced hypothesis/variable. -/
  userName : Name
  /-- Clean fallback base name (used when no explicit `as` pattern covers this item). -/
  cleanBase : Name
  /-- `true` for a `⌜φ⌝` pure fact, `false` for an `∃ₛ` binder. -/
  isPure : Bool
  deriving Inhabited

/-- Unpack exposed `∃ₛ` binders, nested `|==>` modalities, and `⌜φ⌝` pure facts ONLY from the
    newly introduced payload `X` (where the precondition is `X ∗ Frame` if `hasFrame`, or `X`
    otherwise), then right-associate the precondition cleanly. -/
def unpackBupdPayloadOps (iops : InvFrameOps) (mvarId0 : MVarId)
    (hasFrame0 : Bool) (useTempNames : Bool) :
    MetaM (MVarId × Array UnpackedBupdItem) := do
  let ops := iops.sepOps
  let mut curGoal := mvarId0
  let mut hasFrame := hasFrame0
  let mut items : Array UnpackedBupdItem := #[]
  let mut fuel : Nat := 128

  while fuel > 0 do
    fuel := fuel - 1
    let step? ← curGoal.withContext do
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some kind ← classifyBupdGoalOps? iops gTy
        | return none
      let isReaches := match kind with | .reaches .. => true | _ => false
      let P := kind.pre.cleanupAnnotations
      let (X, frame?) :=
        if hasFrame && P.isAppOfArity ops.sepConj 2 then
          (P.getArg! 0, some (P.getArg! 1))
        else
          (P, none)

      -- Step A: Hoist and eliminate `∃ₛ` inside `X` only
      if let some (exExpr, hHoistX) ← hoistSepExistsInExprOps? iops X then
        let some (dom, fn) := iops.asSepExists? exExpr | return none
        let uLvl ← getLevel dom
        let rawBinderNm := match fn.cleanupAnnotations with
          | .lam nm _ _ _ => nm
          | _ => `x
        let cleanBase := cleanBinderBaseName rawBinderNm `x
        let (exFull, hFullEq) ← match frame? with
          | none => Pure.pure (exExpr, hHoistX)
          | some frame =>
            let hLift := iops.mkSepExistsSepConjLeft uLvl dom fn frame
            let fnWithFrame := match fn.cleanupAnnotations with
              | .lam nm bTy body bi =>
                Expr.lam nm bTy (iops.mkSepConj body frame) bi
              | _ =>
                Expr.lam cleanBase dom (iops.mkSepConj (mkApp fn (.bvar 0)) frame) .default
            let exOut := iops.mkSepExists uLvl dom fnWithFrame
            let hJoined ←
              if X == exExpr then
                Pure.pure hLift
              else
                let congFn := Expr.lam `_s iops.mkPropTy (iops.mkSepConj (.bvar 0) frame) .default
                let hCong ← mkCongrArg congFn hHoistX
                mkEqTrans hCong hLift
            let hCast ← mkExpectedTypeHint hJoined (← mkEq P exOut)
            Pure.pure (exOut, hCast)
        let gHoisted ← if P == exFull then Pure.pure curGoal else rewriteGoalPreEqOps iops curGoal exFull hFullEq
        return ← gHoisted.withContext do
          let introNm ← freshUserName (if useTempNames then `__sym_bupd_tmp else cleanBase)
          let some (_, fnFull) := iops.asSepExists? exFull
            | throwError "sym_bupd: internal existential extraction failed"
          let ghTy := (← instantiateMVars (← gHoisted.getType)).cleanupAnnotations
          if isReaches then
            let some rNm := ops.reaches?
              | throwError "internal error: missing `reaches?` in `InvFrameOps`"
            let some exLeftNm := iops.reachesExistsLeft?
              | throwError "internal error: missing `reachesExistsLeft?` in `InvFrameOps`"
            let onExit := ghTy.getArg! 0
            let pc := ghTy.getArg! 1
            let post := ghTy.getArg! 3
            let forallTy := Expr.forallE introNm dom
              (mkApp4 (mkConst rNm) onExit pc ((mkApp fnFull (.bvar 0)).headBeta) post) .default
            let mForall ← mkFreshExprSyntheticOpaqueMVar forallTy
            let lvls := if iops.sepExistsIsPoly then [uLvl] else []
            gHoisted.assign (mkApp6 (mkConst exLeftNm lvls) dom onExit pc fnFull post mForall)
            let (_, gAfterIntro) ← mForall.mvarId!.intro1P
            return some (gAfterIntro, frame?.isSome, some { userName := introNm, cleanBase, isPure := false })
          else
            let Q := ghTy.getArg! 1
            let forallTy := Expr.forallE introNm dom
              (iops.mkEntails ((mkApp fnFull (.bvar 0)).headBeta) Q) .default
            let mForall ← mkFreshExprSyntheticOpaqueMVar forallTy
            gHoisted.assign (iops.mkSepExistsElim uLvl dom fnFull Q mForall)
            let (_, gAfterIntro) ← mForall.mvarId!.intro1P
            return some (gAfterIntro, frame?.isSome, some { userName := introNm, cleanBase, isPure := false })

      -- Step B: Eliminate any nested `|==> _` atom inside `X`
      let flatX ← flattenSepConjOps X ops
      let mut bupdIdx? : Option (Nat × Expr × Expr) := none
      for i in [0 : flatX.atoms.size] do
        let a := flatX.atoms[i]!
        let ac := a.cleanupAnnotations
        if let some inner := iops.isBupdApp? ac then
          bupdIdx? := some (i, a, inner)
          break
      if let some (bIdx, bAtom, innerA) := bupdIdx? then
        let mut remXAtoms : Array Expr := Array.mkEmpty (flatX.atoms.size - 1)
        for i in [0 : flatX.atoms.size] do
          if i != bIdx then
            remXAtoms := remXAtoms.push flatX.atoms[i]!
        if remXAtoms.isEmpty then
          let gPulled ←
            if X == bAtom then
              Pure.pure curGoal
            else
              let some hXEq ← SepTacImpl.proveSepPermEqOps X bAtom ops
                | throwError "sym_bupd: internal nested `|==>` permutation failed on `{X}`"
              match frame? with
              | none => rewriteGoalPreEqOps iops curGoal bAtom hXEq
              | some frame =>
                let congFn := Expr.lam `_s iops.mkPropTy (iops.mkSepConj (.bvar 0) frame) .default
                let hPEq ← mkCongrArg congFn hXEq
                rewriteGoalPreEqOps iops curGoal (iops.mkSepConj bAtom frame) hPEq
          let gNext ← gPulled.withContext do
            let some k2 ← classifyBupdGoalOps? iops (← gPulled.getType)
              | throwError "sym_bupd: internal goal classification lost"
            applyBupdElimOnGoalOps iops gPulled k2 innerA frame?
          return some (gNext, frame?.isSome, none)
        else
          let (remXExpr, _) := unflattenSepBigOps remXAtoms ops
          let targetX := iops.mkSepConj bAtom remXExpr
          let gPulled ←
            if X == targetX then
              Pure.pure curGoal
            else
              let some hXEq ← SepTacImpl.proveSepPermEqOps X targetX ops
                | throwError "sym_bupd: internal nested `|==>` permutation failed on `{X}`"
              match frame? with
              | none => rewriteGoalPreEqOps iops curGoal targetX hXEq
              | some frame =>
                let congFn := Expr.lam `_s iops.mkPropTy (iops.mkSepConj (.bvar 0) frame) .default
                let hPEq ← mkCongrArg congFn hXEq
                rewriteGoalPreEqOps iops curGoal (iops.mkSepConj targetX frame) hPEq
          let gNext ← gPulled.withContext do
            let some k2 ← classifyBupdGoalOps? iops (← gPulled.getType)
              | throwError "sym_bupd: internal goal classification lost"
            match frame? with
            | none => applyBupdElimOnGoalOps iops gPulled k2 innerA (some remXExpr)
            | some frame => applyBupdInLeftOnGoalOps iops gPulled k2 innerA remXExpr frame
          return some (gNext, frame?.isSome, none)

      -- Step C: Extract any `⌜φ⌝` pure atom inside `X`
      let mut pureIdx? : Option (Nat × Expr × Expr) := none
      for i in [0 : flatX.atoms.size] do
        let a := flatX.atoms[i]!
        let ac := a.cleanupAnnotations
        if let some phi := iops.isPureApp? ac then
          pureIdx? := some (i, a, phi)
          break
      let some (pIdx, pureAtom, phiExpr) := pureIdx?
        | return none
      let mut remXAtoms : Array Expr := Array.mkEmpty (flatX.atoms.size - 1)
      for i in [0 : flatX.atoms.size] do
        if i != pIdx then
          remXAtoms := remXAtoms.push flatX.atoms[i]!
      let isTruePhi := phiExpr.cleanupAnnotations.isConstOf ``True
      let (targetPre, restAfterPure, nextHasFrame, hPullPre) ←
        if remXAtoms.isEmpty then
          match frame? with
          | none =>
            let tgt := iops.mkSepConj pureAtom iops.mkEmp
            let hEq ←
              if X == pureAtom then
                mkEqSymm (mkApp (iops.mkComb iops.sepConjEmp) pureAtom)
              else
                let some prf ← SepTacImpl.proveSepPermEqOps X tgt ops
                  | throwError "sym_bupd: internal pure-atom permutation failed on `{X}`"
                Pure.pure prf
            Pure.pure (tgt, iops.mkEmp, false, hEq)
          | some frame =>
            let tgt := iops.mkSepConj pureAtom frame
            let hEq ←
              if X == pureAtom then
                Pure.pure (mkApp2 (mkConst ``Eq.refl [Level.one]) iops.mkPropTy P)
              else
                let some hXEq ← SepTacImpl.proveSepPermEqOps X pureAtom ops
                  | throwError "sym_bupd: internal pure-atom permutation failed on `{X}`"
                let congFn := Expr.lam `_s iops.mkPropTy (iops.mkSepConj (.bvar 0) frame) .default
                mkCongrArg congFn hXEq
            Pure.pure (tgt, frame, false, hEq)
        else
          let (remXExpr, _) := unflattenSepBigOps remXAtoms ops
          let targetX := iops.mkSepConj pureAtom remXExpr
          let hXEq ←
            if X == targetX then
              Pure.pure (mkApp2 (mkConst ``Eq.refl [Level.one]) iops.mkPropTy X)
            else
              let some prf ← SepTacImpl.proveSepPermEqOps X targetX ops
                | throwError "sym_bupd: internal pure-atom permutation failed on `{X}`"
              Pure.pure prf
          match frame? with
          | none =>
            Pure.pure (targetX, remXExpr, false, hXEq)
          | some frame =>
            let rest := iops.mkSepConj remXExpr frame
            let tgt := iops.mkSepConj pureAtom rest
            let hAssoc := mkApp3 (iops.mkComb iops.sepConjAssoc) pureAtom remXExpr frame
            let hEq ←
              if X == targetX then
                Pure.pure hAssoc
              else
                let congFn := Expr.lam `_s iops.mkPropTy (iops.mkSepConj (.bvar 0) frame) .default
                let hCong ← mkCongrArg congFn hXEq
                mkEqTrans hCong hAssoc
            Pure.pure (tgt, rest, true, hEq)
      let gPulled ←
        if P == targetPre then Pure.pure curGoal else rewriteGoalPreEqOps iops curGoal targetPre hPullPre
      return ← gPulled.withContext do
        let gpTy := (← instantiateMVars (← gPulled.getType)).cleanupAnnotations
        if isTruePhi then
          if isReaches then
            let some rNm := ops.reaches?
              | throwError "internal error: missing `reaches?` in `InvFrameOps`"
            let some pureLeftNm := iops.reachesPureLeft?
              | throwError "internal error: missing `reachesPureLeft?` in `InvFrameOps`"
            let onExit := gpTy.getArg! 0
            let pc := gpTy.getArg! 1
            let post := gpTy.getArg! 3
            let mNext ← mkFreshExprSyntheticOpaqueMVar
              (mkApp4 (mkConst rNm) onExit pc restAfterPure post)
            let lamPrf := Expr.lam `_ phiExpr mNext .default
            gPulled.assign (mkApp6 (mkConst pureLeftNm) onExit pc phiExpr restAfterPure post lamPrf)
            return some (mNext.mvarId!, nextHasFrame, none)
          else
            let Q := gpTy.getArg! 1
            let mNext ← mkFreshExprSyntheticOpaqueMVar (iops.mkEntails restAfterPure Q)
            let lamPrf := Expr.lam `_ phiExpr mNext .default
            gPulled.assign (mkApp4 (iops.mkComb iops.pureSepConjElimLeft) phiExpr restAfterPure Q lamPrf)
            return some (mNext.mvarId!, nextHasFrame, none)
        else
          let initHypNm ←
            if useTempNames then
              freshUserName `__sym_bupd_tmp
            else if phiExpr.cleanupAnnotations.isAppOfArity ``And 2 then
              freshUserName `_hbupd_tmp
            else
              freshUserName `hbupd
          if isReaches then
            let some rNm := ops.reaches?
              | throwError "internal error: missing `reaches?` in `InvFrameOps`"
            let some pureLeftNm := iops.reachesPureLeft?
              | throwError "internal error: missing `reachesPureLeft?` in `InvFrameOps`"
            let onExit := gpTy.getArg! 0
            let pc := gpTy.getArg! 1
            let post := gpTy.getArg! 3
            let impTy := Expr.forallE initHypNm phiExpr
              (mkApp4 (mkConst rNm) onExit pc restAfterPure post) .default
            let mImp ← mkFreshExprSyntheticOpaqueMVar impTy
            gPulled.assign (mkApp6 (mkConst pureLeftNm) onExit pc phiExpr restAfterPure post mImp)
            let (fid, gIntro) ← mImp.mvarId!.intro1P
            if useTempNames then
              return some (gIntro, nextHasFrame, some { userName := initHypNm, cleanBase := `hbupd, isPure := true })
            else
              let (gSplit, _) ← splitIntroducedPureHyp gIntro fid #[] 0
              return some (gSplit, nextHasFrame, none)
          else
            let Q := gpTy.getArg! 1
            let impTy := Expr.forallE initHypNm phiExpr
              (iops.mkEntails restAfterPure Q) .default
            let mImp ← mkFreshExprSyntheticOpaqueMVar impTy
            gPulled.assign (mkApp4 (iops.mkComb iops.pureSepConjElimLeft) phiExpr restAfterPure Q mImp)
            let (fid, gIntro) ← mImp.mvarId!.intro1P
            if useTempNames then
              return some (gIntro, nextHasFrame, some { userName := initHypNm, cleanBase := `hbupd, isPure := true })
            else
              let (gSplit, _) ← splitIntroducedPureHyp gIntro fid #[] 0
              return some (gSplit, nextHasFrame, none)

    match step? with
    | some (gNext, nextHasFrame, item?) =>
      curGoal := gNext
      hasFrame := nextHasFrame
      if let some it := item? then
        items := items.push it
      if !nextHasFrame && !hasFrame0 then
        Pure.pure ()
      else if hasFrame0 && !nextHasFrame then
        break
    | none =>
      break

  -- Right-associate the spatial precondition cleanly (and drop any leftover `emp` unit)
  curGoal ← curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    let some kind ← classifyBupdGoalOps? iops gTy
      | return curGoal
    let P := kind.pre
    let flat ← flattenSepConjOps P ops
    let (canonP, _) := unflattenSepBigOps flat.atoms ops
    if canonP == P then
      return curGoal
    if let some hEq ← SepTacImpl.proveSepPermEqOps P canonP ops then
      return (← rewriteGoalPreEqOps iops curGoal canonP hEq)
    return curGoal

  return (curGoal, items)

/-- ISA-neutral core implementation of bare `sym_bupd`: scans top-level `∗`-atoms of the
    precondition, eliminates ALL `|==> X` atoms, and unpacks exposed `∃ₛ` / `⌜φ⌝` atoms. -/
def symBupdBareOpsCore (iops : InvFrameOps) (mvarId0 : MVarId) (useTempNames : Bool) :
    MetaM (MVarId × Array UnpackedBupdItem) :=
  withInvFrameRecDepth do
  let ops := iops.sepOps
  let mut curGoal := mvarId0
  let mut allItems : Array UnpackedBupdItem := #[]
  let mut eliminated : Nat := 0
  let mut fuel : Nat := 128

  while fuel > 0 do
    fuel := fuel - 1
    let step? ← curGoal.withContext do
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some kind ← classifyBupdGoalOps? iops gTy
        | throwError "sym_bupd: expected `Reaches`, `P ⊢ ExecAt ...`, or `P ⊢ |==> Q` goal, got:\n  {gTy}"
      let P := kind.pre
      let flat ← flattenSepConjOps P ops
      let mut found? : Option (Nat × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        let a := flat.atoms[i]!
        let ac := a.cleanupAnnotations
        if let some inner := iops.isBupdApp? ac then
          found? := some (i, a, inner)
          break
      let some (bIdx, bAtom, innerX) := found?
        | return none
      let mut remAtoms : Array Expr := Array.mkEmpty (flat.atoms.size - 1)
      for i in [0 : flat.atoms.size] do
        if i != bIdx then
          remAtoms := remAtoms.push flat.atoms[i]!
      if remAtoms.isEmpty then
        let gPulled ←
          if P == bAtom then
            Pure.pure curGoal
          else
            let some hPerm ← SepTacImpl.proveSepPermEqOps P bAtom ops
              | throwError "sym_bupd: internal `|==>` permutation failed on `{P}`"
            rewriteGoalPreEqOps iops curGoal bAtom hPerm
        let gElim ← gPulled.withContext do
          let some k2 ← classifyBupdGoalOps? iops (← gPulled.getType)
            | throwError "sym_bupd: internal goal classification lost"
          applyBupdElimOnGoalOps iops gPulled k2 innerX none
        let (gUnpacked, newItems) ← unpackBupdPayloadOps iops gElim (hasFrame0 := false) useTempNames
        return some (gUnpacked, newItems)
      else
        let (restExpr, _) := unflattenSepBigOps remAtoms ops
        let targetP := iops.mkSepConj bAtom restExpr
        let gPulled ←
          if P == targetP then
            Pure.pure curGoal
          else
            let some hPerm ← SepTacImpl.proveSepPermEqOps P targetP ops
              | throwError "sym_bupd: internal `|==>` permutation failed on `{P}`"
            rewriteGoalPreEqOps iops curGoal targetP hPerm
        let gElim ← gPulled.withContext do
          let some k2 ← classifyBupdGoalOps? iops (← gPulled.getType)
            | throwError "sym_bupd: internal goal classification lost"
          applyBupdElimOnGoalOps iops gPulled k2 innerX (some restExpr)
        let (gUnpacked, newItems) ← unpackBupdPayloadOps iops gElim (hasFrame0 := true) useTempNames
        return some (gUnpacked, newItems)

    match step? with
    | some (gNext, newItems) =>
      curGoal := gNext
      eliminated := eliminated + 1
      allItems := allItems ++ newItems
    | none =>
      break

  if eliminated == 0 then
    throwError "sym_bupd: no `|==> _` atom found in precondition; pass an update lemma via `sym_bupd h`"
  return (curGoal, allItems)

/-- ISA-neutral core implementation of `sym_bupd <lemma>`: applies a frame-preserving basic update
    lemma `∀ xs, A ⊢ |==> B` against the spatial precondition, using `pullAtomsToFrontOps` (fast
    path) with fallback to `SepTacImpl.sepCancelOrFrameCore` for sub-slice carving and pure-on-`A`
    obligations, then unpacks exposed `∃ₛ` / `⌜φ⌝` atoms from `B`. -/
def symBupdLemmaOpsCore (iops : InvFrameOps) (mvarId0 : MVarId) (prf : Expr)
    (useTempNames : Bool) :
    MetaM (MVarId × List MVarId × Array UnpackedBupdItem) :=
  withInvFrameRecDepth do
  let ops := iops.sepOps
  mvarId0.withContext do
    let gTy := (← instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    let some kind ← classifyBupdGoalOps? iops gTy
      | throwError "sym_bupd: expected `Reaches`, `P ⊢ ExecAt ...`, or `P ⊢ |==> Q` goal, got:\n  {gTy}"
    let prfType ← inferType prf
    let (xs, bis, conclRaw) ← forallMetaTelescopeReducing prfType
    let appliedPrf := mkAppN prf xs
    let concl0 := (← instantiateMVars conclRaw).cleanupAnnotations
    let concl ←
      if iops.isEntailsApp concl0 then Pure.pure concl0
      else Pure.pure (← withReducible (whnf concl0)).cleanupAnnotations
    unless iops.isEntailsApp concl do
      throwError "sym_bupd: expected update lemma concluding `A ⊢ |==> B`, got:\n  {concl}"
    let aPat := concl.getArg! 0
    let rhs0 := (concl.getArg! 1).cleanupAnnotations
    let rhsC ←
      if (iops.isBupdApp? rhs0).isSome then Pure.pure rhs0
      else Pure.pure (← withReducible (whnf rhs0)).cleanupAnnotations
    let some bPat := iops.isBupdApp? rhsC
      | throwError "sym_bupd: expected update lemma concluding `A ⊢ |==> B`, got:\n  {concl}"

    let pre := kind.pre
    let saved ← saveState
    let fastRes? : Option (Expr × Expr × Array MVarId) ←
      try
        let pull ← pullAtomsToFrontOps pre aPat true ops
        let preI ← instantiateMVars pre
        let aInst ← instantiateMVars aPat
        let frameI ← instantiateMVars pull.frameExpr
        let eqPrfI ← instantiateMVars pull.eqProof
        let hpull := mkApp3 (ops.mkComb ops.entailsOfEq)
          preI (iops.mkSepConj aInst frameI) eqPrfI
        Pure.pure (some (frameI, hpull, #[]))
      catch _ =>
        restoreState saved
        Pure.pure none

    let (preFrame0, hpull0, frameSideGoals) ← match fastRes? with
      | some res => Pure.pure res
      | none =>
        let preMVar ← mkFreshExprMVar (some iops.mkPropTy)
        let pullTy := iops.mkEntails pre (iops.mkSepConj aPat preMVar)
        let mPull ← mkFreshExprSyntheticOpaqueMVar pullTy
        let remGoals ← SepTacImpl.sepCancelOrFrameCore mPull.mvarId! true
        let mut pureSides : Array MVarId := #[]
        let mut frameGoal? : Option MVarId := none
        for rg in remGoals do
          let rgTy ← rg.withContext do instantiateMVars (← rg.getType)
          let rgC := rgTy.cleanupAnnotations
          if iops.isEntailsApp rgC then
            if (rgC.getArg! 1).cleanupAnnotations == preMVar then
              if frameGoal?.isSome then
                throwError "sym_bupd: internal multiple frame residuals while matching `{aPat}`"
              frameGoal? := some rg
            else
              throwError "sym_bupd: could not match update precondition\n  {← instantiateMVars aPat}\nin spatial context\n  {pre}\nresidual obligation:\n  {rgTy}"
          else if ← rg.withContext do isProp rgTy then
            pureSides := pureSides.push rg
          else
            throwError "sym_bupd: could not match update precondition\n  {← instantiateMVars aPat}\nin spatial context\n  {pre}\nresidual obligation:\n  {rgTy}"
        if let some fg := frameGoal? then
          fg.withContext do
            let fgTy := (← instantiateMVars (← fg.getType)).cleanupAnnotations
            let lhsRem := fgTy.getArg! 0
            unless ← isDefEq preMVar lhsRem do
              throwError "sym_bupd: failed to bind frame `{lhsRem}` while matching `{aPat}`"
            fg.assign (mkApp (ops.mkComb ops.entailsRefl) lhsRem)
        else if !(← preMVar.mvarId!.isAssigned) then
          throwError "sym_bupd: could not match update precondition\n  {← instantiateMVars aPat}\nin spatial context\n  {pre}"
        let frameI ← instantiateMVars preMVar
        let hpullI ← instantiateMVars mPull
        Pure.pure (frameI, hpullI, pureSides)

    let mut sideGoals : Array MVarId := frameSideGoals
    for idx in [0 : xs.size] do
      let xMVar := xs[idx]!.mvarId!
      if !(← xMVar.isAssigned) then
        let bi := bis[idx]!
        let xTy ← instantiateMVars (← xMVar.getType)
        if bi.isInstImplicit then
          if let some inst ← synthInstance? xTy then
            xMVar.assign inst
          else
            throwError "sym_bupd: failed to synthesize typeclass instance:\n  {xTy}"
        else if (← isProp xTy) then
          if let some sg ← SepTacImpl.tryCloseSideObligation xMVar then
            sideGoals := sideGoals.push sg
        else
          throwError "sym_bupd: could not infer parameter of type:\n  {xTy}"

    let preI ← instantiateMVars pre
    let preFrame ← instantiateMVars preFrame0
    let aInst ← instantiateMVars aPat
    let bInst ← instantiateMVars bPat
    let hpull ← instantiateMVars hpull0
    let hupd ← instantiateMVars appliedPrf

    let mCont ← applyBupdInPreLeftOnGoalOps iops mvarId0 kind preI preFrame aInst bInst hpull hupd
    let (gUnpacked, items) ← unpackBupdPayloadOps iops mCont (hasFrame0 := true) useTempNames
    return (gUnpacked, sideGoals.toList, items)

/-- Syntactic shape of a top-level `rcasesPatLo` element for clean variable renaming vs `rcases`. -/
inductive SimpleBupdPat where
  | ident (id : Ident)
  | wildcard
  | clear
  | tuple (elems : Array (TSyntax ``Lean.Parser.Tactic.rcasesPatLo))
  | complex
  deriving Inhabited

/-- Classify a `Lean.Parser.Tactic.rcasesPatLo` syntactically (unwrapping trivial 1-alt wrappers
    and outer parentheses). -/
partial def classifyBupdRcasesPat (pat : TSyntax ``Lean.Parser.Tactic.rcasesPatLo) :
    SimpleBupdPat :=
  match pat with
  | `(Lean.Parser.Tactic.rcasesPatLo| $med:rcasesPatMed) =>
    match med with
    | `(Lean.Parser.Tactic.rcasesPatMed| $ps:rcasesPat|*) =>
      let elems := ps.getElems
      if elems.size != 1 then
        .complex
      else
        match elems[0]! with
        | `(rcasesPat| $id:ident) =>
          if id.getId == `rfl then .complex else .ident id
        | `(rcasesPat| _) => .wildcard
        | `(rcasesPat| -) => .clear
        | `(rcasesPat| ⟨$[$ts],*⟩) => .tuple ts
        | `(rcasesPat| ($inner:rcasesPatLo)) => classifyBupdRcasesPat inner
        | _ => .complex
    | _ => .complex
  | _ => .complex

/-- Split all `isPure` items in `items` across their `And` conjuncts into fresh temp hypotheses
    on `g0`, returning the updated goal and expanded `UnpackedBupdItem` array. -/
def expandPureAndBupdItems (g0 : MVarId) (items : Array UnpackedBupdItem) :
    MetaM (MVarId × Array UnpackedBupdItem) := do
  let mut curGoal := g0
  let mut out : Array UnpackedBupdItem := #[]
  for it in items do
    if !it.isPure then
      out := out.push it
    else
      let (gNext, extra) ← curGoal.withContext do
        let some decl := (← getLCtx).findFromUserName? it.userName
          | return (curGoal, #[it])
        let leaves ← collectAndPropLeaves (mkFVar decl.fvarId) decl.type
        if leaves.size ≤ 1 then
          return (curGoal, #[it])
        let mut g := curGoal
        let mut subItems : Array UnpackedBupdItem := #[]
        for (leafTy, leafPrf) in leaves do
          let tmpNm ← g.withContext do freshUserName `__sym_bupd_tmp
          let gAssert ← g.assert tmpNm leafTy leafPrf
          let (_, gIntro) ← gAssert.intro1P
          g := gIntro
          subItems := subItems.push { userName := tmpNm, cleanBase := it.cleanBase, isPure := true }
        g ← try g.clear decl.fvarId catch _ => Pure.pure g
        return (g, subItems)
      curGoal := gNext
      out := out ++ extra
  return (curGoal, out)

/-- Count how many items `expandPureAndBupdItems` would produce on `g0` without modifying `g0`. -/
def countExpandedPureAndItems (g0 : MVarId) (items : Array UnpackedBupdItem) : MetaM Nat :=
  g0.withContext do
    let mut total : Nat := 0
    for it in items do
      if !it.isPure then
        total := total + 1
      else
        match (← getLCtx).findFromUserName? it.userName with
        | none => total := total + 1
        | some decl =>
          let leaves ← collectAndPropLeaves (mkFVar decl.fvarId) decl.type
          total := total + Nat.max 1 leaves.size
    return total

/-- Apply an optional `as [b1, b2, ...]` (bracket) or `as <rcasesPat>` binder pattern to the
    unpacked `UnpackedBupdItem`s on `mainGoal`, returning the resulting main goal list. -/
def applySymBupdBinders (mainGoal : MVarId) (items0 : Array UnpackedBupdItem)
    (bracketIds? : Option (Array Ident))
    (rcasesPat? : Option (TSyntax ``Lean.Parser.Tactic.rcasesPatLo)) :
    TacticM (List MVarId) := do
  if let some ids := bracketIds? then
    if items0.isEmpty && !ids.isEmpty then
      throwError "sym_bupd: `as [...]` binder list given, but update produced no `∃ₛ` binders or `⌜φ⌝` facts"
    let (gExp, items) ← expandPureAndBupdItems mainGoal items0
    let mut curGoal := gExp
    for k in [0 : items.size] do
      let it := items[k]!
      curGoal ← curGoal.withContext do
        let some decl := (← getLCtx).findFromUserName? it.userName
          | return curGoal
        let targetNm ←
          if k < ids.size then
            let raw := ids[k]!.getId
            if raw.isAnonymous || raw == `_ then
              freshUserName (Name.mkSimple s!"_{it.cleanBase}")
            else
              Pure.pure raw
          else
            freshUserName it.cleanBase
        let gRenamed ← curGoal.rename decl.fvarId targetNm
        if k < ids.size && !ids[k]!.getId.isAnonymous && ids[k]!.getId != `_ then
          gRenamed.withContext do
            Term.addLocalVarInfo ids[k]! (mkFVar decl.fvarId)
        return gRenamed
    return [curGoal]

  let some pat := rcasesPat?
    | return [mainGoal]

  let topClass := classifyBupdRcasesPat pat
  if items0.isEmpty then
    match topClass with
    | .tuple elems =>
      if elems.isEmpty then
        return [mainGoal]
      else
        throwErrorAt pat "sym_bupd: `as` pattern given, but update produced no `∃ₛ` binders or `⌜φ⌝` facts"
    | _ =>
      throwErrorAt pat "sym_bupd: `as` pattern given, but update produced no `∃ₛ` binders or `⌜φ⌝` facts"

  let (gStart, items) ← match topClass with
    | .tuple elems =>
      if items0.size > 1 && elems.size > items0.size then
        let hasNonLastAnd ← mainGoal.withContext do
          let mut found := false
          for k in [0 : items0.size - 1] do
            let it := items0[k]!
            if it.isPure then
              if let some decl := (← getLCtx).findFromUserName? it.userName then
                if decl.type.cleanupAnnotations.isAppOfArity ``And 2 then
                  found := true
                  break
          return found
        if hasNonLastAnd then
          let splitCnt ← countExpandedPureAndItems mainGoal items0
          if splitCnt == elems.size then
            expandPureAndBupdItems mainGoal items0
          else
            Pure.pure (mainGoal, items0)
        else
          Pure.pure (mainGoal, items0)
      else
        Pure.pure (mainGoal, items0)
    | _ => Pure.pure (mainGoal, items0)

  let patAssign : Array (Option (TSyntax ``Lean.Parser.Tactic.rcasesPatLo)) ←
    if items.size == 1 then
      match topClass with
      | .tuple elems =>
        if elems.size == 1 then
          Pure.pure #[some elems[0]!]
        else
          Pure.pure #[some pat]
      | _ => Pure.pure #[some pat]
    else
      match topClass with
      | .tuple elems =>
        let mut arr : Array (Option (TSyntax ``Lean.Parser.Tactic.rcasesPatLo)) := #[]
        for k in [0 : items.size] do
          if k + 1 < items.size then
            arr := arr.push (if k < elems.size then some elems[k]! else none)
          else
            if elems.size > items.size then
              let tail := elems.extract k elems.size
              let tailPat : TSyntax ``Lean.Parser.Tactic.rcasesPatLo ←
                `(Lean.Parser.Tactic.rcasesPatLo| ⟨$[$tail],*⟩)
              arr := arr.push (some tailPat)
            else if k < elems.size then
              arr := arr.push (some elems[k]!)
            else
              arr := arr.push none
        Pure.pure arr
      | _ =>
        let mut arr : Array (Option (TSyntax ``Lean.Parser.Tactic.rcasesPatLo)) := #[some pat]
        for _ in [1 : items.size] do
          arr := arr.push none
        Pure.pure arr

  let mut activeGoals : List MVarId := [gStart]
  for k in [0 : items.size] do
    let it := items[k]!
    let p? := patAssign[k]!
    let mut nextGoals : Array MVarId := #[]
    for g in activeGoals do
      let decl? ← g.withContext do Pure.pure ((← getLCtx).findFromUserName? it.userName)
      let some decl := decl?
        | nextGoals := nextGoals.push g
          continue
      match p? with
      | none =>
        let gClean ← g.withContext do
          if it.isPure then
            let initNm ←
              if decl.type.cleanupAnnotations.isAppOfArity ``And 2 then
                freshUserName `_hbupd_tmp
              else
                freshUserName it.cleanBase
            let gRen ← g.rename decl.fvarId initNm
            let (gSplit, _) ← splitIntroducedPureHyp gRen decl.fvarId #[] 0
            return gSplit
          else
            let nm ← freshUserName it.cleanBase
            g.rename decl.fvarId nm
        nextGoals := nextGoals.push gClean
      | some pStx =>
        match classifyBupdRcasesPat pStx with
        | .ident id =>
          let gRen ← g.withContext do
            let gR ← g.rename decl.fvarId id.getId
            gR.withContext do
              Term.addLocalVarInfo id (mkFVar decl.fvarId)
            return gR
          nextGoals := nextGoals.push gRen
        | .wildcard =>
          let gRen ← g.withContext do
            let nm ← freshUserName (Name.mkSimple s!"_{it.cleanBase}")
            g.rename decl.fvarId nm
          nextGoals := nextGoals.push gRen
        | .clear =>
          let gClr ← g.tryClear decl.fvarId
          nextGoals := nextGoals.push gClr
        | .tuple _ | .complex =>
          let savedGoals ← getGoals
          setGoals [g]
          let tgtId := mkIdentFrom pStx it.userName
          evalTactic (← `(tactic| rcases $tgtId:ident with $pStx:rcasesPatLo))
          let produced ← getGoals
          setGoals savedGoals
          for pg in produced do
            nextGoals := nextGoals.push pg
    activeGoals := nextGoals.toList

  return activeGoals

end InvFrameCoreImpl

end AtomSep

end
