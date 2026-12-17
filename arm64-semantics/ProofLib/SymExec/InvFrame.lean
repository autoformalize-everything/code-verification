/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.ABI
public import ProofLib.Sep.Tactics
public import ProofLib.SymExec.Stepper
public import ProofLib.SymExec.InvFrameCore
public meta import Lean
public meta import ProofLib.Logic.ABI
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.SymExec.Stepper
public meta import ProofLib.SymExec.InvFrameCore

/-!
# Invariant Opening/Packing & Loop-Frame Tactics (`ProofLib.SymExec.InvFrame`)

- **Layer / Role**: Untrusted proof automation (`ProofLib:Proof`, zero `Iris` or `Model` imports).
- **Purpose**: Provides interactive separation-logic invariant and loop-framing tactics for
  `AbiCallOk`, `Reaches`, and `Entails` goals:
  1. `sym_open_inv`: Opens `AbiCallOk` (via `AbiCallOk.of_exact_stack` when applicable), selectively
     unfolds named invariant definitions ONLY in the spatial precondition (leaving the postcondition
     folded), hoists and introduces all `∃ₛ` binders with clean names, extracts all `⌜φ⌝` pure
     conjuncts into atomic local hypotheses, and right-associates the spatial precondition.
  2. `sym_pack_post`: Steps `RET` / closes `Reaches.ret` (when on a `Reaches` goal), selectively
     unfolds named (or existential-bearing) invariant definitions ONLY on the RHS postcondition,
     hoists `∃ₛ` binders out of separating conjunctions to instantiate `[w1, w2, ...]`, runs
     `sep_frame`, and splits/discharges pure side conditions leaving only non-trivial `Prop` goals.
  3. `sym_frame_keep`: Partitions the spatial precondition in `O(n log n)` (via reflected `sepBig`
     permutation, zero `ac_rfl`) into `ctx ∗ regsOwn rb ∗ active_1 ∗ ... ∗ active_k ∗ FrameRest`,
     optionally binding `let frameName : SepProp := FrameRest` as an opaque local definition.
  4. `sym_latch_regs` / `sym_generalize_regs`: Generalizes mutating loop-carried registers inside
     `regsOwn (MachineRegs.mk ...)` (either replacing listed registers `[x8, x9, ...]` with fresh
     variables or generalizing the entire bank to `rbLoop : MachineRegs` while keeping equality
     hypotheses `hsp`, `hx19`, ... for preserved registers), warning when an unspilled `x30`
     referenced in a `Reaches` postcondition is generalized away (`atomsep.symexec.lintX30`).
  5. `sym_bupd`: Eliminates `|==> X` atoms in the spatial precondition (bare `sym_bupd`) or applies
     frame-preserving basic update lemmas `A ⊢ |==> B` (`sym_bupd h`, `sym_bupd [h1, h2, ...]`) on
     `Reaches`, `P ⊢ ExecAt`, and `P ⊢ |==> Q` goals, unpacking exposed `∃ₛ` / `⌜φ⌝` atoms with
     optional `as <rcasesPat>` / `as [...]` binder patterns.
-/

@[expose] public section

namespace AtomSep

open Arm64 Arm64.Obj Arm64.Process

/-! ## 1. Kernel Congruence & Existential/Return Bridge Lemmas -/

/-- Rewrite the spatial precondition `P` of a `Reaches` goal along `heq : P = P'`. -/
theorem invFrame_reaches_eq_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (heq : P = P') (h : Reaches onExit pc P' post) :
    Reaches onExit pc P post :=
  heq ▸ h

/-- Rewrite the postcondition `post` of a `Reaches` goal along `heq : post = post'`. -/
theorem invFrame_reaches_eq_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post post' : BitVec 64 → SepProp}
    (heq : post = post') (h : Reaches onExit pc P post') :
    Reaches onExit pc P post :=
  heq ▸ h

/-- Simultaneously rewrite `P` and `post` of a `Reaches` goal along propositional equalities. -/
theorem invFrame_reaches_eq_pre_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hP : P = P') (hpost : post = post') (h : Reaches onExit pc P' post') :
    Reaches onExit pc P post :=
  hP ▸ hpost ▸ h

/-- Rewrite the LHS of an entailment `P ⊢ Q` along `heq : P = P'`. -/
theorem invFrame_entails_lhs_eq {P P' Q : SepProp}
    (heq : P = P') (h : P' ⊢ Q) :
    P ⊢ Q :=
  heq ▸ h

/-- Rewrite the RHS of an entailment `P ⊢ Q` along `heq : Q = Q'`. -/
theorem invFrame_entails_rhs_eq {P Q Q' : SepProp}
    (heq : Q = Q') (h : P ⊢ Q') :
    P ⊢ Q :=
  heq ▸ h

/-- Rewrite the inner RHS of a basic-update entailment `P ⊢ |==> Q` along `heq : Q = Q'`. -/
theorem invFrame_entails_bupd_rhs_eq {P Q Q' : SepProp}
    (heq : Q = Q') (h : P ⊢ |==> Q') :
    P ⊢ |==> Q :=
  heq ▸ h

/-- Instantiate a top-level existential `∃ₛ x, Φ x` under `|==>` on the RHS of an entailment. -/
theorem invFrame_entails_bupd_exists_intro.{u} {α : Sort u} {P : SepProp}
    (Φ : α → SepProp) (w : α) (h : P ⊢ |==> Φ w) :
    P ⊢ |==> (∃ₛ x, Φ x) :=
  Entails.trans h (bupd_mono (sepExists_intro Φ w))

/-- Instantiate a top-level existential `∃ₛ x, Φ x` on the RHS of a plain entailment. -/
theorem invFrame_entails_plain_exists_intro.{u} {α : Sort u} {P : SepProp}
    (Φ : α → SepProp) (w : α) (h : P ⊢ Φ w) :
    P ⊢ (∃ₛ x, Φ x) :=
  Entails.trans h (sepExists_intro Φ w)

/-- Close a single-PC exit `Reaches` goal `fun pc' => ⌜pc' = targetPc⌝ ∗ Q` at `pc = targetPc`
    by establishing `P ⊢ |==> Q`. -/
theorem invFrame_reaches_ret_at {onExit : ProcessOutcome → Prop} {pc targetPc : BitVec 64}
    {P Q : SepProp} (hpc : pc = targetPc) (h : P ⊢ |==> Q) :
    Reaches onExit pc P (fun pc' => ⌜pc' = targetPc⌝ ∗ Q) :=
  Reaches.bupd_post (Reaches.mono_pre
    (Entails.trans h (bupd_mono (pure_sepConj_intro_left hpc Entails.rfl)))
    (Reaches.refl_post onExit pc (fun pc' => |==> (⌜pc' = targetPc⌝ ∗ Q))))

/-- Close a `Reaches onExit pc P post` goal immediately at the current `pc` via `P ⊢ |==> post pc`. -/
theorem invFrame_reaches_post_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (h : P ⊢ |==> post pc) :
    Reaches onExit pc P post :=
  Reaches.bupd_post (Reaches.mono_pre h (Reaches.refl_post onExit pc (fun pc' => |==> post pc')))

/-- Eliminate a basic update modality `|==> P` on the left of a separating conjunction in a
    `LHS ⊢ |==> Q` entailment. -/
theorem invFrame_entails_bupd_elim_pre {P R Q : SepProp}
    (h : (P ∗ R) ⊢ |==> Q) :
    ((|==> P) ∗ R) ⊢ |==> Q :=
  Entails.trans (bupd_frame_r P R) (bupd_bind h)

/-- Apply a frame-preserving basic update `hupd : A ⊢ |==> B` to a left-pulled sub-assertion `A`
    (`hpull : P ⊢ A ∗ Pre`) in a `P ⊢ |==> Q` goal, continuing from `B ∗ Pre`. -/
theorem invFrame_entails_bupd_in_pre_left {P Pre A B Q : SepProp}
    (hpull : P ⊢ A ∗ Pre) (hupd : A ⊢ |==> B) (hcont : (B ∗ Pre) ⊢ |==> Q) :
    P ⊢ |==> Q :=
  Entails.trans hpull
    (Entails.trans (sepConj_mono_left Pre hupd)
      (Entails.trans (bupd_frame_r B Pre) (bupd_bind hcont)))

/-- Eliminate a nested `|==> A` inside the left payload `(A ∗ B)` while preserving the `(payload ∗ Frame)`
    boundary on a `Reaches` goal. -/
theorem invFrame_reaches_bupd_in_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Frame : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc ((A ∗ B) ∗ Frame) post) :
    Reaches onExit pc (((|==> A) ∗ B) ∗ Frame) post := by
  rw [sepConj_assoc]
  exact Reaches.bupd_elim_pre (by rwa [← sepConj_assoc])

/-- Eliminate a nested `|==> A` inside the left payload `(A ∗ B)` while preserving the `(payload ∗ Frame)`
    boundary on an `ExecAt` goal. -/
theorem invFrame_execAt_bupd_in_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Frame : SepProp}
    (h : ((A ∗ B) ∗ Frame) ⊢ ExecAt onExit pc) :
    (((|==> A) ∗ B) ∗ Frame) ⊢ ExecAt onExit pc := by
  rw [sepConj_assoc]
  exact ExecAt.bupd_elim_pre (by rwa [← sepConj_assoc])

/-- Eliminate a nested `|==> A` inside the left payload `(A ∗ B)` while preserving the `(payload ∗ Frame)`
    boundary on a `LHS ⊢ |==> Q` goal. -/
theorem invFrame_entails_bupd_in_left {A B Frame Q : SepProp}
    (h : ((A ∗ B) ∗ Frame) ⊢ |==> Q) :
    (((|==> A) ∗ B) ∗ Frame) ⊢ |==> Q := by
  rw [sepConj_assoc]
  exact invFrame_entails_bupd_elim_pre (by rwa [← sepConj_assoc])

end AtomSep

end

/-! ## 2. `MetaM` Engines & Interactive Tactic Elaborators -/

@[expose] public meta section

register_option atomsep.symexec.lintX30 : Bool := {
  defValue := true
  descr := "Warn in `sym_generalize_regs` / `sym_latch_regs` when `x30` is generalized away while still referenced in the `Reaches` postcondition and not spilled in `pre`."
}

namespace AtomSep

open Lean Meta Elab Tactic
open Arm64 Arm64.Obj Arm64.Process

/-- Canonical AArch64 `InvFrameOps` descriptor over `carbonSepOps` (`SepProp`, `Reaches`, `ExecAt`,
    and `regsOwn`). -/
def arm64InvFrameOps : InvFrameOps := {
  sepOps := carbonSepOps
  ipmInst? := none
  sepExists := ``AtomSep.sepExists
  sepExistsIsPoly := true
  sepExistsSepConjLeft := ``AtomSep.sepExists_sepConj_left
  sepExistsSepConjRight := ``AtomSep.sepExists_sepConj_right
  sepExistsElim := ``AtomSep.sepExists_elim
  sepConjAssoc := ``AtomSep.sepConj_assoc
  sepConjEmp := ``AtomSep.sepConj_emp
  pureSepConjElimLeft := ``AtomSep.pure_sepConj_elim_left
  bupdBind := ``AtomSep.bupd_bind
  entailsLhsEq := ``AtomSep.invFrame_entails_lhs_eq
  entailsRhsEq := ``AtomSep.invFrame_entails_rhs_eq
  entailsBupdRhsEq := ``AtomSep.invFrame_entails_bupd_rhs_eq
  entailsBupdExistsIntro := ``AtomSep.invFrame_entails_bupd_exists_intro
  entailsPlainExistsIntro := ``AtomSep.invFrame_entails_plain_exists_intro
  entailsBupdElimPre := ``AtomSep.invFrame_entails_bupd_elim_pre
  entailsBupdInPreLeft := ``AtomSep.invFrame_entails_bupd_in_pre_left
  entailsBupdInLeft := ``AtomSep.invFrame_entails_bupd_in_left
  reachesEqPre? := some ``AtomSep.invFrame_reaches_eq_pre
  reachesExistsLeft? := some ``AtomSep.Reaches.exists_left
  reachesPureLeft? := some ``AtomSep.Reaches.pure_left
  reachesBupdElim? := some ``AtomSep.Reaches.bupd_elim
  reachesBupdElimPre? := some ``AtomSep.Reaches.bupd_elim_pre
  reachesBupdInLeft? := some ``AtomSep.invFrame_reaches_bupd_in_left
  reachesBupdInPreLeft? := some ``AtomSep.Reaches.bupd_in_pre_left
  execAtBupdElim? := some ``AtomSep.ExecAt.bupd_elim
  execAtBupdElimPre? := some ``AtomSep.ExecAt.bupd_elim_pre
  execAtBupdInLeft? := some ``AtomSep.invFrame_execAt_bupd_in_left
  execAtBupdInPreLeft? := some ``AtomSep.ExecAt.bupd_in_pre_left
  regsOwn? := some ``AtomSep.regsOwn
  extraPureNames := #[``AtomSep.pure]
  skipAutoUnfoldHeads := #[
    ``AtomSep.emp, ``AtomSep.pure, ``AtomSep.sepConj, ``AtomSep.sepImp,
    ``AtomSep.sepForall, ``AtomSep.pers, ``AtomSep.bupd
  ]
}

run_meta registerInvFrameOps arm64InvFrameOps

namespace InvFrameImpl

/-! ### 2.1 Shared Expression Inspection, Existential Hoisting, & Selective Unfolding -/

abbrev expandSingleLetFVar := InvFrameCoreImpl.expandSingleLetFVar
abbrev resolveInvTargets := InvFrameCoreImpl.resolveInvTargets
abbrev cleanBinderBaseName := InvFrameCoreImpl.cleanBinderBaseName
abbrev freshUserName := InvFrameCoreImpl.freshUserName
abbrev withInvFrameRecDepth := @InvFrameCoreImpl.withInvFrameRecDepth

def unfoldSelectedInSep (sepExpr : Expr) (letTargets : Array (FVarId × Expr))
    (constTargets : Array Name) : MetaM (Expr × Option Expr) :=
  InvFrameCoreImpl.unfoldSelectedInSepOps arm64InvFrameOps sepExpr letTargets constTargets
    SymExecImpl.reduceCtorRegProjsWithProof

def rewriteGoalPreEq (mvarId : MVarId) (newP hEq : Expr) : MetaM MVarId :=
  InvFrameCoreImpl.rewriteGoalPreEqOps arm64InvFrameOps mvarId newP hEq

def rewriteEntailsRhsEq (mvarId : MVarId) (isBupd : Bool) (newRhs hEq : Expr) : MetaM MVarId :=
  InvFrameCoreImpl.rewriteEntailsRhsEqOps arm64InvFrameOps mvarId isBupd newRhs hEq

def hoistSepExistsInExpr? (e : Expr) : MetaM (Option (Expr × Expr)) :=
  InvFrameCoreImpl.hoistSepExistsInExprOps? arm64InvFrameOps e

/-! ### 2.2 `sym_open_inv` Core Engine -/

/-- Extend `sCtx` with `CallSpec`/`CallSig` reduction rules when `specExpr` uses
    `AtomSep.ABI.V2.CallSpec.toAbiSpec` so `sym_open_inv` unpacks `CallSpec.toAbiSpec` directly. -/
def extendCallSpecSimpCtx (specExpr : Expr) (sCtx : Simp.Context) : MetaM Simp.Context := do
  unless specExpr.getUsedConstants.contains `AtomSep.ABI.V2.CallSpec.toAbiSpec do return sCtx
  let env ← getEnv
  let mut thms : SimpTheorems := {}
  let mut frontier := (← instantiateMVars specExpr).getUsedConstants
  let mut visited : Array Name := #[]
  for _ in [0 : 4] do
    if frontier.isEmpty then break
    let mut next : Array Name := #[]
    for nm in frontier do
      if !visited.contains nm then
        visited := visited.push nm
        if let some (.defnInfo info) := env.find? nm then
          if ← forallTelescopeReducing info.type fun _ b =>
              return b.isAppOf `AtomSep.ABI.V2.CallSpec || b.isAppOf `AtomSep.ABI.V2.CallSig then
            thms := thms.addDeclToUnfoldCore nm
            for d in info.value.getUsedConstants do
              if !visited.contains d && !next.contains d then next := next.push d
    frontier := next
  for nm in #[`AtomSep.ABI.V2.CallSpec.toAbiSpec, `AtomSep.ABI.V2.CallSpec.sig, `AtomSep.ABI.V2.CallSpec.pre,
      `AtomSep.ABI.V2.CallSpec.post, `AtomSep.ABI.V2.CallSpec.frame, `AtomSep.ABI.V2.CallSpec.ofAbiSpec,
      `AtomSep.ABI.V2.CallSpec.listGetD, `AtomSep.ABI.V2.CallSpec.a64, `AtomSep.ABI.V2.CallSpec.a128,
      `AtomSep.ABI.V2.CallSig.argLocs, `AtomSep.ABI.V2.CallSig.retLocs, `AtomSep.ABI.V2.CallSig.stackNeed,
      `AtomSep.ABI.V2.CallSig.flavor, `AtomSep.ABI.V2.CallSig.readArgs, `AtomSep.ABI.V2.CallSig.readRets,
      `AtomSep.ABI.V2.CallSig.regsOfVals, `AtomSep.ABI.V2.RegLoc.gprs, `AtomSep.ABI.V2.RegLoc.simds,
      `AtomSep.ABI.V2.RegLoc.read, `AtomSep.ABI.V2.RegLoc.write, `AtomSep.ABI.V2.readGpr8,
      `AtomSep.ABI.V2.readSimd8, `AtomSep.ABI.V2.writeGpr8, `AtomSep.ABI.V2.writeSimd8,
      `AtomSep.ABI.V2.AbiVal.as64, `AtomSep.ABI.V2.AbiVal.as128] do
    if env.contains nm then thms := thms.addDeclToUnfoldCore nm
  for nm in #[``List.finRange_succ, ``List.finRange_zero, ``List.take_succ_cons, ``List.take_zero,
      ``List.map_cons, ``List.map_nil, ``List.nil_append, ``List.cons_append, ``List.append_nil] do
    for st in ← Meta.mkSimpTheoremFromConst nm (post := true) (inv := false) (prio := eval_prio default) do
      thms := thms.addSimpTheorem st
  return sCtx.setSimpTheorems (sCtx.simpTheorems.push thms)

/-- If `mvarId` is an `AbiCallOk onExit entry ctx spec` goal, apply `AbiCallOk.of_exact_stack`,
    introduce `rb0` and `hsp`, and simplify ONLY `AbiSpec` projections/combinators via
    `buildAbiSpecSimpCtx` (leaving user `SepProp` invariants folded in both `pre` and `post`). -/
def openAbiCallOkIfNeeded (mvarId : MVarId) : MetaM MVarId :=
  mvarId.withContext do
    let rawTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let goalTy ← if rawTy.isAppOfArity ``AbiCallOk 5 then
        Pure.pure rawTy
      else
        let w ← withReducible (whnf rawTy)
        Pure.pure (if w.cleanupAnnotations.isAppOfArity ``AbiCallOk 5 then w.cleanupAnnotations else rawTy)
    unless goalTy.isAppOfArity ``AbiCallOk 5 do
      return mvarId
    let onExit := goalTy.getArg! 0
    let entry := goalTy.getArg! 1
    let ctx := goalTy.getArg! 2
    let spec := goalTy.getArg! 3
    let flavor := goalTy.getArg! 4

    let info ← getConstInfo ``AbiCallOk.of_exact_stack
    let us ← mkFreshLevelMVarsFor info
    let c := mkConst ``AbiCallOk.of_exact_stack us
    let (xs, _, concl) ← forallMetaTelescope (info.instantiateTypeLevelParams us)
    xs[0]!.mvarId!.assign onExit
    xs[1]!.mvarId!.assign entry
    xs[2]!.mvarId!.assign ctx
    xs[3]!.mvarId!.assign spec
    xs[4]!.mvarId!.assign flavor
    unless (← isDefEq concl rawTy) do
      throwError "sym_open_inv: failed to apply `AbiCallOk.of_exact_stack` to `{rawTy}`"
    let exactGoal := xs[5]!.mvarId!
    exactGoal.setKind .syntheticOpaque
    mvarId.assign (← instantiateMVars (mkAppN c xs))

    let rbName ← exactGoal.withContext <| freshUserName `rb0
    let (_, g1) ← exactGoal.intro rbName
    let hspName ← g1.withContext <| freshUserName `hsp
    let (_, g2) ← g1.intro hspName

    g2.withContext do
      let g2Ty := (← instantiateMVars (← g2.getType)).cleanupAnnotations
      unless g2Ty.isAppOfArity ``Reaches 4 do
        return g2
      let P0 := g2Ty.getArg! 2
      let post0 := g2Ty.getArg! 3
      let (specForCtx, P0Let, post0Let) ← do
        if spec.isFVar then
          if let some letVal ← spec.fvarId!.getValue? then
            let (pL, _) := expandSingleLetFVar P0 spec.fvarId! letVal
            let (qL, _) := expandSingleLetFVar post0 spec.fvarId! letVal
            Pure.pure (letVal, pL, qL)
          else
            Pure.pure (spec, P0, post0)
        else
          Pure.pure (spec, P0, post0)
      let sCtx ← SymExecImpl.buildAbiSpecSimpCtx specForCtx
      let sCtx ← extendCallSpecSimpCtx specForCtx sCtx
      let (P1, hP1Raw) ← SymExecImpl.simpAbiSpecExpr P0Let sCtx
      let (post1, hPost1Raw) ← SymExecImpl.simpAbiSpecExpr post0Let sCtx
      if P1 == P0 && post1 == post0 then
        return g2
      let hP1 ← mkExpectedTypeHint hP1Raw (← mkEq P0 P1)
      let hPost1 ← mkExpectedTypeHint hPost1Raw (← mkEq post0 post1)
      let mClean ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit entry P1 post1)
      g2.assign (mkAppN (mkConst ``invFrame_reaches_eq_pre_post)
        #[onExit, entry, P0, P1, post0, post1, hP1, hPost1, mClean])
      return mClean.mvarId!

abbrev collectAndPropLeaves := InvFrameCoreImpl.collectAndPropLeaves
abbrev splitIntroducedPureHyp := InvFrameCoreImpl.splitIntroducedPureHyp

/-- Core implementation of `sym_open_inv`:
    1. Opens `AbiCallOk` via `AbiCallOk.of_exact_stack` if applicable.
    2. Delegates selective invariant unfolding, `∃ₛ` hoisting/elimination, `⌜φ⌝` extraction + `∧`
       splitting, and spatial right-association to `InvFrameCoreImpl.symOpenInvOnGoalOpsCore`. -/
def symOpenInvCore (mvarId0 : MVarId) (invIds : Array Ident) (binderIds : Array Ident) :
    MetaM MVarId :=
  SymExecImpl.withStepperRecDepth do
  let curGoal ← openAbiCallOkIfNeeded mvarId0
  InvFrameCoreImpl.symOpenInvOnGoalOpsCore arm64InvFrameOps curGoal invIds binderIds
    SymExecImpl.reduceCtorRegProjsWithProof

/-! ### 2.3 `sym_pack_post` Core Engine -/

/-- Step `RET` if `curGoal` is a `Reaches` goal currently positioned at an `Instr.ret` instruction
    inside `CodeAtomLoaded`. -/
def stepRetInstrIfAtRet (curGoal : MVarId) : MetaM MVarId :=
  curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``Reaches 4 then
      let pc0 := gTy.getArg! 1
      let P0 := gTy.getArg! 2
      if let some (plE, atomIdE, curOff, _) ← SymExecImpl.parseAtomPc? pc0 then
        let flat0 ← flattenSepConj P0
        let resolved? ← try
            some <$> SymExecImpl.resolveCodeAtomAndCtx flat0.atoms plE atomIdE none
          catch _ =>
            Pure.pure none
        if let some (atomE, _, _, _, _) := resolved? then
          let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
            (mkApp (mkConst ``ObjLink.CodeAtom.bytes) atomE) (mkNatLit curOff)
          let (wVal?, wDecode) ← match (← SymExecImpl.evalClosedBitVecNat? 32 w0) with
            | some wBv => Pure.pure (some wBv, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat))
            | none => Pure.pure (none, w0)
          if let some instE ← SymExecImpl.decodeWordFast? wVal? wDecode then
            if instE.cleanupAnnotations.isAppOfArity ``Arm64.Instr.ret 1 then
              return (← SymExecImpl.symStepCore curGoal)
    return curGoal

/-- Transition a `Reaches` goal at function/block exit into an `Entails P (|==> innerRhs)` goal:
    - `AbiCallOk` return shape (`CalleeSavedPreserved`): steps `RET` if needed, applies `Reaches.ret`,
      proves `CalleeSavedPreserved`, and simplifies `AbiSpec` projections via `simpAbiSpecExpr`.
    - Single-exit-PC shape (`fun pc' => ⌜pc' = targetPc⌝ ∗ Q`): steps `RET` if needed, proves
      `pc = targetPc`, and applies `invFrame_reaches_ret_at`.
    - General `post`: steps `RET` if needed and applies `invFrame_reaches_post_here`. -/
def transitionReachesToPostEntails (mvarId0 : MVarId) : MetaM MVarId := do
  let mut curGoal ← SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  curGoal ← stepRetInstrIfAtRet curGoal
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      return curGoal
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3

    -- Case 1: `AbiCallOk` return shape with `CalleeSavedPreserved[For ...]`
    if SymExecImpl.isAbiReturnPost post then
      let flat ← flattenSepConj P
      let (_, rbExpr) ← SymExecImpl.findRegsOwnInAtoms flat.atoms #[]
      let postLam ← withReducible (whnf post)
      let .lam _ _ postBody _ := postLam
        | throwError "sym_pack_post: expected postcondition lambda `fun pc' => ...`, got `{post}`"
      let some (flavorExpr, rb0Expr) := SymExecImpl.extractCalleeSavedTarget? postBody
        | throwError "sym_pack_post: expected `CalleeSavedPreserved[For ...]` in `{post}`"
      let retInfo ← getConstInfo ``Reaches.retFor
      let retUs ← mkFreshLevelMVarsFor retInfo
      let retConst := mkConst ``Reaches.retFor retUs
      let (rxs, _, rConcl) ← forallMetaTelescope (retInfo.instantiateTypeLevelParams retUs)
      rxs[0]!.mvarId!.assign onExit
      rxs[1]!.mvarId!.assign pc
      rxs[3]!.mvarId!.assign flavorExpr
      rxs[4]!.mvarId!.assign rb0Expr
      rxs[5]!.mvarId!.assign rbExpr
      rxs[6]!.mvarId!.assign P
      unless (← isDefEq rConcl goalTy) do
        throwError "sym_pack_post: goal does not match `Reaches.ret` shape:\n  {goalTy}"
      let hpcProp ← instantiateMVars (← rxs[8]!.mvarId!.getType)
      let hpcPrf ← SymExecImpl.closeStepSideProp `hpc hpcProp
      rxs[8]!.mvarId!.assign hpcPrf
      let hcsPrf ← SymExecImpl.proveCalleeSavedPreservedFor flavorExpr rb0Expr rbExpr
      rxs[9]!.mvarId!.assign hcsPrf
      let frameGoal := rxs[10]!.mvarId!
      frameGoal.setKind .syntheticOpaque
      curGoal.assign (← instantiateMVars (mkAppN retConst rxs))
      return (← frameGoal.withContext do
        let fgTy := (← instantiateMVars (← frameGoal.getType)).cleanupAnnotations
        let innerRhs := (fgTy.getArg! 1).cleanupAnnotations.getArg! 0
        let sCtx ← SymExecImpl.buildAbiSpecSimpCtx innerRhs
        let (rhsClean, hRhsEq) ← SymExecImpl.simpAbiSpecExpr innerRhs sCtx
        if rhsClean != innerRhs then
          rewriteEntailsRhsEq frameGoal true rhsClean hRhsEq
        else
          Pure.pure frameGoal)

    -- Case 2: Single-PC postcondition `fun pc' => ⌜pc' = targetPc⌝ ∗ Q` (where `Q` does not depend on `pc'`)
    let postLam ← withReducible (whnf post)
    if let .lam _ _ postBody _ := postLam then
      let pb := postBody.cleanupAnnotations
      if pb.isAppOfArity ``AtomSep.sepConj 2 then
        let headAtom := (pb.getArg! 0).cleanupAnnotations
        let restQ := pb.getArg! 1
        if (headAtom.isAppOfArity ``AtomSep.pure 1 || headAtom.isAppOfArity ``pure 1) &&
           !restQ.hasLooseBVars then
          let eqCand := (headAtom.getArg! 0).cleanupAnnotations
          if eqCand.isAppOfArity ``Eq 3 && eqCand.getArg! 1 == .bvar 0 &&
             !(eqCand.getArg! 2).hasLooseBVars then
            let targetPc := eqCand.getArg! 2
            let hpcProp ← mkEq pc targetPc
            let hpcPrf ← SymExecImpl.closeStepSideProp `hpc hpcProp
            let mEnt ← mkFreshExprSyntheticOpaqueMVar
              (mkApp2 (mkConst ``Entails) P (mkApp (mkConst ``bupd) restQ))
            curGoal.assign (mkAppN (mkConst ``invFrame_reaches_ret_at)
              #[onExit, pc, targetPc, P, restQ, hpcPrf, mEnt])
            return mEnt.mvarId!

    -- Case 3: General postcondition `post pc`
    let postAtPc := (mkApp post pc).headBeta
    let mEnt ← mkFreshExprSyntheticOpaqueMVar
      (mkApp2 (mkConst ``Entails) P (mkApp (mkConst ``bupd) postAtPc))
    curGoal.assign (mkApp5 (mkConst ``invFrame_reaches_post_here) onExit pc P post mEnt)
    return mEnt.mvarId!

def tryAutoUnfoldExistentialAtomOnRhs? (lhsAtoms : Array Expr) (rhs : Expr) :
    MetaM (Option (Expr × Expr)) :=
  InvFrameCoreImpl.tryAutoUnfoldExistentialAtomOnRhsOps? arm64InvFrameOps lhsAtoms rhs

def splitAndTryClosePureGoal (g : MVarId) : MetaM (List MVarId) :=
  InvFrameCoreImpl.splitAndTryClosePureGoalOps arm64InvFrameOps g SymExecImpl.proveNatSideProp?

/-- Core implementation of `sym_pack_post`:
    1. Transitions `Reaches` exit goals to `Entails P (|==> innerRhs)` (or accepts `Entails` directly).
    2. Delegates RHS invariant unfolding, `∃ₛ` witness instantiation, `sep_frame`, and pure-goal
       discharge to `InvFrameCoreImpl.symPackPostEntailsOpsCore`. -/
def symPackPostCore (mvarId0 : MVarId) (invIds : Array Ident) (witnessStxs : Array Term) :
    TacticM (List MVarId) :=
  withInvFrameRecDepth do
  let mut curGoal := mvarId0
  let initTy ← curGoal.withContext do
    Pure.pure (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
  if initTy.isAppOfArity ``Reaches 4 then
    curGoal ← transitionReachesToPostEntails curGoal
  InvFrameCoreImpl.symPackPostEntailsOpsCore arm64InvFrameOps curGoal invIds witnessStxs
    SymExecImpl.reduceCtorRegProjsWithProof SymExecImpl.proveNatSideProp?

/-! ### 2.4 `sym_frame_keep` Spatial Partitioning & Opaque `let`-Frame Binding -/

abbrev FrameKeepPattern := InvFrameCoreImpl.FrameKeepPattern
abbrev compileFrameKeepPatterns := InvFrameCoreImpl.compileFrameKeepPatterns
abbrev exprHasSubtermMatching := InvFrameCoreImpl.exprHasSubtermMatching
abbrev atomMatchesAnyKeepPattern := InvFrameCoreImpl.atomMatchesAnyKeepPattern

def symFrameKeepCore (mvarId : MVarId) (patStxs : Array Term) (frameId? : Option Ident) :
    TacticM MVarId :=
  InvFrameCoreImpl.symFrameKeepOpsCore arm64InvFrameOps mvarId patStxs frameId?

/-! ### 2.5 Loop-Latch Register Generalization (`sym_latch_regs` & `sym_generalize_regs`) -/

/-- Parsed architectural register slot inside `MachineRegs` (`isSimd = false` for `f34[0..33]`,
    `isSimd = true` for `sv32[0..31]`). -/
structure ArchRegSlot where
  isSimd : Bool
  idx : Nat
  canonName : Name
  slotType : Expr
  deriving Inhabited

/-- Parse an architectural register identifier (`x0..x30`, `fp`, `lr`, `sp`, `pstate`/`nzcv`,
    `fpsr`, `v0..v31`, `q0..q31`) into an `ArchRegSlot`. -/
def parseArchRegSlot (id : Ident) : MetaM ArchRegSlot := do
  let s := id.getId.toString
  if s == "sp" then
    return { isSimd := false, idx := 31, canonName := `sp, slotType := SymExecImpl.bv64Type }
  if s == "fp" then
    return { isSimd := false, idx := 29, canonName := `x29, slotType := SymExecImpl.bv64Type }
  if s == "lr" then
    return { isSimd := false, idx := 30, canonName := `x30, slotType := SymExecImpl.bv64Type }
  if s == "pstate" || s == "nzcv" then
    return { isSimd := false, idx := 32, canonName := `pstate, slotType := SymExecImpl.pstateType }
  if s == "fpsr" then
    return { isSimd := false, idx := 33, canonName := `fpsr, slotType := SymExecImpl.bv32Type }
  if s.startsWith "x" then
    if let some n := (s.drop 1).toNat? then
      if n ≤ 30 then
        return {
          isSimd := false
          idx := n
          canonName := Name.mkSimple s!"x{n}"
          slotType := SymExecImpl.bv64Type
        }
  if s.startsWith "v" || s.startsWith "q" then
    if let some n := (s.drop 1).toNat? then
      if n ≤ 31 then
        return {
          isSimd := true
          idx := n
          canonName := Name.mkSimple s!"v{n}"
          slotType := SymExecImpl.bv128Type
        }
  throwErrorAt id "unknown register `{s}`: expected `x0`..`x30`, `sp`, `pstate`, `fpsr`, `v0`..`v31`, or `q0`..`q31`"

/-- Replace the first `regsOwn oldRb` occurrence along the `sepConj` spine of `e` with `regsOwn newRb`,
    returning `some (eReplaced, oldRb)` without touching any expression outside `regsOwn`. -/
partial def replaceFirstRegsOwnInSep? (e newRb : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``regsOwn 1 then
    some (mkApp (mkConst ``regsOwn) newRb, c.getArg! 0)
  else if c.isAppOfArity ``AtomSep.sepConj 2 then
    let l := c.getArg! 0
    let r := c.getArg! 1
    match replaceFirstRegsOwnInSep? l newRb with
    | some (l', oldRb) => some (mkApp2 (mkConst ``sepConj) l' r, oldRb)
    | none =>
      match replaceFirstRegsOwnInSep? r newRb with
      | some (r', oldRb) => some (mkApp2 (mkConst ``sepConj) l r', oldRb)
      | none => none
  else
    none

/-- Congruence helper rewriting the first `regsOwn` along the `sepConj` spine using `hRegsEq`. -/
partial def mkRegsSpineEq (cur rbNorm hRegsEq : Expr) : MetaM Expr := do
  let cc := cur.cleanupAnnotations
  if cc.isAppOfArity ``regsOwn 1 then
    return hRegsEq
  if cc.isAppOfArity ``AtomSep.sepConj 2 then
    let l := cc.getArg! 0
    let r := cc.getArg! 1
    if (replaceFirstRegsOwnInSep? l rbNorm).isSome then
      let hL ← mkRegsSpineEq l rbNorm hRegsEq
      let fn := Expr.lam `_s (mkConst ``SepProp) (mkApp2 (mkConst ``sepConj) (.bvar 0) r) .default
      return (← mkCongrArg fn hL)
    else
      let hR ← mkRegsSpineEq r rbNorm hRegsEq
      let fn := Expr.lam `_s (mkConst ``SepProp) (mkApp2 (mkConst ``sepConj) l (.bvar 0)) .default
      return (← mkCongrArg fn hR)
  return mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``SepProp) cur

/-- Ensure `regsOwn rb` in the spatial precondition of a `Reaches` or `Entails` goal is normalized
    in-place to a flat `MachineRegs.mk f34 (SimdRegs.mk sv32)` constructor term. -/
def ensureFlatRegsOwnInGoal (mvarId0 : MVarId) : MetaM MVarId := do
  let g0 ← SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := true)
  g0.withContext do
    let gTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``Entails 2 then
      let P := gTy.getArg! 0
      if let some (_, oldRb) := replaceFirstRegsOwnInSep? P P then
        let oc := oldRb.cleanupAnnotations
        if !(oc.isAppOfArity ``MachineRegs.mk 35 &&
             (oc.getArg! 34).cleanupAnnotations.isAppOfArity ``SimdRegs.mk 32) then
          let (rbNorm, hRbEq) ← SymExecImpl.normMachineRegsCore oldRb
          let (newP, _) := (replaceFirstRegsOwnInSep? P rbNorm).getD (P, oldRb)
          let hRegsEq ← mkCongrArg (mkConst ``regsOwn) hRbEq
          let hPEq ← mkRegsSpineEq P rbNorm hRegsEq
          return (← rewriteGoalPreEq g0 newP hPEq)
    return g0

/-- If `e` is `MachineRegs.x30 rb` (or its kernel projection `.proj ``MachineRegs 30 rb`),
    return `some rb`. -/
def extractX30Root? (e : Expr) : Option Expr :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``MachineRegs.x30 1 then
    some (c.getArg! 0).cleanupAnnotations
  else match c with
    | .proj ``MachineRegs 30 base => some base.cleanupAnnotations
    | _ => none

/-- True when `e` is syntactically `oldX30` (accounting for both `MachineRegs.x30 rb` and
    kernel `.proj ``MachineRegs 30 rb` representations). -/
def isSameX30Expr (e oldX30 : Expr) (rbRoot? : Option Expr) : Bool :=
  let ec := e.cleanupAnnotations
  if ec == oldX30 then
    true
  else
    match rbRoot?, extractX30Root? ec with
    | some r1, some r2 => r1 == r2
    | _, _ => false

/-- True when `e` is a `MachineRegs` projection OTHER than `x30` applied directly to `rbRoot`
    (such as `rb0.sp`, `rb0.x0`, `rb0.simd`), which cannot carry `rb0.x30`. -/
def isNonX30MachineRegsProj (e rbRoot : Expr) : Bool :=
  let ec := e.cleanupAnnotations
  match ec with
  | .proj ``MachineRegs idx base =>
    idx != 30 && base.cleanupAnnotations == rbRoot
  | .app fn arg =>
    if arg.cleanupAnnotations == rbRoot then
      match fn.cleanupAnnotations with
      | .const nm _ =>
        nm != ``MachineRegs.x30 &&
          (nm == ``MachineRegs.simd || SymExecImpl.machineRegsProjNames.contains nm)
      | _ => false
    else
      false
  | _ => false

/-- Check whether `oldX30` appears anywhere inside `root` (following local `let`-bound `fvar`s). -/
def exprContainsX30 (root oldX30 : Expr) (rbRoot? : Option Expr) : MetaM Bool := do
  let visited ← IO.mkRef (#[] : Array FVarId)
  let rec go : Nat → Expr → MetaM Bool
    | 0, _ => return false
    | fuel + 1, e => do
      let ec := e.cleanupAnnotations
      if isSameX30Expr ec oldX30 rbRoot? then
        return true
      match ec with
      | .fvar fid =>
        let vis ← visited.get
        if vis.contains fid then return false
        if let some val ← fid.getValue? then
          visited.set (vis.push fid)
          go fuel val
        else
          return false
      | .app f a =>
        if ← go fuel f then return true
        go fuel a
      | .lam _ ty body _ | .forallE _ ty body _ =>
        if ← go fuel ty then return true
        go fuel body
      | .letE _ ty val body _ =>
        if ← go fuel ty then return true
        if ← go fuel val then return true
        go fuel body
      | .proj _ _ base => go fuel base
      | .mdata _ inner => go fuel inner
      | _ => return false
  go 256 root

/-- Check whether `root` mentions `oldX30` directly, or passes `rbRoot` / `oldRb` whole into a
    predicate (ignoring non-`x30` `MachineRegs` projections such as `rb0.sp` or `rb0.x0`, and
    following local `let` bindings such as framed `SepProp` definitions from `sym_frame_keep`). -/
def exprMentionsX30OrWholeRb (root oldX30 : Expr) (rbRoot? : Option Expr) (oldRb : Expr) :
    MetaM Bool := do
  let oldRbC := oldRb.cleanupAnnotations
  let visited ← IO.mkRef (#[] : Array FVarId)
  let rec go : Nat → Expr → MetaM Bool
    | 0, _ => return false
    | fuel + 1, e => do
      let ec := e.cleanupAnnotations
      if isSameX30Expr ec oldX30 rbRoot? then
        return true
      if let some rbRoot := rbRoot? then
        if isNonX30MachineRegsProj ec rbRoot then
          return false
        if ec == rbRoot then
          return true
      if ec == oldRbC then
        return true
      match ec with
      | .fvar fid =>
        let vis ← visited.get
        if vis.contains fid then return false
        if let some val ← fid.getValue? then
          visited.set (vis.push fid)
          go fuel val
        else
          return false
      | .app f a =>
        if ← go fuel f then return true
        go fuel a
      | .lam _ ty body _ | .forallE _ ty body _ =>
        if ← go fuel ty then return true
        go fuel body
      | .letE _ ty val body _ =>
        if ← go fuel ty then return true
        if ← go fuel val then return true
        go fuel body
      | .proj _ _ base => go fuel base
      | .mdata _ inner => go fuel inner
      | _ => return false
  go 256 root

/-- Helper walking a `sepConj` spine of `P`, skipping the first `regsOwn` atom. -/
partial def preOutsideRegsOwnMentionsX30Aux (e oldX30 : Expr) (rbRoot? : Option Expr)
    (oldRb : Expr) (skippedRegs : IO.Ref Bool) : MetaM Bool := do
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``AtomSep.sepConj 2 then
    if ← preOutsideRegsOwnMentionsX30Aux (c.getArg! 0) oldX30 rbRoot? oldRb skippedRegs then
      return true
    preOutsideRegsOwnMentionsX30Aux (c.getArg! 1) oldX30 rbRoot? oldRb skippedRegs
  else if c.isAppOfArity ``regsOwn 1 && !(← skippedRegs.get) then
    skippedRegs.set true
    return false
  else
    exprMentionsX30OrWholeRb e oldX30 rbRoot? oldRb

/-- Check whether any spatial atom of `P` outside the first `regsOwn` atom mentions `oldX30`
    (e.g., spilled to stack or inside a framed `let`) or passes `rbRoot`/`oldRb` whole. -/
def preOutsideRegsOwnMentionsX30 (P oldX30 : Expr) (rbRoot? : Option Expr) (oldRb : Expr) :
    MetaM Bool := do
  let skippedRegs ← IO.mkRef false
  preOutsideRegsOwnMentionsX30Aux P oldX30 rbRoot? oldRb skippedRegs

/-- Determine whether dropping/generalizing `x30` (`oldX30`) warrants a lint warning:
    enabled via `atomsep.symexec.lintX30`, `oldX30` is referenced in `post`, and `oldX30` (nor whole
    `rb0`/`oldRb`) does not appear anywhere in `P` outside the `regsOwn` atom. -/
def shouldWarnDroppedX30 (P post oldRb oldX30 : Expr) : MetaM Bool := do
  let opts ← getOptions
  unless opts.getBool `atomsep.symexec.lintX30 true do
    return false
  let oldX30C := oldX30.cleanupAnnotations
  let rbRoot? := extractX30Root? oldX30C
  let postRef ← exprContainsX30 post oldX30C rbRoot?
  if !postRef then
    return false
  let spilled ← preOutsideRegsOwnMentionsX30 P oldX30C rbRoot? oldRb
  return !spilled

/-- Core implementation of `sym_latch_regs [r1, r2, ...] (as [v1, v2, ...])?`:
    Replaces ONLY the specified register fields inside `regsOwn (MachineRegs.mk ...)` with fresh
    universally quantified variables `v_1, ..., v_k` (leaving identical values in other registers
    and in spatial heap assertions untouched). -/
def symLatchRegsCore (mvarId0 : MVarId) (regIds : Array Ident) (varIds? : Option (Array Ident)) :
    MetaM MVarId :=
  SymExecImpl.withStepperRecDepth do
  if regIds.isEmpty then
    throwError "sym_latch_regs: expected at least one register in `[...]`"
  if let some vids := varIds? then
    if vids.size != regIds.size then
      throwError "sym_latch_regs: expected {regIds.size} binder names in `as [...]`, got {vids.size}"

  let g ← ensureFlatRegsOwnInGoal mvarId0
  g.withContext do
    let slots ← regIds.mapM parseArchRegSlot
    -- Reject duplicate slots
    for i in [0 : slots.size] do
      for j in [i + 1 : slots.size] do
        if slots[i]!.isSimd == slots[j]!.isSimd && slots[i]!.idx == slots[j]!.idx then
          throwErrorAt regIds[j]! "sym_latch_regs: duplicate register `{regIds[j]!.getId}`"

    let goalTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let isReaches := goalTy.isAppOfArity ``Reaches 4
    let isEntails := goalTy.isAppOfArity ``Entails 2
    unless isReaches || isEntails do
      throwError "sym_latch_regs: expected `Reaches` or `Entails` goal, got:\n  {goalTy}"
    let P := if isReaches then goalTy.getArg! 2 else goalTy.getArg! 0
    let some (_, oldRb) := replaceFirstRegsOwnInSep? P P
      | throwError "sym_latch_regs: no `regsOwn <rb>` found in spatial precondition"
    let (f34, sv32) := SymExecImpl.extractMachineRegsFields oldRb

    if isReaches then
      for k in [0 : slots.size] do
        let sl := slots[k]!
        if !sl.isSimd && sl.idx == 30 then
          let oldX30 := f34[30]!
          if ← shouldWarnDroppedX30 P (goalTy.getArg! 3) oldRb oldX30 then
            Lean.logWarningAt regIds[k]!
              m!"sym_latch_regs: generalizing `x30` ({oldX30}) which is referenced in the `Reaches` postcondition and not spilled in `pre`; omit `x30` from `[...]` or spill it first (silence with `set_option atomsep.symexec.lintX30 false`)."

    let mut origVals : Array Expr := Array.mkEmpty slots.size
    let mut introNames : Array Name := Array.mkEmpty slots.size
    let mut declSpecs : Array (Name × (Array Expr → MetaM Expr)) := Array.mkEmpty slots.size
    for k in [0 : slots.size] do
      let sl := slots[k]!
      let origVal := if sl.isSimd then sv32[sl.idx]! else f34[sl.idx]!
      origVals := origVals.push origVal
      let nm ← match varIds? with
        | some vids =>
          let raw := vids[k]!.getId
          if raw.isAnonymous || raw == `_ then
            freshUserName (Name.mkSimple s!"_v_{sl.canonName}")
          else
            Pure.pure raw
        | none => freshUserName (Name.mkSimple s!"v_{sl.canonName}")
      introNames := introNames.push nm
      let ty := sl.slotType
      declSpecs := declSpecs.push (nm, fun _ => Pure.pure ty)

    let genGoalTy ← withLocalDeclsD declSpecs fun xs => do
      let mut f34Pat := f34
      let mut sv32Pat := sv32
      for k in [0 : slots.size] do
        let sl := slots[k]!
        if sl.isSimd then
          sv32Pat := sv32Pat.set! sl.idx xs[k]!
        else
          f34Pat := f34Pat.set! sl.idx xs[k]!
      let rbPat := SymExecImpl.mkMachineRegsMk f34Pat (SymExecImpl.mkSimdRegsMk sv32Pat)
      let (PPat, _) := (replaceFirstRegsOwnInSep? P rbPat).getD (P, oldRb)
      let bodyTy := if isReaches then
        mkApp4 (mkConst ``Reaches) (goalTy.getArg! 0) (goalTy.getArg! 1) PPat (goalTy.getArg! 3)
      else
        mkApp2 (mkConst ``Entails) PPat (goalTy.getArg! 1)
      mkForallFVars xs bodyTy

    let mGen ← mkFreshExprSyntheticOpaqueMVar genGoalTy
    g.assign (mkAppN mGen origVals)
    let mut cur := mGen.mvarId!
    for nm in introNames do
      let (_, next) ← cur.intro nm
      cur := next
    return cur

/-- Core implementation of `sym_generalize_regs rbName keeping [r1, ...] (as [h1, ...])?`:
    Generalizes `regsOwn (MachineRegs.mk ...)` to a fresh `(rbName : MachineRegs)` together with
    equality hypotheses `rbName.ri = <val_i>` for each kept register in `[r1, ...]`. -/
def symGeneralizeRegsCore (mvarId0 : MVarId) (rbIdent : Ident) (keepIds : Array Ident)
    (hypIds? : Option (Array Ident)) : MetaM MVarId :=
  SymExecImpl.withStepperRecDepth do
  if let some hids := hypIds? then
    if hids.size != keepIds.size then
      throwError "sym_generalize_regs: expected {keepIds.size} hypothesis names in `as [...]`, got {hids.size}"

  let g ← ensureFlatRegsOwnInGoal mvarId0
  g.withContext do
    let slots ← keepIds.mapM parseArchRegSlot
    for i in [0 : slots.size] do
      for j in [i + 1 : slots.size] do
        if slots[i]!.isSimd == slots[j]!.isSimd && slots[i]!.idx == slots[j]!.idx then
          throwErrorAt keepIds[j]! "sym_generalize_regs: duplicate register `{keepIds[j]!.getId}`"

    let goalTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let isReaches := goalTy.isAppOfArity ``Reaches 4
    let isEntails := goalTy.isAppOfArity ``Entails 2
    unless isReaches || isEntails do
      throwError "sym_generalize_regs: expected `Reaches` or `Entails` goal, got:\n  {goalTy}"
    let P := if isReaches then goalTy.getArg! 2 else goalTy.getArg! 0
    let some (_, oldRb) := replaceFirstRegsOwnInSep? P P
      | throwError "sym_generalize_regs: no `regsOwn <rb>` found in spatial precondition"
    let (f34, sv32) := SymExecImpl.extractMachineRegsFields oldRb
    let canonOldRb := SymExecImpl.mkMachineRegsMk f34 (SymExecImpl.mkSimdRegsMk sv32)

    if isReaches && !(slots.any fun sl => !sl.isSimd && sl.idx == 30) then
      let oldX30 := f34[30]!
      if ← shouldWarnDroppedX30 P (goalTy.getArg! 3) oldRb oldX30 then
        Lean.logWarningAt rbIdent
          m!"sym_generalize_regs: dropping `x30` ({oldX30}) which is referenced in the `Reaches` postcondition and not spilled in `pre`; include `x30` in `keeping [...]` or carry `AbiLoopPreserved` (silence with `set_option atomsep.symexec.lintX30 false`)."

    let mut keptVals : Array Expr := Array.mkEmpty slots.size
    let mut reflPrfs : Array Expr := Array.mkEmpty slots.size
    let mut hypNames : Array Name := Array.mkEmpty slots.size
    for k in [0 : slots.size] do
      let sl := slots[k]!
      let val := if sl.isSimd then sv32[sl.idx]! else f34[sl.idx]!
      keptVals := keptVals.push val
      reflPrfs := reflPrfs.push (mkApp2 (mkConst ``Eq.refl [Level.one]) sl.slotType val)
      let hNm ← match hypIds? with
        | some hids =>
          let raw := hids[k]!.getId
          if raw.isAnonymous || raw == `_ then
            freshUserName (Name.mkSimple s!"_h{sl.canonName}")
          else
            Pure.pure raw
        | none => freshUserName (Name.mkSimple s!"h{sl.canonName}")
      hypNames := hypNames.push hNm

    let mkProjOn (sl : ArchRegSlot) (rbExpr : Expr) : Expr :=
      if sl.isSimd then
        mkApp (mkConst SymExecImpl.simdRegsProjNames[sl.idx]!)
          (mkApp (mkConst ``MachineRegs.simd) rbExpr)
      else
        mkApp (mkConst SymExecImpl.machineRegsProjNames[sl.idx]!) rbExpr

    let genGoalTy ← withLocalDeclD rbIdent.getId (mkConst ``MachineRegs) fun rbVar => do
      let (PRb, _) := (replaceFirstRegsOwnInSep? P rbVar).getD (P, oldRb)
      let mut accTy := if isReaches then
        mkApp4 (mkConst ``Reaches) (goalTy.getArg! 0) (goalTy.getArg! 1) PRb (goalTy.getArg! 3)
      else
        mkApp2 (mkConst ``Entails) PRb (goalTy.getArg! 1)
      let mut k := slots.size
      while k > 0 do
        k := k - 1
        let sl := slots[k]!
        let eqProp := mkApp3 (mkConst ``Eq [Level.one]) sl.slotType (mkProjOn sl rbVar) keptVals[k]!
        accTy := Expr.forallE hypNames[k]! eqProp accTy .default
      mkForallFVars #[rbVar] accTy

    let mGen ← mkFreshExprSyntheticOpaqueMVar genGoalTy
    g.assign (mkAppN mGen (#[canonOldRb] ++ reflPrfs))
    let (_, gAfterRb) ← mGen.mvarId!.intro rbIdent.getId
    let mut cur := gAfterRb
    for hNm in hypNames do
      let (_, next) ← cur.intro hNm
      cur := next
    return cur

/-- Core implementation of `sym_bind_regs (rbIdent)?`:
    Normalizes `regsOwn rbExpr` in-place to a flat `MachineRegs.mk` term `canonRb`, introduces a
    local `let rbName : MachineRegs := canonRb` binding, and replaces `regsOwn canonRb` with
    `regsOwn rbName` in `O(1)` via `replaceTargetDefEq` so `sep_frame` / `sep_perm` / `sep_cancel`
    see a 2-node atom while subsequent `sym_step` / `sym_block` unfold `rbName` transparently. -/
def symBindRegsCore (mvarId0 : MVarId) (rbIdent? : Option Ident) : MetaM MVarId :=
  SymExecImpl.withStepperRecDepth do
  let g ← ensureFlatRegsOwnInGoal mvarId0
  g.withContext do
    let goalTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let isReaches := goalTy.isAppOfArity ``Reaches 4
    let isEntails := goalTy.isAppOfArity ``Entails 2
    unless isReaches || isEntails do
      throwError "sym_bind_regs: expected `Reaches` or `Entails` goal, got:\n  {goalTy}"
    let P := if isReaches then goalTy.getArg! 2 else goalTy.getArg! 0
    let some (_, oldRb) := replaceFirstRegsOwnInSep? P P
      | throwError "sym_bind_regs: no `regsOwn <rb>` found in spatial precondition"
    let rbName ← match rbIdent? with
      | some id => Pure.pure id.getId
      | none => freshUserName `rb
    let gDef ← g.define rbName (mkConst ``MachineRegs) oldRb
    let (rbFVarId, gIntro) ← gDef.intro1P
    gIntro.withContext do
      let giTy := (← instantiateMVars (← gIntro.getType)).cleanupAnnotations
      let Pcur := if isReaches then giTy.getArg! 2 else giTy.getArg! 0
      let (Pnew, _) := (replaceFirstRegsOwnInSep? Pcur (mkFVar rbFVarId)).getD (Pcur, oldRb)
      let newGoalTy := if isReaches then
        mkApp4 (mkConst ``Reaches) (giTy.getArg! 0) (giTy.getArg! 1) Pnew (giTy.getArg! 3)
      else
        mkApp2 (mkConst ``Entails) Pnew (giTy.getArg! 1)
      gIntro.replaceTargetDefEq newGoalTy

/-! ### 2.5b Basic Update Elimination & Framing (`sym_bupd`) -/

abbrev BupdGoalKind := InvFrameCoreImpl.BupdGoalKind
abbrev UnpackedBupdItem := InvFrameCoreImpl.UnpackedBupdItem
abbrev SimpleBupdPat := InvFrameCoreImpl.SimpleBupdPat
abbrev classifyBupdRcasesPat := InvFrameCoreImpl.classifyBupdRcasesPat
abbrev expandPureAndBupdItems := InvFrameCoreImpl.expandPureAndBupdItems
abbrev countExpandedPureAndItems := InvFrameCoreImpl.countExpandedPureAndItems
abbrev applySymBupdBinders := InvFrameCoreImpl.applySymBupdBinders

def classifyBupdGoal? (goalTy : Expr) : MetaM (Option BupdGoalKind) :=
  InvFrameCoreImpl.classifyBupdGoalOps? arm64InvFrameOps goalTy

def applyBupdElimOnGoal (curGoal : MVarId) (kind : BupdGoalKind) (innerX : Expr)
    (restExpr? : Option Expr) : MetaM MVarId :=
  InvFrameCoreImpl.applyBupdElimOnGoalOps arm64InvFrameOps curGoal kind innerX restExpr?

def applyBupdInLeftOnGoal (curGoal : MVarId) (kind : BupdGoalKind)
    (innerA remB frame : Expr) : MetaM MVarId :=
  InvFrameCoreImpl.applyBupdInLeftOnGoalOps arm64InvFrameOps curGoal kind innerA remB frame

def applyBupdInPreLeftOnGoal (curGoal : MVarId) (kind : BupdGoalKind)
    (preI preFrame aInst bInst hpull hupd : Expr) : MetaM MVarId :=
  InvFrameCoreImpl.applyBupdInPreLeftOnGoalOps arm64InvFrameOps curGoal kind
    preI preFrame aInst bInst hpull hupd

def unpackBupdPayload (mvarId0 : MVarId) (hasFrame0 : Bool) (useTempNames : Bool) :
    MetaM (MVarId × Array UnpackedBupdItem) :=
  InvFrameCoreImpl.unpackBupdPayloadOps arm64InvFrameOps mvarId0 hasFrame0 useTempNames

def symBupdBareCore (mvarId0 : MVarId) (useTempNames : Bool) :
    MetaM (MVarId × Array UnpackedBupdItem) :=
  InvFrameCoreImpl.symBupdBareOpsCore arm64InvFrameOps mvarId0 useTempNames

def symBupdLemmaCore (mvarId0 : MVarId) (prf : Expr) (useTempNames : Bool) :
    MetaM (MVarId × List MVarId × Array UnpackedBupdItem) :=
  InvFrameCoreImpl.symBupdLemmaOpsCore arm64InvFrameOps mvarId0 prf useTempNames

end InvFrameImpl

/-! ### 2.6 Interactive Tactic Syntax & Elaborators -/

/-- Invariant name(s) for `sym_open_inv` / `sym_pack_post`: a single `InvName` or `[Inv1, Inv2, ...]`. -/
declare_syntax_cat invOpenTarget
syntax ident : invOpenTarget
syntax "[" ident,* "]" : invOpenTarget

/-- Binder item (`ident` or `_` wildcard) for `sym_open_inv`, `sym_latch_regs`, and `sym_generalize_regs`. -/
declare_syntax_cat invBinderItem
syntax ident : invBinderItem
syntax "_" : invBinderItem

/-- Explicit binder-name list `as ⟨x1, x2, ...⟩` or `as [x1, x2, ...]` for `sym_open_inv`
    (supporting `_` wildcards via `invBinderItem`). -/
declare_syntax_cat invOpenBinders
syntax " as " "⟨" invBinderItem,* "⟩" : invOpenBinders
syntax " as " "[" invBinderItem,* "]" : invOpenBinders

/-- Witness term list `[w1, w2, ...]` for `sym_pack_post`. -/
syntax symPackWitnesses := "[" term,* "]"

/-- Convert an `invBinderItem` (`ident` or `_`) into an `Ident` (`_` becomes `` `_ ``). -/
def invBinderItemToIdent (b : TSyntax `invBinderItem) : Ident :=
  match b with
  | `(invBinderItem| $id:ident) => id
  | _ => mkIdentFrom b `_

/-- Extract `Array Ident` from an optional `invOpenTarget` syntax node. -/
def parseInvOpenTargetIds (stx? : Option (TSyntax `invOpenTarget)) : Elab.Tactic.TacticM (Array Ident) := do
  match stx? with
  | none => return #[]
  | some tgt =>
    match tgt with
    | `(invOpenTarget| $id:ident) => return #[id]
    | `(invOpenTarget| [ $[$ids:ident],* ]) => return ids
    | _ => throwUnsupportedSyntax

/-- Extract `Array Ident` from an optional `invOpenBinders` syntax node. -/
def parseInvOpenBinderIds (stx? : Option (TSyntax `invOpenBinders)) : Elab.Tactic.TacticM (Array Ident) := do
  match stx? with
  | none => return #[]
  | some b =>
    match b with
    | `(invOpenBinders| as ⟨ $[$bs:invBinderItem],* ⟩) => return bs.map invBinderItemToIdent
    | `(invOpenBinders| as [ $[$bs:invBinderItem],* ]) => return bs.map invBinderItemToIdent
    | _ => throwUnsupportedSyntax

/-- Extract `Array Term` from an optional `symPackWitnesses` syntax node. -/
def parseSymPackWitnessTerms (stx? : Option (TSyntax ``symPackWitnesses)) : Elab.Tactic.TacticM (Array Term) := do
  match stx? with
  | none => return #[]
  | some w =>
    match w with
    | `(symPackWitnesses| [ $[$ts:term],* ]) => return ts
    | _ => throwUnsupportedSyntax

/-- Open separation-logic invariants in the precondition (leaving the postcondition folded!):
    - On `AbiCallOk`: first reduces via `AbiCallOk.of_exact_stack` and simplifies `AbiSpec` projections.
    - Selectively unfolds `InvName` or `[Inv1, Inv2]` ONLY in the precondition `P`.
    - Hoists and introduces all `∃ₛ` binders (using `as ⟨...⟩` or binder names from the invariant).
    - Extracts all `⌜φ⌝` pure atoms and splits `∧` into clean atomic hypotheses. -/
syntax (name := symOpenInvTac)
  "sym_open_inv" (ppSpace colGt invOpenTarget)? (invOpenBinders)? : tactic

@[tactic symOpenInvTac]
def evalSymOpenInv : Tactic := fun stx => withRef stx <| withMainContext do
  let (tgt?, bind?) ← match stx with
    | `(tactic| sym_open_inv $[$tgt:invOpenTarget]? $[$b:invOpenBinders]?) => Pure.pure (tgt, b)
    | _ => throwUnsupportedSyntax
  let invIds ← parseInvOpenTargetIds tgt?
  let binderIds ← parseInvOpenBinderIds bind?
  let g ← getMainGoal
  let g' ← InvFrameImpl.symOpenInvCore g invIds binderIds
  replaceMainGoal [g']

/-- `sym_pack_post` steps `RET` (if at `RET`), transitions `Reaches` to spatial postcondition
    entailment, instantiates `∃ₛ` binders, cancels spatial atoms via `sep_frame`, and splits pure
    `⌜ψ⌝` obligations:
    - `sym_pack_post`
    - `sym_pack_post [w1, w2, ...]`
    - `sym_pack_post InvName [w1, w2, ...]`
    - `sym_pack_post unfold [Inv1, Inv2] [w1, w2, ...]`

    **Pitfall (`post` transparency):** `sym_pack_post` inspects the outer `post` lambda via
    `withReducible whnf`. If `post` or an invariant predicate is a `semireducible` `def` (or an
    unexposed cross-module `AbiSpec`), mark `AbiSpec` `def`s `@[expose]` / helper `post` `def`s
    `@[reducible]`, or pass `sym_pack_post unfold [myPost, InvName] [w1, ...]`. -/
syntax (name := symPackPostTac) "sym_pack_post" : tactic

/-- `sym_pack_post [w1, ...]` packs the postcondition at exit and supplies existential witnesses
    `[w1, ...]` (mark custom `post` `def`s `@[expose]` / `@[reducible]` or use `unfold [...]`). -/
syntax (name := symPackPostWitTac)
  "sym_pack_post" ppSpace colGt symPackWitnesses : tactic

/-- `sym_pack_post <Inv> [[w1, ...]]` unfolds `<Inv>` in the RHS postcondition, instantiates `∃ₛ`
    witnesses `[w1, ...]`, and frames spatial resources via `sep_frame`. -/
syntax (name := symPackPostInvTac)
  "sym_pack_post" ppSpace colGt ident (ppSpace colGt symPackWitnesses)? : tactic

/-- `sym_pack_post unfold [<Inv1>, ...] [[w1, ...]]` unfolds multiple definitions `<Inv1>, ...` in
    the RHS postcondition (including `semireducible` `post` or invariant defs), instantiates `∃ₛ`
    witnesses `[w1, ...]`, and frames spatial resources via `sep_frame`. -/
syntax (name := symPackPostUnfoldTac)
  "sym_pack_post" " unfold " invOpenTarget (ppSpace colGt symPackWitnesses)? : tactic

@[tactic symPackPostTac]
def evalSymPackPost : Tactic := fun stx => withRef stx <| withMainContext do
  let g ← getMainGoal
  let gs ← InvFrameImpl.symPackPostCore g #[] #[]
  replaceMainGoal gs

@[tactic symPackPostWitTac]
def evalSymPackPostWit : Tactic := fun stx => withRef stx <| withMainContext do
  let ws ← match stx with
    | `(tactic| sym_pack_post $w:symPackWitnesses) => parseSymPackWitnessTerms (some w)
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let gs ← InvFrameImpl.symPackPostCore g #[] ws
  replaceMainGoal gs

@[tactic symPackPostInvTac]
def evalSymPackPostInv : Tactic := fun stx => withRef stx <| withMainContext do
  let (id, ws) ← match stx with
    | `(tactic| sym_pack_post $id:ident $[$w:symPackWitnesses]?) =>
      Pure.pure (id, ← parseSymPackWitnessTerms w)
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let gs ← InvFrameImpl.symPackPostCore g #[id] ws
  replaceMainGoal gs

@[tactic symPackPostUnfoldTac]
def evalSymPackPostUnfold : Tactic := fun stx => withRef stx <| withMainContext do
  let (invIds, ws) ← match stx with
    | `(tactic| sym_pack_post unfold $tgt:invOpenTarget $[$w:symPackWitnesses]?) =>
      Pure.pure (← parseInvOpenTargetIds (some tgt), ← parseSymPackWitnessTerms w)
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let gs ← InvFrameImpl.symPackPostCore g invIds ws
  replaceMainGoal gs

/-- Partition spatial precondition conjuncts into `ctx ∗ regsOwn rb ∗ active_1 ∗ ... ∗ active_k ∗ FrameRest`
    (matching `[pat1, ...]` in `O(n log n)` via `SepTacImpl.proveSepPermEntails`), optionally binding
    `let frameName : SepProp := FrameRest` via `as frameName`. -/
syntax (name := symFrameKeepTac)
  "sym_frame_keep" (ppSpace colGt "[" term,* "]")? (" as " ident)? : tactic

@[tactic symFrameKeepTac]
def evalSymFrameKeep : Tactic := fun stx => withRef stx <| withMainContext do
  let (pats, frameId?) ← match stx with
    | `(tactic| sym_frame_keep [ $[$ts:term],* ] as $fid:ident) => Pure.pure (ts, some fid)
    | `(tactic| sym_frame_keep [ $[$ts:term],* ]) => Pure.pure (ts, none)
    | `(tactic| sym_frame_keep as $fid:ident) => Pure.pure (#[], some fid)
    | `(tactic| sym_frame_keep) => Pure.pure (#[], none)
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let g' ← InvFrameImpl.symFrameKeepCore g pats frameId?
  replaceMainGoal [g']

/-- Generalize ONLY the listed mutating loop-carried register slots `[x8, x9, ...]` inside
    `regsOwn (MachineRegs.mk ...)` to fresh variables (with optional names `as [v8, _, ...]`). -/
syntax (name := symLatchRegsTac)
  "sym_latch_regs" ppSpace colGt "[" ident,* "]"
    (" as " "[" invBinderItem,* "]")? : tactic

@[tactic symLatchRegsTac]
def evalSymLatchRegs : Tactic := fun stx => withRef stx <| withMainContext do
  let (regs, vars?) ← match stx with
    | `(tactic| sym_latch_regs [ $[$rs:ident],* ] as [ $[$vs:invBinderItem],* ]) =>
      Pure.pure (rs, some (vs.map invBinderItemToIdent))
    | `(tactic| sym_latch_regs [ $[$rs:ident],* ]) =>
      Pure.pure (rs, none)
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let g' ← InvFrameImpl.symLatchRegsCore g regs vars?
  replaceMainGoal [g']

/-- Generalize `regsOwn (MachineRegs.mk ...)` at a loop header to a fresh `(rbName : MachineRegs)`
    while introducing equality hypotheses (`hsp`, `hx19`, ...) ONLY for `keeping [sp, x19, ...]`. -/
syntax (name := symGeneralizeRegsTac)
  "sym_generalize_regs" ppSpace colGt ident " keeping " "[" ident,* "]"
    (" as " "[" invBinderItem,* "]")? : tactic

@[tactic symGeneralizeRegsTac]
def evalSymGeneralizeRegs : Tactic := fun stx => withRef stx <| withMainContext do
  let (rbId, keepIds, hypIds?) ← match stx with
    | `(tactic| sym_generalize_regs $rb:ident keeping [ $[$ks:ident],* ] as [ $[$hs:invBinderItem],* ]) =>
      Pure.pure (rb, ks, some (hs.map invBinderItemToIdent))
    | `(tactic| sym_generalize_regs $rb:ident keeping [ $[$ks:ident],* ]) =>
      Pure.pure (rb, ks, none)
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let g' ← InvFrameImpl.symGeneralizeRegsCore g rbId keepIds hypIds?
  replaceMainGoal [g']

/-- Normalize `regsOwn rbExpr` into a flat `MachineRegs.mk` term, bind it as a local
    `let rbName : MachineRegs := ...` declaration (defaulting to a fresh `rb`), and replace
    `regsOwn` in the precondition with `regsOwn rbName` in `O(1)`. -/
syntax (name := symBindRegsTac)
  "sym_bind_regs" (ppSpace colGt ident)? : tactic

@[tactic symBindRegsTac]
def evalSymBindRegs : Tactic := fun stx => withRef stx <| withMainContext do
  let rbId? ← match stx with
    | `(tactic| sym_bind_regs $rb:ident) => Pure.pure (some rb)
    | `(tactic| sym_bind_regs) => Pure.pure none
    | _ => throwUnsupportedSyntax
  let g ← getMainGoal
  let g' ← InvFrameImpl.symBindRegsCore g rbId?
  replaceMainGoal [g']

/-- Binder pattern `as <rcasesPat>` or `as [x1, x2, ...]` for `sym_bupd`. -/
declare_syntax_cat symBupdBinders
syntax " as " "[" invBinderItem,* "]" : symBupdBinders
syntax " as " Lean.Parser.Tactic.rcasesPatLo : symBupdBinders

/-- Extract either a bracket binder list (`as [x, ...]`) or an `rcasesPatLo` (`as ⟨x, rfl, ...⟩`)
    from an optional `symBupdBinders` syntax node. -/
def parseSymBupdBinders (stx? : Option (TSyntax `symBupdBinders)) :
    Elab.Tactic.TacticM (Option (Array Ident) × Option (TSyntax ``Lean.Parser.Tactic.rcasesPatLo)) := do
  match stx? with
  | none => return (none, none)
  | some b =>
    match b with
    | `(symBupdBinders| as [ $[$bs:invBinderItem],* ]) =>
      return (some (bs.map invBinderItemToIdent), none)
    | `(symBupdBinders| as $pat:rcasesPatLo) =>
      return (none, some pat)
    | _ => throwUnsupportedSyntax

/-- Eliminate all top-level `|==> X` basic-update atoms in the spatial precondition of a `Reaches`,
    `P ⊢ ExecAt`, or `P ⊢ |==> Q` goal, unpacking any exposed `∃ₛ` / `⌜φ⌝` atoms (with optional
    `as <rcasesPat>` or `as [...]` binder naming). -/
syntax (name := symBupdBareTac)
  "sym_bupd" (symBupdBinders)? : tactic

/-- Apply a frame-preserving basic update lemma `h : ∀ ..., A ⊢ |==> B` (or a sequential list
    `[h1, h2, ...]`) against the spatial precondition of a `Reaches`, `P ⊢ ExecAt`, or
    `P ⊢ |==> Q` goal, unpacking exposed `∃ₛ` / `⌜φ⌝` atoms (with optional `as <rcasesPat>` or
    `as [...]` binder naming) and leaving unresolved pure side obligations as subgoals. -/
syntax (name := symBupdTermTac)
  "sym_bupd" ppSpace colGt term (symBupdBinders)? : tactic

@[tactic symBupdBareTac]
def evalSymBupdBare : Tactic := fun stx => withRef stx <| withMainContext do
  let bind? ← match stx with
    | `(tactic| sym_bupd $[$b:symBupdBinders]?) => Pure.pure b
    | _ => throwUnsupportedSyntax
  let (bracketIds?, rcasesPat?) ← parseSymBupdBinders bind?
  let useTemp := bracketIds?.isSome || rcasesPat?.isSome
  let g ← getMainGoal
  let (gNext, items) ← InvFrameImpl.symBupdBareCore g useTemp
  let finalGoals ← InvFrameImpl.applySymBupdBinders gNext items bracketIds? rcasesPat?
  replaceMainGoal finalGoals

@[tactic symBupdTermTac]
def evalSymBupdTerm : Tactic := fun stx => withRef stx <| withMainContext do
  let (termStx, bind?) ← match stx with
    | `(tactic| sym_bupd $t:term $[$b:symBupdBinders]?) => Pure.pure (t, b)
    | _ => throwUnsupportedSyntax
  let (bracketIds?, rcasesPat?) ← parseSymBupdBinders bind?
  let useTemp := bracketIds?.isSome || rcasesPat?.isSome
  let runOne (curGoal : MVarId) (tStx : Term) :
      TacticM (MVarId × Array MVarId × Array InvFrameImpl.UnpackedBupdItem) := do
    setGoals [curGoal]
    let (prf, holes) ← withMainContext do
      elabTermWithHoles tStx none `sym_bupd (allowNaturalHoles := true)
    -- Allow `_` holes in `tStx` to unify against the spatial precondition during matching.
    for h in holes do
      if !(← h.isAssigned) then
        h.setKind .natural
    let (gNext, sideNext, items) ← InvFrameImpl.symBupdLemmaCore curGoal prf useTemp
    let mut allSides : Array MVarId := sideNext.toArray
    for h in holes do
      if !(← h.isAssigned) then
        let hTy ← h.withContext do instantiateMVars (← h.getType)
        if ← h.withContext do isProp hTy then
          h.setKind .syntheticOpaque
          if let some sg ← SepTacImpl.tryCloseSideObligation h then
            allSides := allSides.push sg
        else
          throwErrorAt tStx "sym_bupd: could not infer hole of type:\n  {hTy}"
    return (gNext, allSides, items)

  let origGoals ← getGoals
  let tailGoals := origGoals.tailD []
  let mut curGoal ← getMainGoal
  let mut allSides : Array MVarId := #[]
  let mut allItems : Array InvFrameImpl.UnpackedBupdItem := #[]

  match termStx with
  | `([ $[$ts:term],* ]) =>
    if ts.isEmpty then
      throwErrorAt termStx "sym_bupd: expected at least one update lemma in `[...]`"
    for t in ts do
      let (gNext, sides, items) ← runOne curGoal t
      curGoal := gNext
      allSides := allSides ++ sides
      allItems := allItems ++ items
  | _ =>
    let (gNext, sides, items) ← runOne curGoal termStx
    curGoal := gNext
    allSides := allSides ++ sides
    allItems := allItems ++ items

  setGoals (curGoal :: tailGoals)
  let mainGoals ← InvFrameImpl.applySymBupdBinders curGoal allItems bracketIds? rcasesPat?
  setGoals (mainGoals ++ allSides.toList ++ tailGoals)

end AtomSep

end

/-! ## 3. Self-Contained End-to-End Smoke Tests (`private section`) -/

section InvFrameSmokeTests

namespace AtomSep.InvFrameSmoke

open Arm64 Arm64.Obj Arm64.Process ObjLink

private def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-- Opaque (non-`@[expose]`) multi-binder existential + pure-fact invariant for testing selective
    precondition opening (`sym_open_inv`) and postcondition packing (`sym_pack_post`). -/
private def WidgetTableInv (hdrPtr : BitVec 64) (logicalLen : Nat) : SepProp :=
  ∃ₛ (ctrlPtr : BitVec 64) (cap : Nat) (elemWord : BitVec 64),
    ⌜0 < cap ∧ logicalLen ≤ cap ∧ cap ≤ 1024⌝ ∗
    ptsToU64 hdrPtr .full ctrlPtr ∗
    ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 ctrlPtr .full elemWord

/-- Second opaque invariant to verify `sym_pack_post` leaves framed invariants untouched. -/
private def AuxSlotInv (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ (tag : BitVec 64), ⌜tag ≠ 0#64⌝ ∗ ptsToU64 slotPtr .full tag

/-! ### Smoke Test 1: `sym_open_inv` Leaves Postcondition Folded + `sym_pack_post` Leaves Only Non-Trivial Pure Subgoal -/

private theorem test_open_and_pack_entails_residual_prop
    (hdrPtr auxPtr : BitVec 64) (n : Nat)
    (h_custom : ∀ cap : Nat, n ≤ cap → cap ≤ 1024 → n * 2 ≤ 2048) :
    (AuxSlotInv auxPtr ∗ WidgetTableInv hdrPtr n) ⊢
      |==> (WidgetTableInv hdrPtr n ∗ AuxSlotInv auxPtr ∗ ⌜n * 2 ≤ 2048⌝) := by
  sym_open_inv WidgetTableInv as ⟨ctrlPtr, cap, elemWord, hpos, hle, hmax⟩
  -- Confirm `WidgetTableInv` and `AuxSlotInv` on RHS remained folded and `AuxSlotInv` on LHS stayed intact!
  -- Now pack `WidgetTableInv` with `[ctrlPtr, cap, elemWord]`; `AuxSlotInv` cancels verbatim!
  -- Wait: `omega` closes `n * 2 ≤ 2048` automatically from `hle` and `hmax`; let's also test a custom
  -- uninterpreted predicate `P_extra : Nat → Prop` below to verify residual `Prop` goal output!
  let _ := h_custom cap hle hmax
  sym_pack_post WidgetTableInv [ctrlPtr, cap, elemWord]

private theorem test_open_auto_names_and_residual_opaque_prop
    (P_extra : Nat → Prop) (hdrPtr : BitVec 64) (n : Nat)
    (hextra : ∀ cap : Nat, 0 < cap → n ≤ cap → P_extra n) :
    WidgetTableInv hdrPtr n ⊢ (WidgetTableInv hdrPtr n ∗ ⌜P_extra n⌝) := by
  -- Automatic binder names `ctrlPtr`, `cap`, `elemWord` derived directly from `WidgetTableInv`!
  sym_open_inv WidgetTableInv
  -- Also test witness-only `sym_pack_post [...]` auto-unfolding `WidgetTableInv` on RHS!
  sym_pack_post [ctrlPtr, cap, elemWord]
  -- Exactly ONE clean `Prop` goal `P_extra n` remains!
  exact hextra cap hinv hinv_1

private theorem test_open_multi_and_pack_unfold_multi
    (hdrPtr auxPtr : BitVec 64) (n : Nat) :
    (WidgetTableInv hdrPtr n ∗ AuxSlotInv auxPtr) ⊢
      |==> (AuxSlotInv auxPtr ∗ WidgetTableInv hdrPtr n) := by
  sym_open_inv [WidgetTableInv, AuxSlotInv]
  sym_pack_post unfold [AuxSlotInv, WidgetTableInv] [tag, ctrlPtr, cap, elemWord]

/-! ### Smoke Test 2: End-to-End `AbiCallOk` with `sym_open_inv` + `sym_steps` + `sym_pack_post` -/

private def widgetPeekAtomId : AtomId := { unit := "inv_frame_smoke.o", idx := 1 }

private def widgetPeekAtom : CodeAtom :=
  { id := widgetPeekAtomId
    align := 4
    bytes := wordsToBytes [
      0xf9400008#32, -- 0x00: ldr x8, [x0]
      0xf9400100#32, -- 0x04: ldr x0, [x8]
      0xd65f03c0#32  -- 0x08: ret
    ] }

private def widgetPeekSpec (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb => WidgetTableInv rb.x0 n
  post := fun rb _ => WidgetTableInv rb.x0 n ∗ ⌜n ≤ 1024⌝

private theorem test_abi_call_ok_open_steps_pack
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr widgetPeekAtom.id)
      (CodeAtomLoaded widgetPeekAtom pl)
      (widgetPeekSpec n) := by
  sym_open_inv WidgetTableInv as ⟨ctrlPtr, cap, elemWord, hpos, hle, hmax⟩
  sym_steps
  sym_pack_post WidgetTableInv [ctrlPtr, cap, elemWord]

/-! ### Smoke Test 3: `sym_frame_keep [...] as savedFrame` Spatial Partitioning & Opaque `let` Frame -/

private theorem test_sym_frame_keep_as
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (slotA slotB slotC : BitVec 64) (vA vB vC : BitVec 64) :
    Reaches onExit (pl.atomAddr widgetPeekAtom.id)
      (ptsToU64 slotB .full vB ∗
        regsOwn rb0 ∗
        ptsToU64 slotA .full vA ∗
        CodeAtomLoaded widgetPeekAtom pl ∗
        ptsToU64 slotC .full vC)
      (fun pc' => ⌜pc' = pl.atomAddr widgetPeekAtom.id⌝ ∗
        ptsToU64 slotA .full vA ∗ ptsToU64 slotB .full vB ∗ ptsToU64 slotC .full vC) := by
  sym_frame_keep [slotA] as savedFrame
  -- Verify `savedFrame` is a local `let` binding in context and `sym_pack_post` closes at `pc`!
  dsimp only [savedFrame]
  sym_pack_post

/-! ### Smoke Test 4: `sym_latch_regs` Surgical Loop-Carried Register Generalization -/

private theorem test_sym_latch_regs_surgical
    (onExit : ProcessOutcome → Prop) (pc slot : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ (idx acc : BitVec 64),
      Reaches onExit pc
        (regsOwn { rb0 with x8 := idx, x9 := acc } ∗ ptsToU64 slot .full rb0.x8)
        (fun _ => emp)) :
    Reaches onExit pc
      (regsOwn rb0 ∗ ptsToU64 slot .full rb0.x8)
      (fun _ => emp) := by
  -- Generalize `x8` and `x9` inside `regsOwn` WITHOUT clobbering `ptsToU64 slot .full rb0.x8`!
  sym_latch_regs [x8, x9] as [idx, acc]
  exact hloop idx acc

/-! ### Smoke Test 5: `sym_generalize_regs rbLoop keeping [...]` Bank Generalization -/

private theorem test_sym_generalize_regs_keeping
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs,
      rbLoop.sp = rb0.sp - 16#64 →
      rbLoop.x19 = rb0.x19 →
      Reaches onExit pc (regsOwn rbLoop ∗ StackBelow rbLoop.sp 16) (fun _ => emp)) :
    Reaches onExit pc
      (regsOwn { rb0 with sp := rb0.sp - 16#64, x8 := 99#64 } ∗
        StackBelow (rb0.sp - 16#64) 16)
      (fun _ => emp) := by
  sym_generalize_regs rbLoop keeping [sp, x19] as [hsp, hx19]
  rw [← hsp]
  exact hloop rbLoop hsp hx19

/-! ### Smoke Test 6: `sym_bupd` (Bare Elimination, Single/List Lemma Application, `rcasesPat`, & Carving) -/

private theorem test_sym_bupd_bare_reaches_multi_and_unpack
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A R : SepProp) (oldP : Prop)
    (B : BitVec 64 → SepProp)
    (hcont : ∀ x : BitVec 64, x ≠ 0#64 → x < 10#64 →
      Reaches onExit pc (B x ∗ A ∗ R ∗ ⌜oldP⌝) (fun _ => emp)) :
    Reaches onExit pc
      ((|==> A) ∗ R ∗ ⌜oldP⌝ ∗
        (|==> (∃ₛ x : BitVec 64, ⌜x ≠ 0#64 ∧ x < 10#64⌝ ∗ B x)))
      (fun _ => emp) := by
  sym_bupd as ⟨x, hne, hlt⟩
  exact Reaches.mono_pre (by sep_perm) (hcont x hne hlt)

private theorem test_sym_bupd_bare_execAt_and_entails
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (A R : SepProp)
    (hexec : (A ∗ R) ⊢ ExecAt onExit pc) :
    ((|==> A) ∗ R) ⊢ ExecAt onExit pc := by
  sym_bupd
  exact hexec

private theorem test_sym_bupd_bare_entails_bupd
    (A B R : SepProp) :
    ((|==> A) ∗ R ∗ (|==> (|==> B))) ⊢ |==> (B ∗ A ∗ R) := by
  sym_bupd
  sep_frame

/-- error: sym_bupd: no `|==> _` atom found in precondition; pass an update lemma via `sym_bupd h` -/
#guard_msgs (substring := true) in
private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (A : SepProp) :
    Reaches onExit pc A (fun _ => emp) := by
  sym_bupd

private theorem test_sym_bupd_lemma_reaches_persist_uninit_and_list
    (onExit : ProcessOutcome → Prop) (pc a b : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) (R : SepProp)
    (hcont : Reaches onExit pc
      (ptsTo a .discarded bs1 ∗ ptsToUninit b bs2.length ∗ R) (fun _ => emp)) :
    Reaches onExit pc
      (ptsTo a .full bs1 ∗ R ∗ ptsTo b .full bs2) (fun _ => emp) := by
  sym_bupd [ptsTo_persist a .full bs1, ptsTo_uninit_of_full b bs2]
  exact Reaches.mono_pre (by sep_perm) hcont

private theorem test_sym_bupd_lemma_inferred_args_execAt
    (onExit : ProcessOutcome → Prop) (pc a : BitVec 64) (bs : List (BitVec 8)) (R : SepProp)
    (hcont : (ptsToUninit a bs.length ∗ R) ⊢ ExecAt onExit pc) :
    (R ∗ ptsTo a .full bs) ⊢ ExecAt onExit pc := by
  sym_bupd ptsTo_uninit_of_full
  exact hcont

private theorem test_sym_bupd_ghost_alloc_and_rcases_rfl
    (onExit : ProcessOutcome → Prop) (pc a : BitVec 64) (R : SepProp)
    (P_side : BitVec 64 → Prop)
    (hupd : ∀ p : BitVec 64, p ≠ 0#64 → P_side p →
      ptsToU64 p .full 0#64 ⊢ |==> (∃ₛ y : BitVec 64, ⌜y = p ∧ y ≠ 0#64⌝ ∗ ptsToU64 y .full 1#64))
    (ha : a ≠ 0#64) (hside : ∀ x, x ≠ 0#64 → P_side x)
    (hcont : ∀ (γ1 γ2 : GName),
      Reaches onExit pc
        (ghostExclNat γ1 10 ∗ ghostExclNat γ2 2 ∗ ptsToU64 a .full 1#64 ∗ R)
        (fun _ => emp)) :
    Reaches onExit pc (ptsToU64 a .full 0#64 ∗ R) (fun _ => emp) := by
  sym_bupd [ghostExclNat_alloc 1, ghostExclNat_alloc 2] as ⟨γ1, γ2⟩
  sym_bupd (ghostExclNat_update γ1 _ 10)
  sym_bupd hupd as ⟨y, rfl, _hy⟩
  · exact Reaches.mono_pre (by sep_perm) (hcont γ1 γ2)
  · exact hside a ha

/-- error: sym_bupd: could not match update precondition -/
#guard_msgs (substring := true) in
private example (onExit : ProcessOutcome → Prop) (pc a : BitVec 64) (R : SepProp)
    (hupd : ptsToU64 a .full 0#64 ⊢ |==> ptsToU64 a .full 1#64) :
    Reaches onExit pc R (fun _ => emp) := by
  sym_bupd hupd

/-- error: sym_bupd: expected `Reaches`, `P ⊢ ExecAt ...`, or `P ⊢ |==> Q` goal -/
#guard_msgs (substring := true) in
private example (A B : SepProp) : (|==> A) ⊢ B := by
  sym_bupd

private theorem test_sym_bupd_carving_fallback
    (base : BitVec 64) (bs : List (BitVec 8)) (R : SepProp) (hlen : 16 ≤ bs.length) :
    (ptsTo base .full bs ∗ R) ⊢
      |==> (ptsToUninit (base + 8#64) (bs.drop 8).length ∗ ptsTo base .full (bs.take 8) ∗ R) := by
  sym_bupd (ptsTo_uninit_of_full (base + 8#64) (bs.drop 8))
  sep_frame

private theorem test_sym_bupd_bracket_binders
    (a : BitVec 64) (R : SepProp)
    (hupd : ptsToU64 a .full 0#64 ⊢ |==>
      (∃ₛ v : BitVec 64, ⌜v ≠ 0#64 ∧ v < 8#64⌝ ∗ ptsToU64 a .full v)) :
    (ptsToU64 a .full 0#64 ∗ R) ⊢ |==> (∃ₛ v : BitVec 64, ⌜v < 8#64⌝ ∗ ptsToU64 a .full v ∗ R) := by
  sym_bupd hupd as [v, _hne, hlt]
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ v))
  sep_frame

/-! ### Smoke Test 7: `atomsep.symexec.lintX30` Warning & Zero False-Positive Checks -/

private def OpaqueSavedRb (_rb : MachineRegs) : SepProp := emp

set_option warningAsError false in
/--
warning: sym_generalize_regs: dropping `x30` (rb0.x30) which is referenced in the `Reaches` postcondition and not spilled in `pre`; include `x30` in `keeping [...]` or carry `AbiLoopPreserved` (silence with `set_option atomsep.symexec.lintX30 false`).
-/
#guard_msgs in
private theorem test_lint_x30_generalize_warns
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop rbLoop hsp

set_option warningAsError false in
/--
warning: sym_latch_regs: generalizing `x30` (rb0.x30) which is referenced in the `Reaches` postcondition and not spilled in `pre`; omit `x30` from `[...]` or spill it first (silence with `set_option atomsep.symexec.lintX30 false`).
-/
#guard_msgs in
private theorem test_lint_x30_latch_warns
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ (v8 v30 : BitVec 64),
      Reaches onExit pc (regsOwn { rb0 with x8 := v8, x30 := v30 } ∗ StackBelow rb0.sp 16)
        (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_latch_regs [x8, x30] as [v8, v30]
  exact hloop v8 v30

-- False-positive check 1: `x30` kept in `keeping [...]` -> zero warning
private theorem test_lint_x30_no_warn_when_kept
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp → rbLoop.x30 = rb0.x30 →
      Reaches onExit pc (regsOwn rbLoop) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp, x30] as [hsp, hx30]
  exact hloop rbLoop hsp hx30

-- False-positive check 2: `rb0.x30` spilled to stack -> zero warning
private theorem test_lint_x30_no_warn_when_spilled
    (onExit : ProcessOutcome → Prop) (pc slot : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ ptsToU64 slot .full rb0.x30) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ ptsToU64 slot .full rb0.x30) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop rbLoop hsp

-- False-positive check 3: `rb0.x30` hidden inside an opaque `let` frame (`sym_frame_keep ... as`) -> zero warning
private theorem test_lint_x30_no_warn_when_spilled_in_let_frame
    (onExit : ProcessOutcome → Prop) (pc slotA slotB : BitVec 64) (vA : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ (saved : SepProp) (rbLoop : MachineRegs), rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ ptsToU64 slotA .full vA ∗ saved) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc
      (regsOwn rb0 ∗ ptsToU64 slotA .full vA ∗ ptsToU64 slotB .full rb0.x30)
      (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_frame_keep [slotA] as saved
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop saved rbLoop hsp

-- False-positive check 4: `post` mentions unrelated `rbOther.x30` -> zero warning
private theorem test_lint_x30_no_warn_unrelated_rb_in_post
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 rbOther : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop) (fun pc' => ⌜pc' = rbOther.x30⌝)) :
    Reaches onExit pc (regsOwn rb0) (fun pc' => ⌜pc' = rbOther.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop rbLoop hsp

-- False-positive check 5: `rb0` passed whole into opaque user predicate in `pre` -> zero warning
private theorem test_lint_x30_no_warn_whole_rb_in_pre_pred
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ OpaqueSavedRb rb0) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ OpaqueSavedRb rb0) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop rbLoop hsp

end AtomSep.InvFrameSmoke

end InvFrameSmokeTests
