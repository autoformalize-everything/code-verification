/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Core.V4.L1.Sim

import Arm64.Trusted.ISA.Eval
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Effects.Theory
import ProofLib.Logic.World

/-!
# AArch64 V4 L0 → L1 Control-Flow, Syscall, & Inter-Procedural Call Rules

Decidable checkers and zero-`sorry` soundness proofs lifting AArch64 control-flow
terminators, whitelisted Linux `SVC #0` syscalls, and inter-procedural direct/indirect
calls and tail calls into ProofLib V4 `L1`:

- **Terminators & fallthrough (`Arm64TermSimOk`, `Arm64FallthroughSimOk`, `checkArm64Term`,
  `checkArm64Fallthrough`)**: `B`, 0-insn fallthrough, `B.cond` (reusing `arm64CondOps`),
  `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `RET X30`, exiting `SVC #0`, and `BRK`/`UDF`/any instruction
  with `Term.unreachable`.
- **Linux `SVC #0` syscalls (`checkArm64SvcExitingTerm`, `checkArm64SvcExitingInsn`,
  `checkArm64SvcNoExitInsn`)**: exiting syscalls (`exit`, `exit_group`) and non-exiting
  whitelisted syscalls unconditionally over all `onExit`, with variable-length argument prefixes
  (`0 ≤ sysArgs.length ≤ 6`).
- **Calls & tail calls (`checkArm64CallInsn`, `checkArm64TailCallTerm`)**:
  `BL` (`Op.call`), `BLR` (`Op.callInd`), tail-call `B` (`Term.tailCall`), and
  tail-call `BR` (`Term.tailCallInd`), parameterized by `Arm64EnvCtxSound`.
- **Jump-table switches (`checkArm64SwitchTerm`)**:
  indirect branch `BR rn` lifted to `Term.switch scrut arms defTgt` via either O(1)-op
  uniform-stride assertions (`rn == anchor + (scrut <<< shift)`) or explicit `select`-chain
  target tables (supporting both absolute `.const` and relocatable `.symAddr` addresses).
-/

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep

public section

/-! ## 1. Kernel-Reducible Structural Helpers & State-Projection Lemmas -/

@[expose] def arm64LocEq (a b : Arm64Loc) : Bool :=
  arm64LocIdx a == arm64LocIdx b

@[expose] def arm64Lookup (m : LocMap Arm64Loc) (l : Arm64Loc) : Option VarId :=
  @LocMap.lookup Arm64Loc arm64LocDecEq m l

@[expose] def arm64VarListEq : List VarId → List VarId → Bool
  | [], [] => true
  | a :: xs, b :: ys => (a == b) && arm64VarListEq xs ys
  | _, _ => false

@[expose] def arm64LocListEq : List Arm64Loc → List Arm64Loc → Bool
  | [], [] => true
  | a :: xs, b :: ys => arm64LocEq a b && arm64LocListEq xs ys
  | _, _ => false

@[expose] def arm64LocMapEq : LocMap Arm64Loc → LocMap Arm64Loc → Bool
  | [], [] => true
  | (l1, v1) :: xs, (l2, v2) :: ys =>
      arm64LocEq l1 l2 && (v1 == v2) && arm64LocMapEq xs ys
  | _, _ => false

@[expose] def arm64SavedMapEq : PreservedMap Arm64Loc → PreservedMap Arm64Loc → Bool
  | [], [] => true
  | (l1, s1) :: xs, (l2, s2) :: ys =>
      arm64LocEq l1 l2 && SavedLocState.beq s1 s2 && arm64SavedMapEq xs ys
  | _, _ => false

@[expose] def arm64CtrlPureOpEq (p1 p2 : CorePureOp) : Bool :=
  decide (p1 = p2)

@[expose] def arm64CtrlOpsEq : List Op → List Op → Bool
  | [], [] => true
  | .pure p1 a1 :: xs, .pure p2 a2 :: ys =>
      arm64CtrlPureOpEq p1 p2 && arm64VarListEq a1 a2 && arm64CtrlOpsEq xs ys
  | _, _ => false

/-- Check that `vars` matches `locs` element-for-element via `arm64Lookup locMap`. -/
@[expose] def checkLocsVars (locMap : LocMap Arm64Loc) :
    List Arm64Loc → List VarId → Bool
  | [], [] => true
  | l :: ls, v :: vs => (arm64Lookup locMap l == some v) && checkLocsVars locMap ls vs
  | _, _ => false

/-- Check that `vars` matches a prefix of `locs` element-for-element via `arm64Lookup locMap`
    (`vars.length ≤ locs.length`). -/
@[expose] def checkLocsPrefixVars (locMap : LocMap Arm64Loc) :
    List Arm64Loc → List VarId → Bool
  | _, [] => true
  | l :: ls, v :: vs => (arm64Lookup locMap l == some v) && checkLocsPrefixVars locMap ls vs
  | [], _ :: _ => false

/-- Check that every `(loc, paramIdx)` binding in `tgtLocs` resolves to `argVars.reverse[paramIdx]?`
    and agrees with `locMap`. -/
@[expose] def checkTargetArgs (locMap tgtLocs : LocMap Arm64Loc) (argVars : List VarId) : Bool :=
  let revArgs := argVars.reverse
  tgtLocs.all fun (loc, paramIdx) =>
    match revArgs[paramIdx]? with
    | some v => arm64Lookup locMap loc == some v
    | none => false

/-- Check a branch target block `tgt` at `expectedPc` against `locMap` and `st`. -/
@[expose] def checkBranchTarget (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState)
    (expectedPc : BitVec 64) (tgt : BlockId) (argVars : List VarId) : Bool :=
  match mcfg.blocks[tgt]? with
  | none => false
  | some tgtMb =>
      (tgtMb.addr == expectedPc) &&
      decide (st.spOffset = blkSpOff tgt) &&
      arm64SavedMapEq st.savedMap (blkSaved tgt) &&
      SavedLocState.beq st.retState (blkRetState tgt) &&
      checkTargetArgs locMap (entryLocs tgt) argVars

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl
private theorem v4_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = (∃ₛ x, Φ x) := rfl
private theorem v4_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = (∀ₛ x, Φ x) := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_sepOr (P Q : SepProp) : arm64V4Arch.logic.sepOr P Q = (P ∨ₛ Q) := rfl
private theorem l0_readLoc {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).readLoc = Arm64Loc.readLoc := rfl
private theorem l0_readSp {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).readSp = fun s => s.sp := rfl
private theorem l0_readTls {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).readTls = fun s => s.tpidrEl0 := rfl
private theorem l0_stateOwn {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).stateOwn = arm64StateOwnOpt useTpidr := rfl
private theorem l0_lrLoc {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).lrLoc? = some Arm64Loc.x30 := rfl
private theorem l0_spLoc {useTpidr : Bool} : (arm64L0MachineOpt useTpidr).spLoc = Arm64Loc.sp := rfl
private theorem l0_readLoc_t : arm64L0Machine.readLoc = Arm64Loc.readLoc := rfl
private theorem l0_readSp_t : arm64L0Machine.readSp = fun s => s.sp := rfl
private theorem l0_readTls_t : arm64L0Machine.readTls = fun s => s.tpidrEl0 := rfl
private theorem l0_stateOwn_t : arm64L0Machine.stateOwn = arm64StateOwn := rfl
private theorem l0_lrLoc_t : arm64L0Machine.lrLoc? = some Arm64Loc.x30 := rfl
private theorem l0_spLoc_t : arm64L0Machine.spLoc = Arm64Loc.sp := rfl
private theorem v4_tlsBase (cfg : Arm64CallCfg) : arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl
private theorem v4_hasCall (envCtx : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCall envCtx sym cc spec = envCtx.calls sym cc spec := rfl
private theorem v4_hasCallInd (envCtx : Arm64EnvCtx) (addr : BitVec 64) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCallInd envCtx addr cc spec = envCtx.callsInd addr cc spec := rfl

private theorem exists_intro' {α : Sort _} {P : SepProp} {Φ : α → SepProp}
    (x : α) (h : P ⊢ Φ x) : P ⊢ ∃ₛ y, Φ y :=
  Entails.trans h (sepExists_intro Φ x)

private theorem arm64LocEq_sound {a b : Arm64Loc} (h : arm64LocEq a b = true) : a = b := by
  simp only [arm64LocEq, beq_iff_eq] at h
  exact arm64LocIdx_inj h

private theorem savedLocState_beq_sound {a b : SavedLocState}
    (h : SavedLocState.beq a b = true) : a = b := by
  cases a <;> cases b <;>
    simp only [SavedLocState.beq, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    try exact False.elim (Bool.false_ne_true h)
  · rfl
  · rename_i o1 w1 o2 w2
    rcases h with ⟨ho, hw⟩; subst ho
    cases w1 <;> cases w2 <;> simp only [memWEq] at hw <;>
      try exact False.elim (Bool.false_ne_true hw)
    all_goals rfl

private theorem arm64VarListEq_sound : ∀ {xs ys : List VarId},
    arm64VarListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [arm64VarListEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, arm64VarListEq_sound h.2]

private theorem arm64LocListEq_sound : ∀ {xs ys : List Arm64Loc},
    arm64LocListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [arm64LocListEq, Bool.and_eq_true] at h
    rw [arm64LocEq_sound h.1, arm64LocListEq_sound h.2]

private theorem arm64LocMapEq_sound : ∀ {xs ys : LocMap Arm64Loc},
    arm64LocMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [arm64LocMapEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [arm64LocEq_sound h.1.1, h.1.2, arm64LocMapEq_sound h.2]

private theorem arm64SavedMapEq_sound : ∀ {xs ys : PreservedMap Arm64Loc},
    arm64SavedMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [arm64SavedMapEq, Bool.and_eq_true] at h
    rw [arm64LocEq_sound h.1.1, savedLocState_beq_sound h.1.2, arm64SavedMapEq_sound h.2]

private theorem arm64CtrlPureOpEq_sound {p1 p2 : CorePureOp}
    (h : arm64CtrlPureOpEq p1 p2 = true) : p1 = p2 :=
  of_decide_eq_true h

private theorem arm64CtrlOpsEq_sound : ∀ {xs ys : List Op},
    arm64CtrlOpsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | .pure _ _ :: _, .pure _ _ :: _, h => by
    simp only [arm64CtrlOpsEq, Bool.and_eq_true] at h
    rw [arm64CtrlPureOpEq_sound h.1.1, arm64VarListEq_sound h.1.2, arm64CtrlOpsEq_sound h.2]

private theorem l1Ctx_dup_dit {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) :
    l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx) :=
    l1Ctx_pers (arm64L0MachineOpt useTpidr) lm ctx
  exact Entails.trans (Entails.of_eq (pers_dup _))
    (sepConj_mono_right _ (sepConj_elim_right _ _))

private theorem elim_stepRel4 {useTpidr : Bool} {lm : LeakModel} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {locMap : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {A B C R Q : SepProp}
    (h : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s →
         s.sp = fs.currentSp → s.tpidrEl0 = cfg.tlsBase →
         (A ∗ B ∗ C ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
           PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s ∗ R) ⊢ Q) :
    (A ∗ B ∗ C ∗ L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs locMap savedMap retState env tr s ∗ R) ⊢ Q := by
  simp only [L1StepRel, v4_sepConj, v4_pure, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
    v4_tlsBase]
  refine Entails.trans
    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s ∧
           s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (A ∗ B ∗ C ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s ∗ R))
    (Entails.of_eq (by sep_perm))
    (pure_sepConj_elim_left fun ⟨hm, hsp, htls⟩ => h hm hsp htls)

private theorem elim_stepRel2 {useTpidr : Bool} {lm : LeakModel} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {locMap : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {A R Q : SepProp}
    (h : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s →
         s.sp = fs.currentSp → s.tpidrEl0 = cfg.tlsBase →
         (A ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
           PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s ∗ R) ⊢ Q) :
    (A ∗ L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs locMap savedMap retState env tr s ∗ R) ⊢ Q := by
  simp only [L1StepRel, v4_sepConj, v4_pure, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
    v4_tlsBase]
  refine Entails.trans
    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s ∧
           s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      (A ∗ arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s ∗ R))
    (Entails.of_eq (by sep_perm))
    (pure_sepConj_elim_left fun ⟨hm, hsp, htls⟩ => h hm hsp htls)

private theorem stepRel_intro {useTpidr : Bool} {lm : LeakModel} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {locMap : LocMap Arm64Loc} {savedMap : PreservedMap Arm64Loc}
    {retState : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State}
    (hm : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hsp : s.sp = fs.currentSp) (htls : s.tpidrEl0 = cfg.tlsBase) :
    (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s) ⊢
    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs locMap savedMap retState env tr s := by
  simp only [L1StepRel, v4_sepConj, v4_pure, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
    v4_tlsBase]
  exact pure_sepConj_intro_left ⟨hm, hsp, htls⟩ Entails.rfl

private theorem pure_step_bind {useTpidr : Bool} {lm : LeakModel} {ctx : SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    {R : SepProp} {Q : BitVec 64 → SepProp}
    (heval : AtomSep.evalPureInstr? pc insn (MachineRegs.ofState s) = some (nextPc, rb'))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit)
    (hcont : (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
      (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit nextPc Q) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ R) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEff onExit pc Q := by
  have hStep := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (tr := tr) heval hpure hdit
  have hFrame := L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr)
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ R) hStep
  simp only [v4_sepConj] at hFrame
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := nextPc)
    (mid := (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
              (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
            (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ R)) ?_ ?_
  · refine Entails.trans ?_ hFrame
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_dit lm ctx)) (Entails.of_eq (by sep_perm))
  · exact Entails.trans (Entails.of_eq (by sep_perm)) hcont

private theorem condBr_step_bind {useTpidr : Bool} {lm : LeakModel} {ctx : SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {s : _root_.Arm64.State}
    {rb' : MachineRegs} {taken : Bool} {tr : List (AsmCore.Effect RegWidth)}
    {R : SepProp} {Q : BitVec 64 → SepProp}
    (heval : AtomSep.evalPureInstr? pc insn (MachineRegs.ofState s) = some (nextPc, rb'))
    (htaken : AtomSep.Effects.condBrTaken? insn (MachineRegs.ofState s) = some taken)
    (hcont : (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
      (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .branch taken]) ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit nextPc Q) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗ R) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEff onExit pc Q := by
  have hStep := arm64_step_condBr_wp_opt useTpidr lm (onExit := onExit) (tr := tr) heval htaken
  have hFrame := L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr)
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ R) hStep
  simp only [v4_sepConj] at hFrame
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := nextPc)
    (mid := (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
              (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .branch taken])) ∗
            (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ R)) ?_ ?_
  · refine Entails.trans ?_ hFrame
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_dit lm ctx)) (Entails.of_eq (by sep_perm))
  · exact Entails.trans (Entails.of_eq (by sep_perm)) hcont

private theorem arm64StateOwnOpt_true' (s : _root_.Arm64.State) :
    arm64StateOwnOpt true s = arm64StateOwn s := rfl

private theorem retRel_elim {lm : LeakModel} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {post : List Val → SepProp} {pc' : BitVec 64} {R Q : SepProp}
    (hNoSlot : cc.callerReturnSlot = false)
    (h : ∀ sRet retVals trRet,
      pc' = fs.retAddr →
      cc.retLocs.map (Arm64Loc.readLoc sRet) = retVals →
      PreservedMatch Arm64Loc.readLoc .sp cc fs.savedPreserved sRet →
      sRet.sp = fs.entrySp →
      sRet.tpidrEl0 = cfg.tlsBase →
      (arm64StateOwn sRet ∗ arm64L0Machine.leakRes lm trRet ∗ post retVals ∗ R) ⊢ Q) :
    (L1RetRel arm64L0Machine lm cfg cc fs post pc' ∗ R) ⊢ Q := by
  simp only [L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure, v4_emp, l0_readLoc_t, l0_readSp_t,
    l0_readTls_t, l0_stateOwn_t, l0_spLoc_t, v4_tlsBase, hNoSlot, Bool.false_eq_true, ↓reduceIte]
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro sRet
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro retVals
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro trRet
  refine Entails.trans
    (Q := ⌜pc' = fs.retAddr ∧ cc.retLocs.map (Arm64Loc.readLoc sRet) = retVals ∧
           PreservedMatch Arm64Loc.readLoc .sp cc fs.savedPreserved sRet ∧
           sRet.sp = fs.entrySp ∧ sRet.tpidrEl0 = cfg.tlsBase⌝ ∗
      (emp ∗ (arm64StateOwn sRet ∗ arm64L0Machine.leakRes lm trRet ∗ post retVals ∗ R)))
    (Entails.of_eq (by sep_perm))
    (pure_sepConj_elim_left fun ⟨hpc, hrets, hpres, hsp, htls⟩ =>
      Entails.trans (sepConj_elim_right _ _)
        (h sRet retVals trRet hpc hrets hpres hsp htls))

private theorem locMap_lookup_decEq_eq {α : Type} (d1 d2 : DecidableEq α)
    (m : LocMap α) (l : α) :
    @LocMap.lookup α d1 m l = @LocMap.lookup α d2 m l := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    simp only [LocMap.lookup]
    by_cases h : p.1 = l <;> simp [h, ih]

private theorem locMap_lookup_mem {α : Type} [DecidableEq α] {m : LocMap α} {l : α} {v : VarId}
    (h : LocMap.lookup m l = some v) : (l, v) ∈ m := by
  induction m with
  | nil => simp [LocMap.lookup] at h
  | cons p rest ih =>
    rcases p with ⟨l', v'⟩
    simp only [LocMap.lookup] at h
    split at h
    · rename_i heq; injection h with hv; subst heq; subst hv; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem envMatches_to_default {m : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State}
    (h : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc m env s) :
    LocMap.EnvMatches Arm64Loc.readLoc m env s := by
  intro l v hl
  apply h l v
  rw [locMap_lookup_decEq_eq arm64LocDecEq instDecidableEqArm64Loc]
  exact hl

private theorem list_getD_map_of_getElem? {α β : Type} (f : α → β) (d : β)
    {xs : List α} {i : Nat} {a : α} (h : xs[i]? = some a) :
    (xs.map f).getD i d = f a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]

private theorem checkLocsVars_sound {locMap : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s) :
    ∀ {locs : List Arm64Loc} {vars : List VarId},
      checkLocsVars locMap locs vars = true →
      locs.map (Arm64Loc.readLoc s) = envGetList env vars
  | [], [], _ => rfl
  | l :: ls, v :: vs, h => by
    simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, envGetList]
    rw [hMatch l v h.1, checkLocsVars_sound hMatch h.2]

private theorem checkLocsPrefixVars_sound {locMap : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s) :
    ∀ {locs : List Arm64Loc} {vars : List VarId},
      checkLocsPrefixVars locMap locs vars = true →
      ∀ (i : Nat) (l : Arm64Loc) (v : Val),
        locs[i]? = some l → (envGetList env vars)[i]? = some v →
        Arm64Loc.readLoc s l = v
  | _, [], _, _, _, _, _, hv => by
    simp [envGetList] at hv
  | l0 :: _, v0 :: _, h, 0, l, v, hl, hv => by
    simp only [checkLocsPrefixVars, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
    simp only [envGetList, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hl; subst hv
    exact hMatch l0 v0 h.1
  | _ :: _, _ :: _, h, i + 1, l, v, hl, hv => by
    simp only [checkLocsPrefixVars, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hl
    simp only [envGetList, List.map_cons, List.getElem?_cons_succ] at hv
    exact checkLocsPrefixVars_sound hMatch h.2 i l v hl hv
  | [], _ :: _, h, _, _, _, _, _ => by
    simp [checkLocsPrefixVars] at h

private theorem arm64SyscallRegsMatch_of_prefix {locMap : LocMap Arm64Loc}
    {nr : BitVec 64} {sysArgs : List VarId} {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hx8 : (MachineRegs.ofState s).x8 = nr)
    (hArgs : checkLocsPrefixVars locMap arm64SyscallArgLocs sysArgs = true) :
    arm64SyscallRegsMatch nr (envGetList env sysArgs) (MachineRegs.ofState s) := by
  have hPref := checkLocsPrefixVars_sound hMatch hArgs
  refine ⟨hx8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; have h := hPref 0 Arm64Loc.x0 v rfl hv; simp only [Arm64Loc.readLoc] at h; rw [← h]; rfl
  · intro v hv; have h := hPref 1 Arm64Loc.x1 v rfl hv; simp only [Arm64Loc.readLoc] at h; rw [← h]; rfl
  · intro v hv; have h := hPref 2 Arm64Loc.x2 v rfl hv; simp only [Arm64Loc.readLoc] at h; rw [← h]; rfl
  · intro v hv; have h := hPref 3 Arm64Loc.x3 v rfl hv; simp only [Arm64Loc.readLoc] at h; rw [← h]; rfl
  · intro v hv; have h := hPref 4 Arm64Loc.x4 v rfl hv; simp only [Arm64Loc.readLoc] at h; rw [← h]; rfl
  · intro v hv; have h := hPref 5 Arm64Loc.x5 v rfl hv; simp only [Arm64Loc.readLoc] at h; rw [← h]; rfl

private theorem checkTargetArgs_sound {locMap tgtLocs : LocMap Arm64Loc}
    {argVars : List VarId} {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hChk : checkTargetArgs locMap tgtLocs argVars = true) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      tgtLocs (envGetList env argVars).reverse s := by
  intro l paramIdx hl
  have hmem : (l, paramIdx) ∈ tgtLocs := @locMap_lookup_mem Arm64Loc arm64LocDecEq _ _ _ hl
  simp only [checkTargetArgs, List.all_eq_true] at hChk
  have hp := hChk (l, paramIdx) hmem
  dsimp only at hp
  cases hget : argVars.reverse[paramIdx]? with
  | none => rw [hget] at hp; exact False.elim (Bool.false_ne_true hp)
  | some v =>
    rw [hget] at hp
    simp only [beq_iff_eq] at hp
    have hread : Arm64Loc.readLoc s l = envGet env v := hMatch l v hp
    rw [hread, envGet, envGetList, ← List.map_reverse]
    exact (list_getD_map_of_getElem? (envGet env) (.int .w64 0#64) hget).symm

private theorem preservedMap_interp_congr {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (h : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s2 := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨l, st⟩
    simp only [PreservedMap.interp]
    rw [ih]
    cases st <;> simp [PreservedMap.entryRes, l0_readLoc, h]

private theorem preservedMap_interp_allInReg_withSpOffset {useTpidr : Bool}
    (fs : FrameState Arm64Loc) (off : Int)
    (cc : CallConv Arm64Loc) (s : _root_.Arm64.State) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset off)
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s := by
  have haux : ∀ (locs : List Arm64Loc),
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset off) (locs.map fun l => (l, .inReg)) s =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs (locs.map fun l => (l, .inReg)) s := by
    intro locs
    induction locs with
    | nil => rfl
    | cons l rest ih =>
      change (PreservedMap.entryRes (arm64L0MachineOpt useTpidr) (fs.withSpOffset off) l .inReg s ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset off)
            (rest.map fun l => (l, .inReg)) s) =
        (PreservedMap.entryRes (arm64L0MachineOpt useTpidr) fs l .inReg s ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs (rest.map fun l => (l, .inReg)) s)
      rw [ih]; rfl
  unfold PreservedMap.allInReg
  exact haux _

private theorem retAddrRes_congr {useTpidr : Bool} {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {rs : SavedLocState} {s1 s2 : _root_.Arm64.State}
    (h : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s1 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s2 := by
  simp only [retAddrRes, l0_lrLoc, l0_readLoc]
  split
  · rfl
  · cases rs <;> simp [h]

private theorem arm64ApplyRegs_ofState_readLoc (s : _root_.Arm64.State) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs (MachineRegs.ofState s) s) l = Arm64Loc.readLoc s l := by
  rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]

private theorem arm64ApplyRegs_ofState_sp (s : _root_.Arm64.State) :
    (arm64ApplyRegs (MachineRegs.ofState s) s).sp = s.sp := by
  have h := arm64ApplyRegs_ofState_readLoc s .sp
  simp only [Arm64Loc.readLoc] at h
  injection h

private theorem readReg64_of_readLoc_gpr (s : _root_.Arm64.State) (rt : Reg) (loc : Arm64Loc)
    (hloc : arm64GprLoc? rt = some loc) :
    Arm64Loc.readLoc s loc = .int .w64 ((MachineRegs.ofState s).readReg64 rt) := by
  cases rt with
  | sp | xzr => simp [arm64GprLoc?] at hloc
  | gpr idx =>
    simp only [arm64GprLoc?] at hloc
    split at hloc
    · rename_i hlt
      injection hloc with hEq; subst hEq
      rw [Arm64Loc.readLoc_x_eq_readReg64]
      have hidx : BitVec.ofNat 5 idx.toNat = idx := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hidx, MachineRegs.readReg64_ofState]
    · cases hloc

theorem l1StepRel_peek_gpr (lm : LeakModel) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st : Arm64StepState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (rn : Reg) (fnLoc : Arm64Loc) (fnPtrVar : VarId)
    (hloc : arm64GprLoc? rn = some fnLoc) (hlu : arm64Lookup st.locMap fnLoc = some fnPtrVar) :
    L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ⊢
      ⌜(MachineRegs.ofState s).readReg64 rn = (envGet env fnPtrVar).as64⌝ ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s := by
  simp only [L1StepRel, v4_sepConj, v4_pure, l0_readLoc_t, l0_readSp_t, l0_readTls_t, l0_stateOwn_t,
    v4_tlsBase]
  apply pure_sepConj_elim_left
  intro hStep
  have hFn : (MachineRegs.ofState s).readReg64 rn = (envGet env fnPtrVar).as64 := by
    have h1 := hStep.1 fnLoc fnPtrVar hlu
    rw [readReg64_of_readLoc_gpr s rn fnLoc hloc] at h1
    rw [← h1]
  exact pure_sepConj_intro_left hFn (pure_sepConj_intro_left hStep Entails.rfl)

private theorem spAlign_add_offset {base : BitVec 64} {off : Int} {align : Nat}
    (_hpos : 0 < align) (hdvd : (2 ^ 64) % align = 0)
    (hbase : base.toNat % align = 0) (hoff : off % (align : Int) = 0) :
    (base + intToBv64 off).toNat % align = 0 := by
  have hdvdNat : align ∣ 2 ^ 64 := Nat.dvd_of_mod_eq_zero hdvd
  have hdvdBase : align ∣ base.toNat := Nat.dvd_of_mod_eq_zero hbase
  have hdvdIntPow : (align : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.ofNat_dvd.mpr hdvdNat
  have hdvdIntOff : (align : Int) ∣ off := Int.dvd_of_emod_eq_zero hoff
  have hdvdEmod : (align : Int) ∣ off % ((2 ^ 64 : Nat) : Int) := by
    rcases hdvdIntOff with ⟨k1, hk1⟩
    rcases hdvdIntPow with ⟨k2, hk2⟩
    refine ⟨k1 - k2 * (off / ((2 ^ 64 : Nat) : Int)), ?_⟩
    rw [Int.emod_def, hk1, hk2, Int.mul_sub, Int.mul_assoc]
  have hnn : 0 ≤ off % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg off (by decide)
  have hdvdBv : align ∣ (intToBv64 off).toNat := by
    simp only [intToBv64, BitVec.toNat_ofInt]
    have hcast : (((off % ((2 ^ 64 : Nat) : Int)).toNat : Int)) = off % ((2 ^ 64 : Nat) : Int) :=
      Int.toNat_of_nonneg hnn
    exact Int.ofNat_dvd.mp (hcast ▸ hdvdEmod)
  rw [BitVec.toNat_add]
  have hsum : align ∣ base.toNat + (intToBv64 off).toNat := Nat.dvd_add hdvdBase hdvdBv
  have hmod : (base.toNat + (intToBv64 off).toNat) % (2 ^ 64) =
      (base.toNat + (intToBv64 off).toNat) -
        (2 ^ 64) * ((base.toNat + (intToBv64 off).toNat) / (2 ^ 64)) := by
    have := Nat.div_add_mod (base.toNat + (intToBv64 off).toNat) (2 ^ 64); omega
  rw [hmod]
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_sub hsum (Nat.dvd_trans hdvdNat (Nat.dvd_mul_right _ _)))

private theorem bit64_test_eq_and_ne_zero (v : BitVec 64) (bitPos : Nat) (hlt : bitPos < 64) :
    ((v &&& (1#64 <<< bitPos)) != 0#64) = v.getLsbD bitPos := by
  have hget : ∀ i < 64, (v &&& (1#64 <<< bitPos)).getLsbD i =
      (decide (i = bitPos) && v.getLsbD bitPos) := by
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hge : bitPos ≤ i
    · have hnotlt : ¬ (i < bitPos) := by omega
      simp only [hnotlt, decide_false, Bool.not_false, Bool.true_and]
      have h1 : (1#64).getLsbD (i - bitPos) = decide (i - bitPos = 0) := by
        cases h0 : i - bitPos with
        | zero => rfl
        | succ k =>
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod,
            Nat.testBit, Nat.shiftRight_succ_inside]
          simp
      rw [h1]
      by_cases heq : i = bitPos
      · subst heq; simp
      · have hne : i - bitPos ≠ 0 := by omega
        simp [heq, hne]
    · have hlti : i < bitPos := by omega
      have hne : i ≠ bitPos := by omega
      simp [hlti, hne]
  cases hb : v.getLsbD bitPos with
  | false =>
    have hzero : v &&& (1#64 <<< bitPos) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [hget i hi, hb]; simp
    simp [hzero]
  | true =>
    have hne : v &&& (1#64 <<< bitPos) ≠ 0#64 := by
      intro heq
      have hbit := congrArg (fun x => x.getLsbD bitPos) heq
      rw [hget bitPos hlt, hb] at hbit; simp at hbit
    simp [bne, hne]

/-! ## 2. Canonical Condition Builders for `CBZ`/`CBNZ` & `TBZ`/`TBNZ` -/

/-- Canonical L1 pure op sequence evaluating the `CBZ`/`CBNZ` branch condition from `locMap`. -/
@[expose] def arm64CbzOps (w : RegWidth) (isNonZero : Bool) (rt : Reg)
    (locMap : LocMap Arm64Loc) : Option (List Op × VarId) :=
  let pred : CmpPred := if isNonZero then .ne else .eq
  match rt with
  | .xzr => some ([.pure (.constBool (!isNonZero)) []], 0)
  | .sp => none
  | .gpr _ =>
      match arm64GprLoc? rt with
      | none => none
      | some loc =>
          match arm64Lookup locMap loc with
          | none => none
          | some rtVar =>
              match w with
              | .W64 =>
                  some ([.pure (.const .w64 0#64) [], .pure (.cmp pred .w64) [rtVar + 1, 0]], 0)
              | .W32 =>
                  some ([.pure (.trunc .w64 .w32) [rtVar],
                         .pure (.const .w32 0#32) [],
                         .pure (.cmp pred .w32) [1, 0]], 0)

/-- Canonical L1 pure op sequence evaluating the `TBZ`/`TBNZ` branch condition from `locMap`. -/
@[expose] def arm64TbzOps (isNonZero : Bool) (rt : Reg) (bitPos : Nat)
    (locMap : LocMap Arm64Loc) : Option (List Op × VarId) :=
  if decide (bitPos < 64) then
    let pred : CmpPred := if isNonZero then .ne else .eq
    match rt with
    | .xzr => some ([.pure (.constBool (!isNonZero)) []], 0)
    | .sp => none
    | .gpr _ =>
        match arm64GprLoc? rt with
        | none => none
        | some loc =>
            match arm64Lookup locMap loc with
            | none => none
            | some rtVar =>
                let mask : BitVec 64 := 1#64 <<< bitPos
                some ([.pure (.const .w64 mask) [],
                       .pure (.bin .and .w64) [rtVar + 1, 0],
                       .pure (.const .w64 0#64) [],
                       .pure (.cmp pred .w64) [1, 0]], 0)
  else
    none

theorem arm64CbzOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : RegWidth) (isNonZero : Bool) (rt : Reg) (locMap : LocMap Arm64Loc)
    (ops : List Op) (condVar : VarId) (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hOps : arm64CbzOps w isNonZero rt locMap = some (ops, condVar)) :
    let val := (MachineRegs.ofState s).readReg w rt
    let taken := if isNonZero then (val == 0#64) != true else val == 0#64
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = ops.length ∧ envGet (pushed ++ env) condVar = .bool taken⌝ ∗
        k (pushed ++ env) := by
  dsimp only
  cases rt with
  | sp => simp [arm64CbzOps] at hOps
  | xzr =>
    simp only [arm64CbzOps, Option.some.injEq, Prod.mk.injEq] at hOps
    rcases hOps with ⟨rfl, rfl⟩
    simp only [wpOps, wpOp, evalCorePureOp]
    refine exists_intro' ([Val.bool (!isNonZero)] : List Val)
      (pure_sepConj_intro_left ?_ Entails.rfl)
    refine ⟨rfl, ?_⟩
    cases w <;> cases isNonZero <;>
      simp [MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, envGet]
  | gpr idx =>
    simp only [arm64CbzOps] at hOps
    cases hloc : arm64GprLoc? (.gpr idx) with
    | none => rw [hloc] at hOps; simp at hOps
    | some loc =>
      rw [hloc] at hOps; dsimp only at hOps
      cases hlu : arm64Lookup locMap loc with
      | none => rw [hlu] at hOps; simp at hOps
      | some rtVar =>
        rw [hlu] at hOps; dsimp only at hOps
        have hrt : envGet env rtVar = .int .w64 ((MachineRegs.ofState s).readReg64 (.gpr idx)) := by
          rw [← hMatch loc rtVar hlu]
          exact readReg64_of_readLoc_gpr s (.gpr idx) loc hloc
        cases w with
        | W64 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hOps
          rcases hOps with ⟨rfl, rfl⟩
          simp only [wpOps, wpOp, evalCorePureOp, envGetList, argAt, envGet, List.map,
            List.getD_cons_zero, List.getD_cons_succ, hrt, Val.asInt]
          refine exists_intro'
            ([Val.bool (evalCmpPred (if isNonZero then .ne else .eq) .w64
                ((MachineRegs.ofState s).readReg64 (.gpr idx)) 0#64),
              Val.int .w64 0#64] : List Val)
            (pure_sepConj_intro_left ?_ Entails.rfl)
          refine ⟨rfl, ?_⟩
          cases isNonZero <;> simp [evalCmpPred, MachineRegs.readReg, bne]
        | W32 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hOps
          rcases hOps with ⟨rfl, rfl⟩
          simp only [wpOps, wpOp, evalCorePureOp, envGetList, argAt, envGet, List.map,
            List.getD_cons_zero, List.getD_cons_succ, hrt, Val.asInt]
          refine exists_intro'
            ([Val.bool (evalCmpPred (if isNonZero then .ne else .eq) .w32
                (((MachineRegs.ofState s).readReg64 (.gpr idx)).truncate 32) 0#32),
              Val.int .w32 0#32,
              Val.int .w32 (((MachineRegs.ofState s).readReg64 (.gpr idx)).truncate 32)] : List Val)
            (pure_sepConj_intro_left ?_ Entails.rfl)
          refine ⟨rfl, ?_⟩
          have hz : ((MachineRegs.ofState s).readReg .W32 (.gpr idx) == 0#64) =
              (((MachineRegs.ofState s).readReg64 (.gpr idx)).truncate 32 == 0#32) := by
            simp only [MachineRegs.readReg, MachineRegs.readReg32, BitVec.zeroExtend, BitVec.truncate]
            by_cases h0 : BitVec.setWidth 32 ((MachineRegs.ofState s).readReg64 (.gpr idx)) = 0#32
            · rw [h0]; rfl
            · have hne : BitVec.setWidth 64
                  (BitVec.setWidth 32 ((MachineRegs.ofState s).readReg64 (.gpr idx))) ≠ 0#64 := by
                intro heq; apply h0
                have htr := congrArg (BitVec.setWidth 32) heq; simpa using htr
              rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h0]
          cases isNonZero <;>
            simp only [↓reduceIte, Bool.false_eq_true, evalCmpPred, List.cons_append,
              List.getD_cons_zero, hz, bne, beq_true]

theorem arm64TbzOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (isNonZero : Bool) (rt : Reg) (bitPos : Nat) (locMap : LocMap Arm64Loc)
    (ops : List Op) (condVar : VarId) (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hOps : arm64TbzOps isNonZero rt bitPos locMap = some (ops, condVar)) :
    let taken := ((MachineRegs.ofState s).readReg64 rt).getLsbD bitPos == isNonZero
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = ops.length ∧ envGet (pushed ++ env) condVar = .bool taken⌝ ∗
        k (pushed ++ env) := by
  dsimp only
  simp only [arm64TbzOps] at hOps
  split at hOps
  · rename_i hlt
    have hbit : bitPos < 64 := of_decide_eq_true hlt
    cases rt with
    | sp => simp at hOps
    | xzr =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hOps
      rcases hOps with ⟨rfl, rfl⟩
      simp only [wpOps, wpOp, evalCorePureOp]
      refine exists_intro' ([Val.bool (!isNonZero)] : List Val)
        (pure_sepConj_intro_left ?_ Entails.rfl)
      refine ⟨rfl, ?_⟩
      cases isNonZero <;> simp [MachineRegs.readReg64, envGet]
    | gpr idx =>
      cases hloc : arm64GprLoc? (.gpr idx) with
      | none => rw [hloc] at hOps; simp at hOps
      | some loc =>
        rw [hloc] at hOps; dsimp only at hOps
        cases hlu : arm64Lookup locMap loc with
        | none => rw [hlu] at hOps; simp at hOps
        | some rtVar =>
          rw [hlu] at hOps; dsimp only at hOps
          simp only [Option.some.injEq, Prod.mk.injEq] at hOps
          rcases hOps with ⟨rfl, rfl⟩
          have hrt : envGet env rtVar = .int .w64 ((MachineRegs.ofState s).readReg64 (.gpr idx)) := by
            rw [← hMatch loc rtVar hlu]
            exact readReg64_of_readLoc_gpr s (.gpr idx) loc hloc
          simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, envGetList, argAt, envGet, List.map,
            List.getD_cons_zero, List.getD_cons_succ, hrt, Val.asInt, BinOp.isDiv, Bool.false_eq_true,
            ↓reduceIte]
          let v := (MachineRegs.ofState s).readReg64 (.gpr idx)
          let mask : BitVec 64 := 1#64 <<< bitPos
          refine exists_intro'
            ([Val.bool (evalCmpPred (if isNonZero then .ne else .eq) .w64 (v &&& mask) 0#64),
              Val.int .w64 0#64, Val.int .w64 (v &&& mask), Val.int .w64 mask] : List Val)
            (pure_sepConj_intro_left ?_ Entails.rfl)
          refine ⟨rfl, ?_⟩
          have htest := bit64_test_eq_and_ne_zero v bitPos hbit
          cases isNonZero with
          | true =>
            simp only [↓reduceIte, evalCmpPred, beq_true]
            exact congrArg Val.bool htest
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalCmpPred, beq_false]
            have : (v &&& mask == 0#64) = !(v.getLsbD bitPos) := by
              dsimp only [mask]; rw [← htest]; simp [bne]
            exact congrArg Val.bool this
  · cases hOps

/-! ## 3. Block Terminator & Fallthrough Judgment (`Arm64TermSimOk`, `checkArm64Term`) -/

/-- Parameterized per-terminator L0 → L1 simulation judgment over `arm64L0MachineOpt useTpidr`. -/
@[expose] def Arm64TermSimOkOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
    (∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
       (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit tgtMb.addr cont) →
    (∀ pc', L1ExitRel (arm64L0MachineOpt useTpidr) lm cfg cc fs post tailPost pc' ⊢ cont pc') →
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
    (arm64L0MachineOpt useTpidr).wpAtEff onExit pc cont

/-- Per-terminator L0 → L1 simulation judgment matching the tail of `ProofLib.V4.L1.BlockSimOk`.
    Definitionally equal to `Arm64TermSimOkOpt true`. -/
@[expose] def Arm64TermSimOk (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
    (∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
       (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      arm64L0Machine.wpAtEff onExit tgtMb.addr cont) →
    (∀ pc', L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ⊢ cont pc') →
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
    arm64L0Machine.wpAtEff onExit pc cont

/-- Parameterized zero-instruction fallthrough simulation judgment over `arm64L0MachineOpt useTpidr`. -/
@[expose] def Arm64FallthroughSimOkOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (nextPc : BitVec 64)
    (st : Arm64StepState) (ops : List Op) (term : Term) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
    (∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
       (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit tgtMb.addr cont) →
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
    (arm64L0MachineOpt useTpidr).wpAtEff onExit nextPc cont

/-- Zero-instruction fallthrough simulation judgment for blocks ending with an implicit fallthrough
    to `Term.br tgt argVars` at `nextPc`. Definitionally equal to `Arm64FallthroughSimOkOpt true`. -/
@[expose] def Arm64FallthroughSimOk (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (nextPc : BitVec 64)
    (st : Arm64StepState) (ops : List Op) (term : Term) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
    (∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
       (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      arm64L0Machine.wpAtEff onExit tgtMb.addr cont) →
    (l1Ctx arm64L0Machine lm ctx ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
    arm64L0Machine.wpAtEff onExit nextPc cont

/-- Decidable checker for 0-instruction fallthrough (`ops = []`, `term = .br tgt argVars`). -/
@[expose] def checkArm64Fallthrough (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (nextPc : BitVec 64) (st : Arm64StepState) (ops : List Op) (term : Term) : Bool :=
  match ops, term with
  | [], .br tgt argVars =>
      checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
        st.locMap st nextPc tgt argVars
  | _, _ => false

theorem checkArm64Fallthrough_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (nextPc : BitVec 64)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState
      nextPc st ops term = true) :
    Arm64FallthroughSimOkOpt useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId nextPc st ops term := by
  cases ops with
  | cons _ _ => simp [checkArm64Fallthrough] at hChk
  | nil =>
    cases term with
    | br tgt argVars =>
      simp only [checkArm64Fallthrough, checkBranchTarget] at hChk
      cases hmb : mcfg.blocks[tgt]? with
      | none => rw [hmb] at hChk; simp at hChk
      | some tgtMb =>
        rw [hmb] at hChk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
        rcases hChk with ⟨⟨⟨⟨hAddr, hSpOff⟩, hSaved⟩, hRetSt⟩, hArgs⟩
        have hSavedEq := arm64SavedMapEq_sound hSaved
        have hRetEq := savedLocState_beq_sound hRetSt
        intro envCtx cfg fs post tailPost onExit jump cont env tr s hJump
        simp only [wpOps, wpTerm]
        refine elim_stepRel2 fun hMatch hSp hTls => ?_
        rw [← hAddr]
        refine Entails.trans ?_ (hJump tgt (envGetList env argVars) tgtMb tr s
          (by simp [termTargets]) hmb)
        refine Entails.trans
          (Q := l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
            (arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
            jump tgt (envGetList env argVars))
          (Entails.of_eq (by sep_perm))
          (sepConj_mono_right _ (sepConj_mono_left _ ?_))
        rw [← hSavedEq, ← hRetEq, ← hSpOff]
        exact stepRel_intro (checkTargetArgs_sound hMatch hArgs) hSp hTls
    | condBr _ _ _ _ _ | switch _ _ _ | ret _ | tailCall _ _ _ | tailCallInd _ _ _
    | unreachable =>
      simp [checkArm64Fallthrough] at hChk

theorem checkArm64Fallthrough_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (nextPc : BitVec 64)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState
      nextPc st ops term = true) :
    Arm64FallthroughSimOk lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId nextPc st ops term :=
  checkArm64Fallthrough_soundOpt true lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
    blkId nextPc st ops term hChk

/-- Check that `(nrVar, sysArgs)` resolves `x8` and a prefix of `x0..x5` (`sysArgs.length ≤ 6`)
    in `locMap`. -/
@[expose] def checkArm64SvcRegs (locMap : LocMap Arm64Loc)
    (nrVar : VarId) (sysArgs : List VarId) : Bool :=
  (arm64Lookup locMap arm64SyscallNrLoc == some nrVar) &&
    checkLocsPrefixVars locMap arm64SyscallArgLocs sysArgs

private theorem checkArm64SvcRegs_sound {locMap : LocMap Arm64Loc} {nrVar : VarId}
    {sysArgs : List VarId} {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hChk : checkArm64SvcRegs locMap nrVar sysArgs = true) :
    arm64SyscallRegsMatch (envGet env nrVar).as64 (envGetList env sysArgs)
      (MachineRegs.ofState s) := by
  simp only [checkArm64SvcRegs, Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨hnr, hargs⟩
  have h8 := hMatch arm64SyscallNrLoc nrVar hnr
  simp only [Arm64Loc.readLoc] at h8
  exact arm64SyscallRegsMatch_of_prefix hMatch (by rw [← h8]; rfl) hargs

/-- Match the canonical 4-op exiting-syscall assertion sequence. -/
@[expose] def matchArm64SvcExitingOps (ops : List Op) :
    Option (BitVec 64 × VarId × VarId × List VarId) :=
  match ops with
  | [o1, o2, o3, o4] =>
      match o1 with
      | .pure (.const .w64 nrConst) [] =>
          match o2 with
          | .pure (.cmp .eq .w64) [nrCmp, 0] =>
              match o3 with
              | .assert 0 =>
                  match o4 with
                  | .syscall nrCall sysArgs => some (nrConst, nrCmp, nrCall, sysArgs)
                  | _ => none
              | _ => none
          | _ => none
      | _ => none
  | _ => none

private theorem matchArm64SvcExitingOps_sound {ops : List Op}
    {nrConst : BitVec 64} {nrCmp nrCall : VarId} {sysArgs : List VarId}
    (h : matchArm64SvcExitingOps ops = some (nrConst, nrCmp, nrCall, sysArgs)) :
    ops = [.pure (.const .w64 nrConst) [], .pure (.cmp .eq .w64) [nrCmp, 0],
           .assert 0, .syscall nrCall sysArgs] := by
  rcases ops with _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | _⟩⟩⟩⟩
  all_goals try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  cases o1 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  rename_i p1 a1; cases p1 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  rename_i w1 v1; cases w1 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  cases a1 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  cases o2 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  rename_i p2 a2; cases p2 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  rename_i c2 w2; cases c2 <;> cases w2 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  rcases a2 with _ | ⟨x2, _ | ⟨y2, t2⟩⟩ <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  cases y2 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  cases t2 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  cases o3 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  rename_i a3; cases a3 <;> try (dsimp only [matchArm64SvcExitingOps] at h; cases h)
  cases o4 with
  | syscall _ _ =>
    simp only [matchArm64SvcExitingOps, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | _ => dsimp only [matchArm64SvcExitingOps] at h; cases h

/-- Decidable checker for an exiting `SVC #0` terminator whose syscall number is asserted equal
    to a whitelisted exiting constant (`SYS_exit` / `SYS_exit_group`), valid for ALL `onExit`. -/
@[expose] def checkArm64SvcExitingTerm (insn : Instr) (st : Arm64StepState)
    (ops : List Op) (term : Term) : Bool :=
  match insn, term with
  | .system false 0#16, .unreachable =>
      match matchArm64SvcExitingOps ops with
      | none => false
      | some (nrConst, nrCmp, nrCall, sysArgs) =>
          match arm64SyscallContract.whitelist nrConst with
          | some sc =>
              sc.isExiting &&
              match arm64Lookup st.locMap arm64SyscallNrLoc with
              | none => false
              | some nrVar =>
                  (nrCmp == nrVar + 1) &&
                  (nrCall == nrVar + 2 || nrCall == 1) &&
                  checkLocsPrefixVars (LocMap.shift st.locMap 2) arm64SyscallArgLocs sysArgs
          | none => false
  | _, _ => false

theorem checkArm64SvcExitingTerm_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64SvcExitingTerm insn st ops term = true) :
    Arm64TermSimOk lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId pc insn st ops term := by
  cases insn with
  | system isHvc imm =>
    cases isHvc with
    | true => simp [checkArm64SvcExitingTerm] at hChk
    | false =>
      by_cases himm : imm = 0#16
      · subst himm
        cases term with
        | unreachable =>
          simp only [checkArm64SvcExitingTerm] at hChk
          cases hm : matchArm64SvcExitingOps ops with
          | none => rw [hm] at hChk; simp at hChk
          | some q =>
            rcases q with ⟨nrConst, nrCmp, nrCall, sysArgs⟩
            have hOpsEq := matchArm64SvcExitingOps_sound hm
            rw [hm] at hChk; dsimp only at hChk
            cases hwl : arm64SyscallContract.whitelist nrConst with
            | none => rw [hwl] at hChk; simp at hChk
            | some sc =>
              rw [hwl] at hChk
              cases hlu : arm64Lookup st.locMap arm64SyscallNrLoc with
              | none => rw [hlu] at hChk; simp at hChk
              | some nrVar =>
                rw [hlu] at hChk
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hChk
                rcases hChk with ⟨hExit, ⟨⟨hCmp, hCall⟩, hArgs⟩⟩
                subst hCmp; subst hOpsEq
                intro envCtx cfg fs post tailPost onExit jump cont env tr s _ _
                refine elim_stepRel4 (useTpidr := true) fun hMatch _ hTls => ?_
                simp only [arm64L0MachineOpt_true, arm64StateOwnOpt_true']
                have h8 : envGet env nrVar = .int .w64 (MachineRegs.ofState s).x8 := by
                  have := hMatch arm64SyscallNrLoc nrVar hlu
                  simp only [Arm64Loc.readLoc] at this
                  exact this.symm
                have h8' : env.getD nrVar (.int .w64 0#64) = .int .w64 (MachineRegs.ofState s).x8 := h8
                simp only [wpOps, wpOp, v4_sepConj, v4_pure, evalCorePureOp, evalCmpPred,
                  envGetList, argAt, List.map, List.getD_cons_zero, List.getD_cons_succ,
                  envGet, h8', Val.asInt_int, Val.asBool]
                let env2 : List Val :=
                  .bool ((MachineRegs.ofState s).x8 == nrConst) :: .int .w64 nrConst :: env
                refine Entails.trans
                  (Q := ⌜((MachineRegs.ofState s).x8 == nrConst) = true⌝ ∗
                    (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗
                      arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwn s ∗
                      arm64L0Machine.leakRes lm tr ∗
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                      arm64V4Arch.emitLeak lm
                        (LeakEvent.syscallObs (env2.getD nrCall (.int .w64 0#64)).as64
                          ((sysArgs.map (fun v => env2.getD v (.int .w64 0#64))).map Val.as64)) ∗
                      arm64V4Arch.wpSyscall lm cfg onExit (env2.getD nrCall (.int .w64 0#64)).as64
                        (sysArgs.map (fun v => env2.getD v (.int .w64 0#64)))
                        (fun r => wpTerm arm64V4Arch lm envCtx blkId jump post tailPost .unreachable
                          (r :: env2))))
                  (Entails.of_eq (by dsimp only [env2]; sep_perm))
                  (pure_sepConj_elim_left fun hCmpVal => ?_)
                have hNrEq : (MachineRegs.ofState s).x8 = nrConst := beq_iff_eq.mp hCmpVal
                have hMatch2 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (LocMap.shift st.locMap 2) env2 s := by
                  simpa [env2] using @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    st.locMap env [.bool ((MachineRegs.ofState s).x8 == nrConst), .int .w64 nrConst]
                    s hMatch
                have hNrCall : (envGet env2 nrCall).as64 = nrConst := by
                  rcases hCall with rfl | rfl
                  · simp only [env2, envGet, List.getD_cons_succ, h8', hNrEq]
                  · rfl
                have hRegs : arm64SyscallRegsMatch (envGet env2 nrCall).as64
                    (envGetList env2 sysArgs) (MachineRegs.ofState s) :=
                  arm64SyscallRegsMatch_of_prefix hMatch2 (by rw [hNrCall, hNrEq]) hArgs
                have hWl' : arm64SyscallContract.whitelist (envGet env2 nrCall).as64 = some sc := by
                  rw [hNrCall]; exact hwl
                refine Entails.trans ?_ (arm64_step_svc_exiting_wp lm (tr := tr)
                  (k := fun r => wpTerm arm64V4Arch lm envCtx blkId jump post tailPost .unreachable (r :: env2))
                  (Q := cont) hWl' hExit hTls hRegs)
                refine Entails.trans
                  (Q := (arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwn s ∗
                      arm64L0Machine.leakRes lm tr ∗
                      arm64V4Arch.wpSyscall lm cfg onExit (envGet env2 nrCall).as64
                        (envGetList env2 sysArgs)
                        (fun r => wpTerm arm64V4Arch lm envCtx blkId jump post tailPost .unreachable
                          (r :: env2))) ∗
                    (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                      arm64V4Arch.emitLeak lm
                        (LeakEvent.syscallObs (envGet env2 nrCall).as64
                          ((envGetList env2 sysArgs).map Val.as64))))
                  (Entails.of_eq (by dsimp only [env2, envGet, envGetList]; sep_perm))
                  (sepConj_elim_left _ _)
        | _ => simp [checkArm64SvcExitingTerm] at hChk
      · simp [checkArm64SvcExitingTerm, himm] at hChk
  | _ => simp [checkArm64SvcExitingTerm] at hChk

/-- `NoTpidr` soundness of `checkArm64SvcExitingTerm` over `arm64L0MachineOpt false` and
    `arm64V4ArchNoTpidr` (zero `tpidrOwn` obligations). -/
theorem checkArm64SvcExitingTerm_noTpidr_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64SvcExitingTerm insn st ops term = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    (l1Ctx (arm64L0MachineOpt false) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt false) lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4ArchNoTpidr lm envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4ArchNoTpidr lm envCtx blkId jump post tailPost term env') ⊢
    (arm64L0MachineOpt false).wpAtEff onExit pc cont := by
  cases insn with
  | system isHvc imm =>
    cases isHvc with
    | true => simp [checkArm64SvcExitingTerm] at hChk
    | false =>
      by_cases himm : imm = 0#16
      · subst himm
        cases term with
        | unreachable =>
          simp only [checkArm64SvcExitingTerm] at hChk
          cases hm : matchArm64SvcExitingOps ops with
          | none => rw [hm] at hChk; simp at hChk
          | some q =>
            rcases q with ⟨nrConst, nrCmp, nrCall, sysArgs⟩
            have hOpsEq := matchArm64SvcExitingOps_sound hm
            rw [hm] at hChk; dsimp only at hChk
            cases hwl : arm64SyscallContract.whitelist nrConst with
            | none => rw [hwl] at hChk; simp at hChk
            | some sc =>
              rw [hwl] at hChk
              cases hlu : arm64Lookup st.locMap arm64SyscallNrLoc with
              | none => rw [hlu] at hChk; simp at hChk
              | some nrVar =>
                rw [hlu] at hChk
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hChk
                rcases hChk with ⟨hExit, ⟨⟨hCmp, hCall⟩, hArgs⟩⟩
                subst hCmp; subst hOpsEq
                refine elim_stepRel4 (useTpidr := false) fun hMatch _ _ => ?_
                have h8 : envGet env nrVar = .int .w64 (MachineRegs.ofState s).x8 := by
                  have := hMatch arm64SyscallNrLoc nrVar hlu
                  simp only [Arm64Loc.readLoc] at this
                  exact this.symm
                have h8' : env.getD nrVar (.int .w64 0#64) = .int .w64 (MachineRegs.ofState s).x8 := h8
                simp only [wpOps, wpOp, arm64V4ArchNoTpidr_logic_sepConj, arm64V4ArchNoTpidr_logic_pure,
                  evalCorePureOp, evalCmpPred, envGetList, argAt, List.map, List.getD_cons_zero,
                  List.getD_cons_succ, envGet, h8', Val.asInt_int, Val.asBool]
                let env2 : List Val :=
                  .bool ((MachineRegs.ofState s).x8 == nrConst) :: .int .w64 nrConst :: env
                refine Entails.trans
                  (Q := ⌜((MachineRegs.ofState s).x8 == nrConst) = true⌝ ∗
                    (l1Ctx (arm64L0MachineOpt false) lm ctx ∗ arm64ModeCtx lm ∗
                      arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwnOpt false s ∗
                      (arm64L0MachineOpt false).leakRes lm tr ∗
                      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                      arm64V4ArchNoTpidr.emitLeak lm
                        (LeakEvent.syscallObs (env2.getD nrCall (.int .w64 0#64)).as64
                          ((sysArgs.map (fun v => env2.getD v (.int .w64 0#64))).map Val.as64)) ∗
                      arm64V4ArchNoTpidr.wpSyscall lm cfg onExit (env2.getD nrCall (.int .w64 0#64)).as64
                        (sysArgs.map (fun v => env2.getD v (.int .w64 0#64)))
                        (fun r => wpTerm arm64V4ArchNoTpidr lm envCtx blkId jump post tailPost .unreachable
                          (r :: env2))))
                  (Entails.of_eq (by dsimp only [env2]; sep_perm))
                  (pure_sepConj_elim_left fun hCmpVal => ?_)
                have hNrEq : (MachineRegs.ofState s).x8 = nrConst := beq_iff_eq.mp hCmpVal
                have hMatch2 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (LocMap.shift st.locMap 2) env2 s := by
                  simpa [env2] using @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    st.locMap env [.bool ((MachineRegs.ofState s).x8 == nrConst), .int .w64 nrConst]
                    s hMatch
                have hNrCall : (envGet env2 nrCall).as64 = nrConst := by
                  rcases hCall with rfl | rfl
                  · simp only [env2, envGet, List.getD_cons_succ, h8', hNrEq]
                  · rfl
                have hRegs : arm64SyscallRegsMatch (envGet env2 nrCall).as64
                    (envGetList env2 sysArgs) (MachineRegs.ofState s) :=
                  arm64SyscallRegsMatch_of_prefix hMatch2 (by rw [hNrCall, hNrEq]) hArgs
                have hWl' : arm64SyscallContract.whitelist (envGet env2 nrCall).as64 = some sc := by
                  rw [hNrCall]; exact hwl
                refine Entails.trans ?_ (arm64_step_svc_exiting_noTpidr_wp lm (cfg := cfg) (tr := tr)
                  (k := fun r => wpTerm arm64V4ArchNoTpidr lm envCtx blkId jump post tailPost .unreachable (r :: env2))
                  (Q := cont) hWl' hExit hRegs)
                refine Entails.trans
                  (Q := (arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwnOpt false s ∗
                      (arm64L0MachineOpt false).leakRes lm tr ∗
                      arm64V4ArchNoTpidr.wpSyscall lm cfg onExit (envGet env2 nrCall).as64
                        (envGetList env2 sysArgs)
                        (fun r => wpTerm arm64V4ArchNoTpidr lm envCtx blkId jump post tailPost .unreachable
                          (r :: env2))) ∗
                    (l1Ctx (arm64L0MachineOpt false) lm ctx ∗ arm64ModeCtx lm ∗
                      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                      arm64V4ArchNoTpidr.emitLeak lm
                        (LeakEvent.syscallObs (envGet env2 nrCall).as64
                          ((envGetList env2 sysArgs).map Val.as64))))
                  (Entails.of_eq (by dsimp only [env2, envGet, envGetList]; sep_perm))
                  (sepConj_elim_left _ _)
        | _ => simp [checkArm64SvcExitingTerm] at hChk
      · simp [checkArm64SvcExitingTerm, himm] at hChk
  | _ => simp [checkArm64SvcExitingTerm] at hChk

/-- Decidable block-terminator checker covering `B`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`,
    `RET X30`, exiting `SVC #0`, and `BRK`/`UDF`/any instruction with `Term.unreachable`. -/
@[expose] def checkArm64Term (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term) : Bool :=
  match insn, ops, term with
  | _, [], .unreachable => true
  | .b offset, [], .br tgt argVars =>
      checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
        st.locMap st (pc + offset) tgt argVars
  | .bCond cond offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64CondOps cond st.locMap with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := LocMap.shift st.locMap ops.length
          arm64CtrlOpsEq ops expOps && (condVar == expCondVar) &&
          checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
            shifted st (pc + offset) thenBlk thenArgs &&
          checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
            shifted st (pc + 4#64) elseBlk elseArgs
  | .cbz w isNonZero rt offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64CbzOps w isNonZero rt st.locMap with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := LocMap.shift st.locMap ops.length
          arm64CtrlOpsEq ops expOps && (condVar == expCondVar) &&
          checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
            shifted st (pc + offset) thenBlk thenArgs &&
          checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
            shifted st (pc + 4#64) elseBlk elseArgs
  | .tbz _ isNonZero rt bitPos offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64TbzOps isNonZero rt bitPos st.locMap with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := LocMap.shift st.locMap ops.length
          arm64CtrlOpsEq ops expOps && (condVar == expCondVar) &&
          checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
            shifted st (pc + offset) thenBlk thenArgs &&
          checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
            shifted st (pc + 4#64) elseBlk elseArgs
  | .ret (.gpr idx), [], .ret retVars =>
      !cc.callerReturnSlot &&
      (idx == 30#5) &&
      decide (st.spOffset = 0) &&
      SavedLocState.beq st.retState .inReg &&
      arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
      checkLocsVars st.locMap cc.retLocs retVars
  | .system false 0#16, ops, .unreachable =>
      checkArm64SvcExitingTerm (.system false 0#16) st ops .unreachable
  | _, _, _ => false

/-- Shared soundness helper for pure conditional branches (`B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`). -/
private theorem arm64_condBr_term_sound
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc offset : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (condVar : VarId)
    (thenBlk : BlockId) (thenArgs : List VarId) (elseBlk : BlockId) (elseArgs : List VarId)
    (takenFn : _root_.Arm64.State → Bool)
    (heval : ∀ s : _root_.Arm64.State,
      AtomSep.evalPureInstr? pc insn (MachineRegs.ofState s) =
        some (if takenFn s then pc + offset else pc + 4#64, MachineRegs.ofState s))
    (htaken : ∀ s : _root_.Arm64.State,
      AtomSep.Effects.condBrTaken? insn (MachineRegs.ofState s) = some (takenFn s))
    (_hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hOpsWp : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
        ∃ₛ pushed : List Val,
          ⌜pushed.length = ops.length ∧ envGet (pushed ++ env) condVar = .bool (takenFn s)⌝ ∗
          k (pushed ++ env))
    (hThen : checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
      (LocMap.shift st.locMap ops.length) st (pc + offset) thenBlk thenArgs = true)
    (hElse : checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
      (LocMap.shift st.locMap ops.length) st (pc + 4#64) elseBlk elseArgs = true) :
    Arm64TermSimOkOpt useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId pc insn st ops (.condBr condVar thenBlk thenArgs elseBlk elseArgs) := by
  simp only [checkBranchTarget] at hThen hElse
  cases hTmb : mcfg.blocks[thenBlk]? with
  | none => rw [hTmb] at hThen; simp at hThen
  | some thenMb =>
    cases hEmb : mcfg.blocks[elseBlk]? with
    | none => rw [hEmb] at hElse; simp at hElse
    | some elseMb =>
      rw [hTmb] at hThen; rw [hEmb] at hElse
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hThen hElse
      rcases hThen with ⟨⟨⟨⟨hTAddr, hTSp⟩, hTSaved⟩, hTRet⟩, hTArgs⟩
      rcases hElse with ⟨⟨⟨⟨hEAddr, hESp⟩, hESaved⟩, hERet⟩, hEArgs⟩
      have hTSavedEq := arm64SavedMapEq_sound hTSaved
      have hTRetEq := savedLocState_beq_sound hTRet
      have hESavedEq := arm64SavedMapEq_sound hESaved
      have hERetEq := savedLocState_beq_sound hERet
      intro envCtx cfg fs post tailPost onExit jump cont env tr s hJump _
      let s' := arm64ApplyRegs (MachineRegs.ofState s) s
      have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l :=
        arm64ApplyRegs_ofState_readLoc s
      have hSpEq : s'.sp = s.sp := arm64ApplyRegs_ofState_sp s
      have hTlsEq : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr _ s
      have hPresEq := preservedMap_interp_congr (useTpidr := useTpidr) (fs := fs.withSpOffset st.spOffset)
        (pm := st.savedMap) hReadEq
      have hRetEq' := retAddrRes_congr (useTpidr := useTpidr) (cc := cc) (fs := fs.withSpOffset st.spOffset)
        (rs := st.retState) hReadEq
      refine elim_stepRel4 fun hMatch hSp hTls => ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (hOpsWp envCtx cfg fs.ab onExit env s _ hMatch)))))))) ?_
      simp only [sepExists_sepConj_right]; apply sepExists_elim; intro pushed
      refine Entails.trans
        (Q := ⌜pushed.length = ops.length ∧ envGet (pushed ++ env) condVar = .bool (takenFn s)⌝ ∗
          (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
            wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
              (.condBr condVar thenBlk thenArgs elseBlk elseArgs) (pushed ++ env)))
        (Entails.of_eq (by sep_perm))
        (pure_sepConj_elim_left fun ⟨hPushLen, hCondVal⟩ => ?_)
      refine condBr_step_bind (heval s) (htaken s) ?_
      have hMatchShift : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          (LocMap.shift st.locMap ops.length) (pushed ++ env) s' := by
        rw [← hPushLen]
        intro l v hl; rw [hReadEq]
        exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          st.locMap env pushed s hMatch l v hl
      simp only [wpTerm, v4_sepConj, hCondVal, Val.asBool]
      cases htk : takenFn s with
      | true =>
        simp only [ite_true]
        rw [← hTAddr]
        refine Entails.trans ?_ (hJump thenBlk (envGetList (pushed ++ env) thenArgs) thenMb
          (tr ++ [.pc pc, .branch true]) s' (by simp [termTargets]) hTmb)
        refine Entails.trans
          (Q := arm64V4Arch.emitLeak lm (LeakEvent.branch blkId true) ∗
            (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
              (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .branch true]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
              jump thenBlk (envGetList (pushed ++ env) thenArgs)))
          (Entails.of_eq (by sep_perm))
          (Entails.trans (sepConj_elim_right _ _) (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
        rw [← hTSavedEq, ← hTRetEq, ← hTSp, ← hPresEq, ← hRetEq']
        exact stepRel_intro (checkTargetArgs_sound hMatchShift hTArgs)
          (by rw [hSpEq, hSp]) (by rw [hTlsEq, hTls])
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [← hEAddr]
        refine Entails.trans ?_ (hJump elseBlk (envGetList (pushed ++ env) elseArgs) elseMb
          (tr ++ [.pc pc, .branch false]) s' (by simp [termTargets]) hEmb)
        refine Entails.trans
          (Q := arm64V4Arch.emitLeak lm (LeakEvent.branch blkId false) ∗
            (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
              (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .branch false]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
              jump elseBlk (envGetList (pushed ++ env) elseArgs)))
          (Entails.of_eq (by sep_perm))
          (Entails.trans (sepConj_elim_right _ _) (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
        rw [← hESavedEq, ← hERetEq, ← hESp, ← hPresEq, ← hRetEq']
        exact stepRel_intro (checkTargetArgs_sound hMatchShift hEArgs)
          (by rw [hSpEq, hSp]) (by rw [hTlsEq, hTls])

theorem checkArm64Term_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
      pc insn st ops term = true)
    (hNoTp : useTpidr = false → insnUsesTpidr insn = false) :
    Arm64TermSimOkOpt useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId pc insn st ops term := by
  cases term with
  | unreachable =>
    cases ops with
    | nil =>
      intro envCtx cfg fs post tailPost onExit jump cont env tr s _ _
      simp only [wpOps]
      refine Entails.trans
        (Q := (arm64ModeCtx lm ∗ arm64DecodedAt pc insn) ∗
          (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
            L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset st.spOffset)
              st.locMap st.savedMap st.retState env tr s ∗
            wpTerm arm64V4Arch lm envCtx blkId jump post tailPost .unreachable env))
        (Entails.of_eq (by sep_perm))
        (Entails.trans (sepConj_elim_right _ _) ?_)
      exact sim_unreachable (arm64L0MachineOpt useTpidr) lm ctx envCtx cfg cc (fs.withSpOffset st.spOffset)
        blkId jump post tailPost st.locMap st.savedMap st.retState env tr s _
    | cons op rest =>
      cases insn with
      | system isHvc imm =>
        cases isHvc with
        | true => simp [checkArm64Term] at hChk
        | false =>
          by_cases himm : imm = 0#16
          · subst himm
            cases useTpidr with
            | false => simp [insnUsesTpidr] at hNoTp
            | true =>
              simp only [checkArm64Term] at hChk
              exact checkArm64SvcExitingTerm_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
                blkId pc (.system false 0#16) st (op :: rest) .unreachable hChk
          · simp [checkArm64Term, himm] at hChk
      | _ => simp [checkArm64Term] at hChk
  | br tgt argVars =>
    cases ops with
    | cons _ _ => simp [checkArm64Term] at hChk
    | nil =>
      cases insn with
      | b offset =>
        simp only [checkArm64Term, checkBranchTarget] at hChk
        cases hmb : mcfg.blocks[tgt]? with
        | none => rw [hmb] at hChk; simp at hChk
        | some tgtMb =>
          rw [hmb] at hChk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
          rcases hChk with ⟨⟨⟨⟨hAddr, hSpOff⟩, hSaved⟩, hRetSt⟩, hArgs⟩
          have hSavedEq := arm64SavedMapEq_sound hSaved
          have hRetEq := savedLocState_beq_sound hRetSt
          intro envCtx cfg fs post tailPost onExit jump cont env tr s hJump _
          let s' := arm64ApplyRegs (MachineRegs.ofState s) s
          have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l :=
            arm64ApplyRegs_ofState_readLoc s
          simp only [wpOps, wpTerm]
          refine elim_stepRel4 fun hMatch hSp hTls => ?_
          refine pure_step_bind (nextPc := pc + offset) (rb' := MachineRegs.ofState s)
            rfl rfl (fun _ => rfl) ?_
          rw [← hAddr]
          refine Entails.trans ?_ (hJump tgt (envGetList env argVars) tgtMb (tr ++ [.pc pc]) s'
            (by simp [termTargets]) hmb)
          refine Entails.trans
            (Q := l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
              (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
              jump tgt (envGetList env argVars))
            (Entails.of_eq (by sep_perm))
            (sepConj_mono_right _ (sepConj_mono_left _ ?_))
          have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
              st.locMap env s' := fun l v hl => by rw [hReadEq]; exact hMatch l v hl
          rw [← hSavedEq, ← hRetEq, ← hSpOff,
            ← preservedMap_interp_congr (useTpidr := useTpidr) hReadEq,
            ← retAddrRes_congr (useTpidr := useTpidr) hReadEq]
          exact stepRel_intro (checkTargetArgs_sound hMatch' hArgs)
            (by rw [arm64ApplyRegs_ofState_sp, hSp]) (by rw [arm64ApplyRegs_tpidr, hTls])
      | _ => simp [checkArm64Term] at hChk
  | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
    cases insn with
    | bCond cond offset =>
      simp only [checkArm64Term] at hChk
      cases hc : arm64CondOps cond st.locMap with
      | none => rw [hc] at hChk; simp at hChk
      | some p =>
        rcases p with ⟨expOps, expCondVar⟩
        rw [hc] at hChk
        simp only [Bool.and_eq_true, beq_iff_eq] at hChk
        rcases hChk with ⟨⟨⟨hOpsEq, hVarEq⟩, hThen⟩, hElse⟩
        have hOps := arm64CtrlOpsEq_sound hOpsEq
        subst hOps; subst hVarEq
        exact arm64_condBr_term_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
          blkId pc offset (.bCond cond offset) st ops condVar
          thenBlk thenArgs elseBlk elseArgs
          (fun s => AsmCore.ConditionHolds cond s.pstate)
          (fun _ => rfl) (fun _ => rfl)
          (fun st' => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st')
          (fun envCtx cfg ab onExit env s k hMatch =>
            arm64CondOps_wp lm envCtx cfg ab onExit cond st.locMap ops condVar env s k
              hMatch hc)
          hThen hElse
    | cbz w isNonZero rt offset =>
      simp only [checkArm64Term] at hChk
      cases hc : arm64CbzOps w isNonZero rt st.locMap with
      | none => rw [hc] at hChk; simp at hChk
      | some p =>
        rcases p with ⟨expOps, expCondVar⟩
        rw [hc] at hChk
        simp only [Bool.and_eq_true, beq_iff_eq] at hChk
        rcases hChk with ⟨⟨⟨hOpsEq, hVarEq⟩, hThen⟩, hElse⟩
        have hOps := arm64CtrlOpsEq_sound hOpsEq
        subst hOps; subst hVarEq
        exact arm64_condBr_term_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
          blkId pc offset (.cbz w isNonZero rt offset) st ops condVar
          thenBlk thenArgs elseBlk elseArgs
          (fun s =>
            let val := (MachineRegs.ofState s).readReg w rt
            if isNonZero then (val == 0#64) != true else val == 0#64)
          (fun _ => rfl) (fun _ => rfl)
          (fun st' => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st')
          (fun envCtx cfg ab onExit env s k hMatch =>
            arm64CbzOps_wp lm envCtx cfg ab onExit w isNonZero rt st.locMap ops condVar
              env s k hMatch hc)
          hThen hElse
    | tbz w isNonZero rt bitPos offset =>
      simp only [checkArm64Term] at hChk
      cases hc : arm64TbzOps isNonZero rt bitPos st.locMap with
      | none => rw [hc] at hChk; simp at hChk
      | some p =>
        rcases p with ⟨expOps, expCondVar⟩
        rw [hc] at hChk
        simp only [Bool.and_eq_true, beq_iff_eq] at hChk
        rcases hChk with ⟨⟨⟨hOpsEq, hVarEq⟩, hThen⟩, hElse⟩
        have hOps := arm64CtrlOpsEq_sound hOpsEq
        subst hOps; subst hVarEq
        exact arm64_condBr_term_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
          blkId pc offset (.tbz w isNonZero rt bitPos offset) st ops condVar
          thenBlk thenArgs elseBlk elseArgs
          (fun s => ((MachineRegs.ofState s).readReg64 rt).getLsbD bitPos == isNonZero)
          (fun _ => rfl) (fun _ => rfl)
          (fun st' => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st')
          (fun envCtx cfg ab onExit env s k hMatch =>
            arm64TbzOps_wp lm envCtx cfg ab onExit isNonZero rt bitPos st.locMap ops condVar
              env s k hMatch hc)
          hThen hElse
    | _ => simp [checkArm64Term] at hChk
  | ret retVars =>
    cases ops with
    | cons _ _ => simp [checkArm64Term] at hChk
    | nil =>
      cases insn with
      | ret rn =>
        cases rn with
        | sp | xzr => simp [checkArm64Term] at hChk
        | gpr idx =>
          simp only [checkArm64Term, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
            decide_eq_true_eq] at hChk
          rcases hChk with ⟨⟨⟨⟨⟨hNoSlot, hIdx⟩, hSp0⟩, hRetInReg⟩, hSavedAll⟩, hRets⟩
          subst hIdx
          have hRetEq := savedLocState_beq_sound hRetInReg
          have hSavedEq := arm64SavedMapEq_sound hSavedAll
          intro envCtx cfg fs post tailPost onExit jump cont env tr s _ hExit
          let s' := arm64ApplyRegs (MachineRegs.ofState s) s
          have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l :=
            arm64ApplyRegs_ofState_readLoc s
          simp only [wpOps, wpTerm]
          refine elim_stepRel4 fun hMatch hSp hTls => ?_
          rw [hRetEq, hSavedEq]
          simp only [retAddrRes, v4_pure, l0_lrLoc, l0_readLoc, hNoSlot, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans
            (Q := ⌜Arm64Loc.readLoc s Arm64Loc.x30 = Val.int W.w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
              (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.ret (.gpr 30#5)) ∗
                arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset)
                  (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
                post (envGetList env retVars)))
            (Entails.of_eq (by sep_perm))
            (pure_sepConj_elim_left fun hLr => ?_)
          have hLr64 : (MachineRegs.ofState s).readReg64 (.gpr 30#5) = fs.retAddr := by
            have h30 : Arm64Loc.readLoc s Arm64Loc.x30 =
                .int .w64 ((MachineRegs.ofState s).readReg64 (.gpr 30#5)) :=
              readReg64_of_readLoc_gpr s (.gpr 30#5) Arm64Loc.x30 rfl
            rw [h30] at hLr; injection hLr
          have hSpEntry : s'.sp = (if cc.callerReturnSlot then fs.entrySp + 8#64 else fs.entrySp) := by
            simp only [hNoSlot, Bool.false_eq_true, ite_false, s', arm64ApplyRegs_ofState_sp, hSp]
            exact FrameState.currentSp_zero (fs.withSpOffset st.spOffset) hSp0
          have hRetsMap : cc.retLocs.map (Arm64Loc.readLoc s') = envGetList env retVars := by
            have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                st.locMap env s' := fun l v hl => by rw [hReadEq]; exact hMatch l v hl
            exact checkLocsVars_sound hMatch' hRets
          refine pure_step_bind (nextPc := fs.retAddr) (rb' := MachineRegs.ofState s)
            (by rw [← hLr64]; rfl) rfl
            (fun st' => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st') ?_
          refine Entails.trans ?_ (L0Machine.wpAtEff_refl (arm64L0MachineOpt useTpidr))
          refine Entails.trans ?_ (hExit fs.retAddr)
          refine Entails.trans ?_ (by simp only [L1ExitRel, v4_sepOr]; exact sepOr_intro_left _ _)
          refine Entails.trans ?_ (l1RetRel_intro (arm64L0MachineOpt useTpidr) lm cfg cc fs post fs.retAddr
            s' (envGetList env retVars) (tr ++ [.pc pc]) rfl hRetsMap hSpEntry
            (by simp only [l0_readTls, v4_tlsBase, s', arm64ApplyRegs_tpidr, hTls]))
          simp only [retAddrRes, v4_sepConj, v4_pure, l0_stateOwn, l0_spLoc, l0_lrLoc, l0_readLoc,
            hNoSlot, Bool.false_eq_true, ↓reduceIte]
          have hPresFs : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset)
              (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s =
              PreservedMap.interp (arm64L0MachineOpt useTpidr) fs
                (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s' := by
            rw [← preservedMap_interp_congr (useTpidr := useTpidr) hReadEq]
            exact preservedMap_interp_allInReg_withSpOffset fs st.spOffset cc s'
          rw [hPresFs]
          refine Entails.trans
            (Q := l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
              (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs
                  (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s' ∗
                post (envGetList env retVars)))
            (Entails.of_eq (by sep_perm))
            (Entails.trans (sepConj_elim_right _ _)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
          exact pure_sepConj_intro_left ((hReadEq _).trans hLr) Entails.rfl
      | _ => simp [checkArm64Term] at hChk
  | switch _ _ _ | tailCall _ _ _ | tailCallInd _ _ _ =>
    simp [checkArm64Term] at hChk

theorem checkArm64Term_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
      pc insn st ops term = true) :
    Arm64TermSimOk lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId pc insn st ops term :=
  checkArm64Term_soundOpt true lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
    blkId pc insn st ops term hChk (fun h => by cases h)

/-! ## 4. `SVC #0` Whitelisted Syscall Instruction Rules -/

/-- Decidable checker for a single exiting `SVC #0` instruction (`[.syscall nrVar sysArgs]`)
    when the syscall number is known to be an exiting whitelisted syscall. -/
@[expose] def checkArm64SvcExitingInsn (insn : Instr) (st : Arm64StepState) (ops : List Op) : Bool :=
  match insn, ops with
  | .system false 0#16, [.syscall nrVar sysArgs] =>
      checkArm64SvcRegs st.locMap nrVar sysArgs
  | _, _ => false

theorem checkArm64SvcExitingInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op)
    (hChk : checkArm64SvcExitingInsn insn st ops = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) (Q : BitVec 64 → AtomSep.SepProp)
    (hExiting : ∃ sc : SyscallId,
      arm64SyscallContract.whitelist (MachineRegs.ofState s).x8 = some sc ∧
      sc.isExiting = true) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    arm64L0Machine.wpAtEff onExit pc Q := by
  cases insn with
  | system isHvc imm =>
    cases isHvc with
    | true => simp [checkArm64SvcExitingInsn] at hChk
    | false =>
      by_cases himm : imm = 0#16
      · subst himm
        cases ops with
        | nil => simp [checkArm64SvcExitingInsn] at hChk
        | cons op rest =>
          cases rest with
          | cons _ _ => simp [checkArm64SvcExitingInsn] at hChk
          | nil =>
            cases op with
            | syscall nrVar sysArgs =>
              simp only [checkArm64SvcExitingInsn] at hChk
              rcases hExiting with ⟨sc, hWl, hExit⟩
              simp only [wpOps, wpOp, v4_sepConj]
              refine elim_stepRel4 (useTpidr := true) fun hMatch _ hTls => ?_
              simp only [arm64L0MachineOpt_true, arm64StateOwnOpt_true']
              have hRegs := checkArm64SvcRegs_sound hMatch hChk
              have hWl' : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some sc := by
                rw [← hRegs.1]; exact hWl
              refine Entails.trans ?_ (arm64_step_svc_exiting_wp lm (tr := tr) (k := fun r => k (r :: env))
                (Q := Q) hWl' hExit hTls hRegs)
              refine Entails.trans
                (Q := (arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwn s ∗
                    arm64L0Machine.leakRes lm tr ∗
                    arm64V4Arch.wpSyscall lm cfg onExit (envGet env nrVar).as64
                      (envGetList env sysArgs) (fun r => k (r :: env))) ∗
                  (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    arm64V4Arch.emitLeak lm
                      (LeakEvent.syscallObs (envGet env nrVar).as64
                        ((envGetList env sysArgs).map Val.as64))))
                (Entails.of_eq (by sep_perm)) (sepConj_elim_left _ _)
            | _ => simp [checkArm64SvcExitingInsn] at hChk
      · simp [checkArm64SvcExitingInsn, himm] at hChk
  | _ => simp [checkArm64SvcExitingInsn] at hChk

/-- Decidable checker for a non-exiting whitelisted Linux `SVC #0` instruction
    (`[.syscall nrVar sysArgs]`), updating `x0` to var `0` while verifying `x0` is disjoint
    from in-register callee-saved locations and the live return-address register. -/
@[expose] def checkArm64SvcNoExitInsn (cc : CallConv Arm64Loc) (insn : Instr)
    (st st' : Arm64StepState) (ops : List Op) : Bool :=
  match insn, ops with
  | .system false 0#16, [.syscall nrVar sysArgs] =>
      checkArm64SvcRegs st.locMap nrVar sysArgs &&
      @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap [Arm64Loc.x0] &&
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [Arm64Loc.x0] &&
      decide (st'.spOffset = st.spOffset) &&
      arm64SavedMapEq st'.savedMap st.savedMap &&
      SavedLocState.beq st'.retState st.retState &&
      arm64LocMapEq st'.locMap
        (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0)
  | _, _ => false

theorem checkArm64SvcNoExitInsn_sound_onExit (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64SvcNoExitInsn cc insn st st' ops = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') := by
  cases insn with
  | system isHvc imm =>
    cases isHvc with
    | true => simp [checkArm64SvcNoExitInsn] at hChk
    | false =>
      by_cases himm : imm = 0#16
      · subst himm
        cases ops with
        | nil => simp [checkArm64SvcNoExitInsn] at hChk
        | cons op rest =>
          cases rest with
          | cons _ _ => simp [checkArm64SvcNoExitInsn] at hChk
          | nil =>
            cases op with
            | syscall nrVar sysArgs =>
              simp only [checkArm64SvcNoExitInsn, Bool.and_eq_true, decide_eq_true_eq] at hChk
              rcases hChk with ⟨⟨⟨⟨⟨⟨hRegsChk, hDisjSaved⟩, hDisjRet⟩, hSpEq⟩, hSavedEq⟩, hRetEq⟩, hLocEq⟩
              have hSaved := arm64SavedMapEq_sound hSavedEq
              have hRet := savedLocState_beq_sound hRetEq
              have hLoc := arm64LocMapEq_sound hLocEq
              simp only [wpOps, wpOp, v4_sepConj]
              refine elim_stepRel4 (useTpidr := true) fun hMatch hSp hTls => ?_
              simp only [arm64L0MachineOpt_true, arm64StateOwnOpt_true']
              have hRegs := checkArm64SvcRegs_sound hMatch hRegsChk
              have hStep := arm64_step_svc_noExit_wp lm (cfg := cfg) (onExit := onExit)
                (pc := pc) (s := s) (tr := tr) (k := fun r => k (r :: env)) hTls hRegs
              let R :=
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s
              have hFrame := L0Machine.wpAtEffAt_frame arm64L0Machine R hStep
              simp only [v4_sepConj] at hFrame
              refine L0Machine.wpAtEffAt_conseq arm64L0Machine ?_ hFrame ?_
              · refine Entails.trans
                  (Q := (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗
                      arm64V4Arch.emitLeak lm
                        (LeakEvent.syscallObs (envGet env nrVar).as64
                          ((envGetList env sysArgs).map Val.as64))) ∗
                    ((arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwn s ∗
                      arm64L0Machine.leakRes lm tr ∗
                      arm64V4Arch.wpSyscall lm cfg onExit (envGet env nrVar).as64
                        (envGetList env sysArgs) (fun r => k (r :: env))) ∗ R))
                  (Entails.of_eq (by dsimp only [R]; sep_perm)) (sepConj_elim_right _ _)
              · rw [sepExists_sepConj_left]; apply sepExists_elim; intro r
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
                let s' := arm64ApplyRegs { MachineRegs.ofState s with x0 := r } s
                have hReadEq : ∀ l, Arm64Loc.readLoc s' l =
                    Arm64Loc.readLoc (Arm64Loc.writeLoc s Arm64Loc.x0 (.int .w64 r)) l := by
                  intro l
                  have hrb : ({ MachineRegs.ofState s with x0 := r } : MachineRegs) =
                      MachineRegs.ofState (s.writeReg64 (.gpr 0#5) r) := by
                    rw [MachineRegs.ofState_writeReg64]; rfl
                  rw [arm64ApplyRegs_readLoc, hrb, Arm64Loc.readMachineRegs_ofState]; rfl
                have hSpS' : s'.sp = (fs.withSpOffset st'.spOffset).currentSp := by
                  have h := hReadEq .sp
                  rw [Arm64Loc.readLoc_writeLoc_other s (fun h => by cases h)] at h
                  simp only [Arm64Loc.readLoc] at h; injection h with _ hsp'
                  rw [hsp', hSp, hSpEq]
                have hMatchS' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    st'.locMap (.int .w64 r :: env) s' := by
                  rw [hLoc]
                  intro l v hl; rw [hReadEq]
                  exact LocMap.envMatches_push_write arm64L0Machine hMatch Arm64Loc.x0 (.int .w64 r) rfl l v hl
                have hPresS' : PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s =
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st'.spOffset) st'.savedMap s' := by
                  rw [hSpEq, hSaved]
                  have hC : PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s' =
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap
                        (Arm64Loc.writeLoc s Arm64Loc.x0 (.int .w64 r)) :=
                    preservedMap_interp_congr (useTpidr := true) hReadEq
                  rw [hC]
                  have hNotIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap Arm64Loc.x0 = false := by
                    simp only [PreservedMap.disjointInReg, List.all_cons, List.all_nil, Bool.and_true,
                      Bool.not_eq_true'] at hDisjSaved
                    exact hDisjSaved
                  exact (PreservedMap.interp_writeLoc_eq arm64L0Machine (fs.withSpOffset st.spOffset)
                    st.savedMap s Arm64Loc.x0 (.int .w64 r) hNotIn).symm
                have hRetS' : retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s =
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st'.spOffset) st'.retState s' := by
                  rw [hSpEq, hRet]
                  have hC : retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s' =
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState
                        (Arm64Loc.writeLoc s Arm64Loc.x0 (.int .w64 r)) :=
                    retAddrRes_congr (useTpidr := true) hReadEq
                  rw [hC]
                  exact (retAddrRes_writeLoc_eq arm64L0Machine cc (fs.withSpOffset st.spOffset)
                    st.retState s Arm64Loc.x0 (.int .w64 r) hDisjRet).symm
                refine exists_intro' s' (exists_intro' (.int .w64 r :: env) (exists_intro' tr' ?_))
                refine Entails.trans
                  (Q := (arm64StateOwn s' ∗ arm64L0Machine.leakRes lm tr' ∗
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                    k (.int .w64 r :: env))
                  (Entails.of_eq (by dsimp only [s', R]; sep_perm))
                  (sepConj_mono_left _ ?_)
                rw [hPresS', hRetS']
                exact stepRel_intro (useTpidr := true) hMatchS' hSpS' (by rw [arm64ApplyRegs_tpidr, hTls])
            | _ => simp [checkArm64SvcNoExitInsn] at hChk
      · simp [checkArm64SvcNoExitInsn, himm] at hChk
  | _ => simp [checkArm64SvcNoExitInsn] at hChk

theorem checkArm64SvcNoExitInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64SvcNoExitInsn cc insn st st' ops = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab (fun _ _ => False) ops env k) ⊢
    arm64L0Machine.wpAtEffAt (fun _ _ => False) pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') :=
  checkArm64SvcNoExitInsn_sound_onExit lm ctx cc pc insn st st' ops hChk
    envCtx cfg fs (fun _ _ => False) env tr s k

/-! ## 5. Inter-Procedural Direct/Indirect Call (`BL`, `BLR`) & Tail-Call (`B`, `BR`) Rules -/

/-- True iff `l` is guaranteed preserved across a call under `calleeCc` (either `sp` or a
    non-`x30` callee-saved location of `calleeCc`). -/
@[expose] def arm64CallSurvivingLoc (calleeCc : CallConv Arm64Loc) (l : Arm64Loc) : Bool :=
  arm64LocEq l Arm64Loc.sp ||
    (!arm64LocEq l Arm64Loc.x30 &&
      calleeCc.preservedLocs.any fun pl => arm64LocEq pl l)

/-- Post-call `LocMap`: keep only locations preserved across `calleeCc` and bind `calleeCc.retLocs`. -/
@[expose] def arm64CallNextLocMap (locMap : LocMap Arm64Loc)
    (calleeCc : CallConv Arm64Loc) : LocMap Arm64Loc :=
  let kept := locMap.filter fun p => arm64CallSurvivingLoc calleeCc p.1
  @LocMap.pushLocs Arm64Loc arm64LocDecEq kept calleeCc.retLocs

/-- True iff every in-register entry in `savedMap` is preserved across `calleeCc` (and not `x30`). -/
@[expose] def arm64SavedPreservedAcrossCall
    (savedMap : PreservedMap Arm64Loc) (calleeCc : CallConv Arm64Loc) : Bool :=
  savedMap.all fun (l, st) =>
    match st with
    | .spilled _ _ => true
    | .inReg =>
        !arm64LocEq l Arm64Loc.x30 &&
        calleeCc.preservedLocs.any fun pl => arm64LocEq pl l

/-- True iff every non-SP location in `callerCc.preservedLocs` is also in `calleeCc.preservedLocs`. -/
@[expose] def arm64PreservedSubset (callerCc calleeCc : CallConv Arm64Loc) : Bool :=
  callerCc.preservedLocs.all fun l =>
    arm64LocEq l Arm64Loc.sp || calleeCc.preservedLocs.any fun pl => arm64LocEq pl l

/-- Shared post-decode call checks for `BL` and `BLR`. -/
@[expose] def checkArm64CallCommon (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (ccId : CallConvId) (argVars : List VarId) (st st' : Arm64StepState) : Bool :=
  match ccTable.lookup ccId with
  | none => false
  | some calleeCc =>
      !calleeCc.callerReturnSlot &&
      decide (0 < calleeCc.stackAlign ∧ (2 ^ 64) % calleeCc.stackAlign = 0) &&
      decide (st.spOffset % (calleeCc.stackAlign : Int) = 0) &&
      !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
      checkLocsVars st.locMap calleeCc.argLocs argVars &&
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [Arm64Loc.x30] &&
      arm64SavedPreservedAcrossCall st.savedMap calleeCc &&
      decide (st'.spOffset = st.spOffset) &&
      arm64SavedMapEq st'.savedMap st.savedMap &&
      SavedLocState.beq st'.retState st.retState &&
      arm64LocMapEq st'.locMap (arm64CallNextLocMap st.locMap calleeCc)

/-- Decidable checker for `BL offset` → `[.call sym ccId argVars]` and
    `BLR rn` → `[.callInd fnPtrVar ccId argVars]`. -/
@[expose] def checkArm64CallInsn (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (ops : List Op) : Bool :=
  match insn, ops with
  | .bl _, [.call _ ccId argVars] =>
      checkArm64CallCommon ccTable cc ccId argVars st st'
  | .blr rn, [.callInd fnPtrVar ccId argVars] =>
      match arm64GprLoc? rn with
      | none => false
      | some fnLoc =>
          (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
          checkArm64CallCommon ccTable cc ccId argVars st st'
  | _, _ => false

private theorem locMap_lookup_filter_key (m : LocMap Arm64Loc) (P : Arm64Loc → Bool)
    (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (m.filter fun p => P p.1) l =
      if P l then @LocMap.lookup Arm64Loc arm64LocDecEq m l else none := by
  induction m with
  | nil => simp [LocMap.lookup]
  | cons p rest ih =>
    rcases p with ⟨l', v'⟩
    cases hp : P l' with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, ih, LocMap.lookup]
      by_cases heq : l' = l
      · subst heq; simp [hp]
      · simp [heq]
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, LocMap.lookup]
      by_cases heq : l' = l
      · subst heq; simp [hp]
      · simp [heq, ih]

private theorem envMatches_pushLocsAux_live {locs : List Arm64Loc} {acc : LocMap Arm64Loc}
    {env : List Val} {s : _root_.Arm64.State}
    (hAcc : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc acc env s) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.pushLocsAux Arm64Loc arm64LocDecEq locs acc)
      ((locs.map (Arm64Loc.readLoc s)).reverse ++ env) s := by
  induction locs generalizing acc env with
  | nil => simpa [LocMap.pushLocsAux] using hAcc
  | cons l rest ih =>
    simp only [LocMap.pushLocsAux, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (@LocMap.envMatches_bind_live _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      acc env s hAcc l)

private theorem readLoc_writeReg64_lr (s : _root_.Arm64.State) (retAddr : BitVec 64)
    (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 Reg.lr retAddr) s) l =
      Arm64Loc.readLoc (Arm64Loc.writeLoc s Arm64Loc.x30 (.int .w64 retAddr)) l := by
  rw [arm64ApplyRegs_readLoc, ← MachineRegs.ofState_writeReg64, Arm64Loc.readMachineRegs_ofState]
  rfl

private theorem preservedMap_interp_across_call {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {calleeCc : CallConv Arm64Loc}
    {s s1 sRet : _root_.Arm64.State}
    (hAcross : arm64SavedPreservedAcrossCall pm calleeCc = true)
    (hS1 : ∀ l, l ≠ Arm64Loc.x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l)
    (hSRet : ∀ l ∈ calleeCc.preservedLocs, l ≠ Arm64Loc.sp →
      Arm64Loc.readLoc sRet l = Arm64Loc.readLoc s1 l)
    (hSpRet : Arm64Loc.readLoc sRet .sp = Arm64Loc.readLoc s .sp) :
    PreservedMap.interp arm64L0Machine fs pm s =
      PreservedMap.interp arm64L0Machine fs pm sRet := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨l, st⟩
    simp only [arm64SavedPreservedAcrossCall, List.all_cons, Bool.and_eq_true] at hAcross
    rcases hAcross with ⟨hp, hrest⟩
    simp only [PreservedMap.interp]
    rw [ih hrest]
    cases st with
    | spilled _ _ => rfl
    | inReg =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hp
      rcases hp with ⟨hne30, pl, hplMem, hplEq⟩
      have hEqPl : pl = l := arm64LocEq_sound hplEq; subst hEqPl
      have hplNe30 : pl ≠ Arm64Loc.x30 := fun h => by subst h; simp [arm64LocEq] at hne30
      have hRead : Arm64Loc.readLoc sRet pl = Arm64Loc.readLoc s pl := by
        by_cases hsp : pl = Arm64Loc.sp
        · subst hsp; exact hSpRet
        · rw [hSRet pl hplMem hsp, hS1 pl hplNe30]
      simp [PreservedMap.entryRes, l0_readLoc_t, hRead]

/-- Shared soundness core for `BL` and `BLR`. -/
private theorem arm64_call_core_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (ccTable : CallConvTable Arm64Loc) (cc calleeCc : CallConv Arm64Loc)
    (ccId : CallConvId) (argVars : List VarId) (pc targetPc : BitVec 64) (insn : Instr)
    (st st' : Arm64StepState) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) (spec : V4CallSpec AtomSep.SepProp)
    (hCc : ccTable.lookup ccId = some calleeCc)
    (hCommon : checkArm64CallCommon ccTable cc ccId argVars st st' = true)
    (hEntrySpAlign : fs.entrySp.toNat % calleeCc.stackAlign = 0)
    (heval : AtomSep.evalPureInstr? pc insn (MachineRegs.ofState s) =
      some (targetPc, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit)
    (hCallee : ∀ (calleeFs : FrameState Arm64Loc) (argVals : List Val)
        (tr1 : List (AsmCore.Effect RegWidth)) (s1 : _root_.Arm64.State),
      (l1Ctx arm64L0Machine lm ctx ∗
        L1EntryRel arm64L0Machine lm cfg calleeCc calleeFs argVals tr1 s1 ∗
        spec.pre argVals) ⊢
      arm64L0Machine.wpAtEff onExit targetPc
        (L1RetRel arm64L0Machine lm cfg calleeCc calleeFs (spec.post argVals))) :
    let argVals := envGetList env argVars
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      spec.pre argVals ∗
      (∀ₛ retVals : List Val, spec.post argVals retVals -∗ k (retVals.reverse ++ env))) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') := by
  dsimp only
  simp only [checkArm64CallCommon, hCc, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hCommon
  rcases hCommon with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoSlot, ⟨hAlignPos, hAlignDvd⟩⟩, hSpMod⟩, hNoX30⟩, hArgs⟩,
    hRetDisj⟩, hSavedAcross⟩, hSpOffEq⟩, hSavedEq⟩, hRetStEq⟩, hLocMapEq⟩
  have hSaved := arm64SavedMapEq_sound hSavedEq
  have hRetSt := savedLocState_beq_sound hRetStEq
  have hLocMap := arm64LocMapEq_sound hLocMapEq
  let s1 := arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) s
  have hS1Read : ∀ l, Arm64Loc.readLoc s1 l =
      Arm64Loc.readLoc (Arm64Loc.writeLoc s Arm64Loc.x30 (.int .w64 (pc + 4#64))) l :=
    readLoc_writeReg64_lr s (pc + 4#64)
  have hS1Other : ∀ l, l ≠ Arm64Loc.x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l := by
    intro l hne; rw [hS1Read, Arm64Loc.readLoc_writeLoc_other s hne.symm]
  have hS1Sp : s1.sp = s.sp := by
    have h := hS1Other .sp (fun h => by cases h)
    simp only [Arm64Loc.readLoc] at h; injection h
  have hS1X30 : Arm64Loc.readLoc s1 Arm64Loc.x30 = .int .w64 (pc + 4#64) := by
    rw [hS1Read, Arm64Loc.readLoc_writeLoc_same s Arm64Loc.x30 _ rfl]
  refine elim_stepRel4 (useTpidr := true) fun hMatch hSp hTls => ?_
  let argVals := envGetList env argVars
  let calleeFs : FrameState Arm64Loc :=
    { entrySp := (fs.withSpOffset st.spOffset).currentSp
      spOffset := 0
      ab := fs.ab
      retAddr := pc + 4#64
      savedPreserved := Arm64Loc.readLoc s1 }
  let Frame :=
    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
    (∀ₛ retVals : List Val, spec.post argVals retVals -∗ k (retVals.reverse ++ env))
  refine pure_step_bind (useTpidr := true) heval hpure hdit ?_
  simp only [arm64L0MachineOpt_true, arm64StateOwnOpt_true']
  have hCalleeArgs : calleeCc.argLocs.map (Arm64Loc.readLoc s1) = argVals := by
    have hEqList : calleeCc.argLocs.map (Arm64Loc.readLoc s1) =
        calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
      apply List.map_congr_left
      intro l hl
      apply hS1Other
      intro h30; subst h30
      rw [List.any_eq_false] at hNoX30
      have := hNoX30 Arm64Loc.x30 hl; simp [arm64LocEq] at this
    rw [hEqList]
    exact checkLocsVars_sound hMatch hArgs
  have hCalleeAlign : calleeFs.entrySp.toNat % calleeCc.stackAlign = 0 :=
    spAlign_add_offset hAlignPos hAlignDvd hEntrySpAlign hSpMod
  have hEntry : (arm64StateOwn s1 ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc])) ⊢
      L1EntryRel arm64L0Machine lm cfg calleeCc calleeFs argVals (tr ++ [.pc pc]) s1 := by
    simp only [L1EntryRel, retAddrRes, v4_sepConj, v4_pure, l0_readLoc_t, l0_readSp_t, l0_readTls_t,
      l0_stateOwn_t, l0_lrLoc_t, l0_spLoc_t, v4_tlsBase, hNoSlot, Bool.false_eq_true, ↓reduceIte]
    refine pure_sepConj_intro_left ⟨hCalleeArgs, fun _ _ _ => rfl, ?_, rfl, ?_, hCalleeAlign⟩ ?_
    · rw [hS1Sp, hSp]
    · rw [arm64ApplyRegs_tpidr, hTls]
    · exact sepConj_mono_right _ (Entails.trans (pure_sepConj_intro_left hS1X30 Entails.rfl)
        (Entails.of_eq (sepConj_comm _ _)))
  refine Entails.trans ?_ (L0Machine.wpAtEff_mono arm64L0Machine (Q1 := fun pc' =>
      L1RetRel arm64L0Machine lm cfg calleeCc calleeFs (spec.post argVals) pc' ∗ Frame) ?_)
  · have hFr := L0Machine.wpAtEff_frame arm64L0Machine (onExit := onExit) (pc := targetPc)
      (Q := L1RetRel arm64L0Machine lm cfg calleeCc calleeFs (spec.post argVals)) Frame
    simp only [v4_sepConj] at hFr
    refine Entails.trans ?_ hFr
    refine Entails.trans ?_ (sepConj_mono_left _ (hCallee calleeFs argVals (tr ++ [.pc pc]) s1))
    refine Entails.trans
      (Q := (l1Ctx arm64L0Machine lm ctx ∗
          (arm64StateOwn s1 ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc])) ∗
          spec.pre argVals) ∗ Frame)
      (Entails.of_eq (by dsimp only [s1, Frame, argVals]; sep_perm))
      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hEntry)))
  · intro pc'
    refine retRel_elim hNoSlot fun sRet retVals trRet hPcRet hRetsRet hPresRet hSpRet hTlsRet => ?_
    have hSpEqRet : Arm64Loc.readLoc sRet .sp = Arm64Loc.readLoc s .sp := by
      simp only [Arm64Loc.readLoc, hSpRet, calleeFs, hSp]
    have hKeptMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (st.locMap.filter fun p => arm64CallSurvivingLoc calleeCc p.1) env sRet := by
      intro l v hl
      rw [locMap_lookup_filter_key] at hl
      cases hsurv : arm64CallSurvivingLoc calleeCc l with
      | false => rw [hsurv] at hl; cases hl
      | true =>
        rw [hsurv] at hl
        have hReadOrig := hMatch l v hl
        simp only [arm64CallSurvivingLoc, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', List.any_eq_true] at hsurv
        rcases hsurv with hsp | ⟨hne30, pl, hplMem, hplEq⟩
        · have hlSp := arm64LocEq_sound hsp; subst hlSp
          rw [hSpEqRet, hReadOrig]
        · have hEq := arm64LocEq_sound hplEq; subst hEq
          have hplNe30 : pl ≠ Arm64Loc.x30 := fun h => by subst h; simp [arm64LocEq] at hne30
          by_cases hsp : pl = Arm64Loc.sp
          · subst hsp; rw [hSpEqRet, hReadOrig]
          · rw [hPresRet pl hplMem hsp]
            change Arm64Loc.readLoc s1 pl = envGet env v
            rw [hS1Other pl hplNe30, hReadOrig]
    have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        st'.locMap (retVals.reverse ++ env) sRet := by
      rw [hLocMap, arm64CallNextLocMap, ← hRetsRet]
      simp only [LocMap.pushLocs]
      exact envMatches_pushLocsAux_live hKeptMatch
    have hPresEq : PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s =
        PreservedMap.interp arm64L0Machine (fs.withSpOffset st'.spOffset) st'.savedMap sRet := by
      rw [hSpOffEq, hSaved]
      exact preservedMap_interp_across_call hSavedAcross hS1Other hPresRet hSpEqRet
    have hRetEq : retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s =
        retAddrRes arm64L0Machine cc (fs.withSpOffset st'.spOffset) st'.retState sRet := by
      rw [hSpOffEq, hRetSt]
      simp only [retAddrRes, l0_lrLoc_t, l0_readLoc_t]
      split
      · rfl
      · rename_i hNoCallerSlot
        cases hst : st.retState with
        | spilled _ _ => rfl
        | inReg =>
          simp only [retAddrDisjoint, hNoCallerSlot, hst, Bool.false_eq_true, ite_false,
            List.all_cons, List.all_nil, Bool.and_true] at hRetDisj
          exact absurd rfl (@of_decide_eq_true _ (@instDecidableNot _ (arm64LocDecEq _ _)) hRetDisj)
    refine pure_sepConj_intro_left hPcRet ?_
    refine exists_intro' sRet (exists_intro' (retVals.reverse ++ env) (exists_intro' trRet ?_))
    have hWand : ((∀ₛ rv : List Val, spec.post argVals rv -∗ k (rv.reverse ++ env)) ∗
        spec.post argVals retVals) ⊢ k (retVals.reverse ++ env) :=
      Entails.trans (sepConj_mono_left _ (sepForall_elim _ retVals)) (sepImp_mp _ _)
    refine Entails.trans
      (Q := (arm64StateOwn sRet ∗ arm64L0Machine.leakRes lm trRet ∗
          PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
          retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
        ((∀ₛ rv : List Val, spec.post argVals rv -∗ k (rv.reverse ++ env)) ∗
          spec.post argVals retVals))
      (Entails.of_eq (by dsimp only [Frame]; sep_perm))
      (sepConj_mono ?_ hWand)
    rw [hPresEq, hRetEq]
    exact stepRel_intro (useTpidr := true) hNextMatch (by rw [hSpRet]; simp [calleeFs, hSpOffEq]) hTlsRet

theorem checkArm64BlInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (ccTable : CallConvTable Arm64Loc) (cc calleeCc : CallConv Arm64Loc)
    (pc offset : BitVec 64) (sym : SymId) (ccId : CallConvId) (argVars : List VarId)
    (st st' : Arm64StepState)
    (hCc : ccTable.lookup ccId = some calleeCc)
    (hChk : checkArm64CallInsn ccTable cc (.bl offset) st st' [.call sym ccId argVars] = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hSound : Arm64EnvCtxSound lm ctx cfg ccTable envCtx)
    (hSym : envCtx.symAddr sym = pc + offset)
    (hEntrySpAlign : fs.entrySp.toNat % calleeCc.stackAlign = 0) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.bl offset) ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit [.call sym ccId argVars] env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') := by
  simp only [checkArm64CallInsn] at hChk
  simp only [wpOps, wpOp, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
  simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
  refine Entails.trans
    (Q := ⌜envCtx.calls sym ccId spec⌝ ∗
      (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.bl offset) ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        spec.pre (envGetList env argVars) ∗
        (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
          k (retVals.reverse ++ env))))
    (Entails.of_eq (by sep_perm))
    (pure_sepConj_elim_left fun hCall => ?_)
  exact arm64_call_core_sound lm ctx ccTable cc calleeCc ccId argVars pc (pc + offset)
    (.bl offset) st st' cfg fs onExit env tr s k spec hCc hChk hEntrySpAlign
    rfl rfl (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
    (fun calleeFs argVals tr1 s1 => by
      rw [← hSym]
      exact hSound.1 sym ccId calleeCc spec onExit calleeFs argVals tr1 s1 hCc hCall)

theorem checkArm64BlrInsn_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (ccTable : CallConvTable Arm64Loc) (cc calleeCc : CallConv Arm64Loc)
    (pc : BitVec 64) (rn : Reg) (fnPtrVar : VarId) (ccId : CallConvId) (argVars : List VarId)
    (st st' : Arm64StepState)
    (hCc : ccTable.lookup ccId = some calleeCc)
    (hChk : checkArm64CallInsn ccTable cc (.blr rn) st st' [.callInd fnPtrVar ccId argVars] = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hSound : Arm64EnvCtxSound lm ctx cfg ccTable envCtx)
    (hEntrySpAlign : fs.entrySp.toNat % calleeCc.stackAlign = 0) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.blr rn) ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit [.callInd fnPtrVar ccId argVars] env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') := by
  simp only [checkArm64CallInsn] at hChk
  cases hloc : arm64GprLoc? rn with
  | none => rw [hloc] at hChk; simp at hChk
  | some fnLoc =>
    rw [hloc] at hChk
    simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    rcases hChk with ⟨hFnLu, hCommon⟩
    simp only [wpOps, wpOp, v4_hasCallInd, v4_sepExistsT, v4_sepConj, v4_pure,
      v4_sepForallT, v4_sepImp]
    simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
    refine Entails.trans
      (Q := ⌜envCtx.callsInd (envGet env fnPtrVar).as64 ccId spec⌝ ∗
        (arm64V4Arch.emitLeak lm (LeakEvent.indTarget (envGet env fnPtrVar).as64) ∗
          (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.blr rn) ∗
            L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
              st.locMap st.savedMap st.retState env tr s ∗
            spec.pre (envGetList env argVars) ∗
            (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
              k (retVals.reverse ++ env)))))
      (Entails.of_eq (by sep_perm))
      (pure_sepConj_elim_left fun hCallInd => Entails.trans (sepConj_elim_right _ _) ?_)
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _
          (l1StepRel_peek_gpr lm cfg cc fs st env tr s rn fnLoc fnPtrVar hloc hFnLu))))) ?_
    refine Entails.trans
      (Q := ⌜(MachineRegs.ofState s).readReg64 rn = (envGet env fnPtrVar).as64⌝ ∗
        (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.blr rn) ∗
          L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
            st.locMap st.savedMap st.retState env tr s ∗
          spec.pre (envGetList env argVars) ∗
          (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
            k (retVals.reverse ++ env))))
      (Entails.of_eq (by sep_perm))
      (pure_sepConj_elim_left fun hTgtEq => ?_)
    exact arm64_call_core_sound lm ctx ccTable cc calleeCc ccId argVars pc
      ((envGet env fnPtrVar).as64) (.blr rn) st st' cfg fs onExit env tr s k spec
      hCc hCommon hEntrySpAlign
      (by rw [← hTgtEq]; rfl) rfl
      (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
      (fun calleeFs argVals tr1 s1 =>
        hSound.2 ((envGet env fnPtrVar).as64) ccId calleeCc spec onExit calleeFs argVals tr1 s1
          hCc hCallInd)

/-- Decidable checker for tail calls: `B offset` → `Term.tailCall sym ccId argVars` and
    `BR rn` → `Term.tailCallInd fnPtrVar ccId argVars`. -/
@[expose] def checkArm64TailCallTerm (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term) : Bool :=
  match insn, ops, term with
  | .b _, [], .tailCall _ ccId argVars =>
      match ccTable.lookup ccId with
      | none => false
      | some calleeCc =>
          !cc.callerReturnSlot &&
          !calleeCc.callerReturnSlot &&
          decide (st.spOffset = 0) &&
          SavedLocState.beq st.retState .inReg &&
          arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
          arm64LocListEq calleeCc.retLocs cc.retLocs &&
          arm64PreservedSubset cc calleeCc &&
          checkLocsVars st.locMap calleeCc.argLocs argVars
  | .br rn, [], .tailCallInd fnPtrVar ccId argVars =>
      match arm64GprLoc? rn, ccTable.lookup ccId with
      | some fnLoc, some calleeCc =>
          (arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
          !cc.callerReturnSlot &&
          !calleeCc.callerReturnSlot &&
          decide (st.spOffset = 0) &&
          SavedLocState.beq st.retState .inReg &&
          arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
          arm64LocListEq calleeCc.retLocs cc.retLocs &&
          arm64PreservedSubset cc calleeCc &&
          checkLocsVars st.locMap calleeCc.argLocs argVars
      | _, _ => false
  | _, _, _ => false

/-- Shared soundness core for tail calls (`B` and `BR`), discharging `L1ExitRel` via `L1TailRel`. -/
private theorem arm64_tailCall_core_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc calleeCc : CallConv Arm64Loc) (pc targetPc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (argVars : List VarId) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (spec : V4CallSpec AtomSep.SepProp)
    (hNoSlot : cc.callerReturnSlot = false) (hNoSlotCallee : calleeCc.callerReturnSlot = false)
    (hSp0 : st.spOffset = 0) (hRetInReg : st.retState = .inReg)
    (hSavedAll : st.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
    (hRetLocsEq : calleeCc.retLocs = cc.retLocs)
    (hPresSub : arm64PreservedSubset cc calleeCc = true)
    (hArgs : checkLocsVars st.locMap calleeCc.argLocs argVars = true)
    (hEntrySpAlign : fs.entrySp.toNat % calleeCc.stackAlign = 0)
    (heval : AtomSep.evalPureInstr? pc insn (MachineRegs.ofState s) =
      some (targetPc, MachineRegs.ofState s))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit)
    (hCallee : ∀ (calleeFs : FrameState Arm64Loc) (argVals : List Val)
        (tr1 : List (AsmCore.Effect RegWidth)) (s1 : _root_.Arm64.State),
      (l1Ctx arm64L0Machine lm ctx ∗
        L1EntryRel arm64L0Machine lm cfg calleeCc calleeFs argVals tr1 s1 ∗
        spec.pre argVals) ⊢
      arm64L0Machine.wpAtEff onExit targetPc
        (L1RetRel arm64L0Machine lm cfg calleeCc calleeFs (spec.post argVals)))
    (hExit : ∀ pc', L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ⊢ cont pc') :
    let argVals := envGetList env argVars
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      spec.pre argVals ∗
      (∀ₛ retVals : List Val, spec.post argVals retVals -∗ tailPost retVals)) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  dsimp only
  let s1 := arm64ApplyRegs (MachineRegs.ofState s) s
  have hReadEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l :=
    arm64ApplyRegs_ofState_readLoc s
  refine elim_stepRel4 (useTpidr := true) fun hMatch hSp hTls => ?_
  rw [hRetInReg, hSavedAll]
  simp only [retAddrRes, v4_pure, l0_lrLoc, l0_readLoc, hNoSlot, Bool.false_eq_true, ↓reduceIte]
  let argVals := envGetList env argVars
  let Wand := (∀ₛ retVals : List Val, spec.post argVals retVals -∗ tailPost retVals)
  refine Entails.trans
    (Q := ⌜Arm64Loc.readLoc s Arm64Loc.x30 = Val.int W.w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
      (PreservedMap.interp (arm64L0MachineOpt true) (fs.withSpOffset st.spOffset)
          (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
        (l1Ctx (arm64L0MachineOpt true) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt true s ∗ (arm64L0MachineOpt true).leakRes lm tr ∗ spec.pre argVals ∗ Wand)))
    (Entails.of_eq (by sep_perm))
    (pure_sepConj_elim_left fun hLr => ?_)
  have hToPres := PreservedMap.to_preservedMatch (arm64L0MachineOpt true) cc (fs.withSpOffset st.spOffset) s
  simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
  refine Entails.trans (sepConj_mono_left _ hToPres)
    (pure_sepConj_elim_left fun hPresS => ?_)
  let calleeFs : FrameState Arm64Loc :=
    { entrySp := fs.entrySp
      spOffset := 0
      ab := fs.ab
      retAddr := fs.retAddr
      savedPreserved := Arm64Loc.readLoc s1 }
  refine pure_step_bind (useTpidr := true) heval hpure hdit ?_
  simp only [arm64L0MachineOpt_true, arm64StateOwnOpt_true']
  have hEntry : (arm64StateOwn s1 ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc])) ⊢
      L1EntryRel arm64L0Machine lm cfg calleeCc calleeFs argVals (tr ++ [.pc pc]) s1 := by
    simp only [L1EntryRel, retAddrRes, v4_sepConj, v4_pure, l0_readLoc_t, l0_readSp_t, l0_readTls_t,
      l0_stateOwn_t, l0_lrLoc_t, l0_spLoc_t, v4_tlsBase, hNoSlotCallee, Bool.false_eq_true, ↓reduceIte]
    have hMatch1 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        st.locMap env s1 := fun l v hl => by rw [hReadEq]; exact hMatch l v hl
    refine pure_sepConj_intro_left ⟨checkLocsVars_sound hMatch1 hArgs, fun _ _ _ => rfl, ?_, rfl,
        by rw [arm64ApplyRegs_tpidr, hTls], hEntrySpAlign⟩ ?_
    · rw [arm64ApplyRegs_ofState_sp, hSp]
      exact FrameState.currentSp_zero (fs.withSpOffset st.spOffset) hSp0
    · exact sepConj_mono_right _ (Entails.trans
        (pure_sepConj_intro_left ((hReadEq _).trans hLr) Entails.rfl)
        (Entails.of_eq (sepConj_comm _ _)))
  refine Entails.trans ?_ (L0Machine.wpAtEff_mono arm64L0Machine (Q1 := fun pc' =>
      L1RetRel arm64L0Machine lm cfg calleeCc calleeFs (spec.post argVals) pc' ∗ Wand) ?_)
  · have hFr := L0Machine.wpAtEff_frame arm64L0Machine (onExit := onExit) (pc := targetPc)
      (Q := L1RetRel arm64L0Machine lm cfg calleeCc calleeFs (spec.post argVals)) Wand
    simp only [v4_sepConj] at hFr
    refine Entails.trans ?_ hFr
    refine Entails.trans ?_ (sepConj_mono_left _ (hCallee calleeFs argVals (tr ++ [.pc pc]) s1))
    refine Entails.trans
      (Q := (l1Ctx arm64L0Machine lm ctx ∗
          (arm64StateOwn s1 ∗ arm64L0Machine.leakRes lm (tr ++ [.pc pc])) ∗
          spec.pre argVals) ∗ Wand)
      (Entails.of_eq (by dsimp only [s1, Wand, argVals]; sep_perm))
      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hEntry)))
  · intro pc'
    refine Entails.trans ?_ (hExit pc')
    refine Entails.trans ?_ (by simp only [L1ExitRel, v4_sepOr]; exact sepOr_intro_right _ _)
    refine retRel_elim hNoSlotCallee fun sRet retVals trRet hPcRet hRetsRet hPresRet hSpRet hTlsRet => ?_
    have hPresCaller : PreservedMatch Arm64Loc.readLoc .sp cc fs.savedPreserved sRet := by
      intro l hlMem hNeSp
      simp only [arm64PreservedSubset, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true] at hPresSub
      rcases hPresSub l hlMem with hsp | ⟨pl, hplMem, hplEq⟩
      · exact absurd (arm64LocEq_sound hsp) hNeSp
      · have hEq := arm64LocEq_sound hplEq; subst hEq
        rw [hPresRet pl hplMem hNeSp]
        change Arm64Loc.readLoc s1 pl = fs.savedPreserved pl
        rw [hReadEq]
        exact hPresS pl hlMem hNeSp
    simp only [L1TailRel, L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure, v4_emp, l0_readLoc_t,
      l0_readSp_t, l0_readTls_t, l0_stateOwn_t, l0_spLoc_t, v4_tlsBase, hNoSlot,
      Bool.false_eq_true, ↓reduceIte]
    refine exists_intro' sRet (exists_intro' retVals (exists_intro' trRet ?_))
    refine pure_sepConj_intro_left ⟨hPcRet, by rw [← hRetLocsEq]; exact hRetsRet,
        hPresCaller, hSpRet, hTlsRet⟩ ?_
    have hWand : (Wand ∗ spec.post argVals retVals) ⊢ tailPost retVals :=
      Entails.trans (sepConj_mono_left _ (sepForall_elim _ retVals)) (sepImp_mp _ _)
    refine Entails.trans (Entails.of_eq (by sep_perm))
      (sepConj_mono_right _ (sepConj_mono_right _
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_right _ hWand)))))

theorem checkArm64TailCallB_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (ccTable : CallConvTable Arm64Loc) (cc calleeCc : CallConv Arm64Loc)
    (blkId : BlockId) (pc offset : BitVec 64)
    (sym : SymId) (ccId : CallConvId) (argVars : List VarId) (st : Arm64StepState)
    (hCc : ccTable.lookup ccId = some calleeCc)
    (hChk : checkArm64TailCallTerm ccTable cc (.b offset) st [] (.tailCall sym ccId argVars) = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSound : Arm64EnvCtxSound lm ctx cfg ccTable envCtx)
    (hSym : envCtx.symAddr sym = pc + offset)
    (hEntrySpAlign : fs.entrySp.toNat % calleeCc.stackAlign = 0)
    (hExit : ∀ pc', L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ⊢ cont pc') :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.b offset) ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit [] env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost (.tailCall sym ccId argVars) env') ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  simp only [checkArm64TailCallTerm, hCc, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨hNoSlot, hNoSlotC⟩, hSp0⟩, hRetInReg⟩, hSavedAll⟩, hRetLocs⟩, hPresSub⟩, hArgs⟩
  simp only [wpOps, wpTerm, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure,
    v4_sepForallT, v4_sepImp]
  simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
  refine Entails.trans
    (Q := ⌜envCtx.calls sym ccId spec⌝ ∗
      (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.b offset) ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        spec.pre (envGetList env argVars) ∗
        (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))
    (Entails.of_eq (by sep_perm))
    (pure_sepConj_elim_left fun hCall => ?_)
  exact arm64_tailCall_core_sound lm ctx cc calleeCc pc (pc + offset) (.b offset) st argVars
    cfg fs post tailPost onExit cont env tr s spec
    hNoSlot hNoSlotC hSp0 (savedLocState_beq_sound hRetInReg) (arm64SavedMapEq_sound hSavedAll)
    (arm64LocListEq_sound hRetLocs) hPresSub hArgs hEntrySpAlign rfl rfl (fun _ => rfl)
    (fun calleeFs argVals tr1 s1 => by
      rw [← hSym]
      exact hSound.1 sym ccId calleeCc spec onExit calleeFs argVals tr1 s1 hCc hCall)
    hExit

theorem checkArm64TailCallBr_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (ccTable : CallConvTable Arm64Loc) (cc calleeCc : CallConv Arm64Loc)
    (blkId : BlockId) (pc : BitVec 64) (rn : Reg)
    (fnPtrVar : VarId) (ccId : CallConvId) (argVars : List VarId) (st : Arm64StepState)
    (hCc : ccTable.lookup ccId = some calleeCc)
    (hChk : checkArm64TailCallTerm ccTable cc (.br rn) st []
      (.tailCallInd fnPtrVar ccId argVars) = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSound : Arm64EnvCtxSound lm ctx cfg ccTable envCtx)
    (hEntrySpAlign : fs.entrySp.toNat % calleeCc.stackAlign = 0)
    (hExit : ∀ pc', L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ⊢ cont pc') :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.br rn) ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit [] env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
          (.tailCallInd fnPtrVar ccId argVars) env') ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  simp only [checkArm64TailCallTerm, hCc] at hChk
  cases hloc : arm64GprLoc? rn with
  | none => rw [hloc] at hChk; simp at hChk
  | some fnLoc =>
    rw [hloc] at hChk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, hNoSlot⟩, hNoSlotC⟩, hSp0⟩, hRetInReg⟩, hSavedAll⟩,
      hRetLocs⟩, hPresSub⟩, hArgs⟩
    simp only [wpOps, wpTerm, v4_hasCallInd, v4_sepExistsT, v4_sepConj, v4_pure,
      v4_sepForallT, v4_sepImp]
    simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
    refine Entails.trans
      (Q := ⌜envCtx.callsInd (envGet env fnPtrVar).as64 ccId spec⌝ ∗
        (arm64V4Arch.emitLeak lm (LeakEvent.indTarget (envGet env fnPtrVar).as64) ∗
          (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.br rn) ∗
            L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
              st.locMap st.savedMap st.retState env tr s ∗
            spec.pre (envGetList env argVars) ∗
            (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))))
      (Entails.of_eq (by sep_perm))
      (pure_sepConj_elim_left fun hCallInd => Entails.trans (sepConj_elim_right _ _) ?_)
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _
          (l1StepRel_peek_gpr lm cfg cc fs st env tr s rn fnLoc fnPtrVar hloc hFnLu))))) ?_
    refine Entails.trans
      (Q := ⌜(MachineRegs.ofState s).readReg64 rn = (envGet env fnPtrVar).as64⌝ ∗
        (l1Ctx arm64L0Machine lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.br rn) ∗
          L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
            st.locMap st.savedMap st.retState env tr s ∗
          spec.pre (envGetList env argVars) ∗
          (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))
      (Entails.of_eq (by sep_perm))
      (pure_sepConj_elim_left fun hTgtEq => ?_)
    exact arm64_tailCall_core_sound lm ctx cc calleeCc pc ((envGet env fnPtrVar).as64)
      (.br rn) st argVars cfg fs post tailPost onExit cont env tr s spec
      hNoSlot hNoSlotC hSp0 (savedLocState_beq_sound hRetInReg) (arm64SavedMapEq_sound hSavedAll)
      (arm64LocListEq_sound hRetLocs) hPresSub hArgs hEntrySpAlign
      (by rw [← hTgtEq]; rfl) rfl
      (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
      (fun calleeFs argVals tr1 s1 =>
        hSound.2 ((envGet env fnPtrVar).as64) ccId calleeCc spec onExit calleeFs argVals tr1 s1
          hCc hCallInd)
      hExit

/-! ## 6. Jump-Table Indirect Branch (`BR` → `Term.switch`) Rules -/

/-- Pure 64-bit target-address expression used in jump-table switch assertions:
    either an absolute constant address or a relocatable symbol plus signed byte addend. -/
inductive Arm64SwitchAddr where
  | const (addr : BitVec 64)
  | sym (sym : SymId) (addend : Int)
  deriving Repr

@[expose] section
deriving instance DecidableEq for Arm64SwitchAddr
end

/-- Lower an `Arm64SwitchAddr` to its nullary `CorePureOp`. -/
@[expose] def Arm64SwitchAddr.toPureOp : Arm64SwitchAddr → CorePureOp
  | .const addr => .const .w64 addr
  | .sym s addend => .symAddr s addend

/-- Parse a nullary 64-bit address `CorePureOp` into an `Arm64SwitchAddr`. -/
@[expose] def Arm64SwitchAddr.ofPureOp? : CorePureOp → Option Arm64SwitchAddr
  | .const .w64 addr => some (.const addr)
  | .symAddr s addend => some (.sym s addend)
  | _ => none

/-- Evaluate an `Arm64SwitchAddr` under a runtime symbol-address map `symAddr`. -/
@[expose] def Arm64SwitchAddr.eval (symAddr : SymId → BitVec 64) : Arm64SwitchAddr → BitVec 64
  | .const addr => addr
  | .sym s addend => symAddr s + BitVec.ofInt 64 addend

/-- Evaluate an `Arm64SwitchAddr` with every symbol pinned to `symBase`. -/
@[expose] def Arm64SwitchAddr.evalWithBase (symBase : BitVec 64) : Arm64SwitchAddr → BitVec 64
  | .const addr => addr
  | .sym _ addend => symBase + BitVec.ofInt 64 addend

/-- True iff `a` references symbol `s`. -/
@[expose] def Arm64SwitchAddr.usesSym (s : SymId) : Arm64SwitchAddr → Bool
  | .const _ => false
  | .sym s' _ => s' == s

/-- True iff `a` is a relocatable `.sym` address expression. -/
@[expose] def Arm64SwitchAddr.isSym : Arm64SwitchAddr → Bool
  | .const _ => false
  | .sym _ _ => true

/-- True iff `l` is a 64-bit general-purpose register `x0..x30`. -/
@[expose] def arm64IsGprLoc : Arm64Loc → Bool
  | .x _ => true
  | _ => false

/-- True iff `v` is bound to some GPR `x0..x30` in `locMap` (ensuring its runtime value is
    `Val.int .w64 _` under `LocMap.EnvMatches`). -/
@[expose] def arm64HasGprVar (locMap : LocMap Arm64Loc) (v : VarId) : Bool :=
  locMap.any fun (l, _) => arm64IsGprLoc l && (arm64Lookup locMap l == some v)

/-- Canonical O(1)-op L1 assertion sequence for a uniform-stride jump table:
    asserts `rn == anchor + (scrut <<< shift)` (for `shift < 64`) before
    `Term.switch scrut' arms none`. Returns `(ops, shiftedScrutVar, pushedCount)`. -/
@[expose] def arm64SwitchStrideOps (anchor : Arm64SwitchAddr) (shift : Nat)
    (rn : Reg) (scrutLoc : Arm64Loc) (locMap : LocMap Arm64Loc) :
    Option (List Op × VarId × Nat) :=
  if decide (shift < 64) && arm64IsGprLoc scrutLoc then
    match arm64GprLoc? rn with
    | none => none
    | some rnLoc =>
        match arm64Lookup locMap rnLoc, arm64Lookup locMap scrutLoc with
        | some tgtVar, some scrutVar =>
            if shift == 0 then
              some ([ .pure anchor.toPureOp [],
                      .pure (.bin .add .w64) [0, scrutVar + 1],
                      .pure (.cmp .eq .w64) [tgtVar + 2, 0],
                      .assert 0 ],
                    scrutVar + 3, 3)
            else
              some ([ .pure anchor.toPureOp [],
                      .pure (.const .w64 (BitVec.ofNat 64 shift)) [],
                      .pure (.bin .shl .w64) [scrutVar + 2, 0],
                      .pure (.bin .add .w64) [2, 0],
                      .pure (.cmp .eq .w64) [tgtVar + 4, 0],
                      .assert 0 ],
                    scrutVar + 5, 5)
        | _, _ => none
  else none

/-- Emit the `select` chain over `(startIdx, restAddrs)` with current stack depth `pushed`. -/
@[expose] def arm64SwitchTableSelectOps (scrutVar : VarId) :
    Nat → Nat → List Arm64SwitchAddr → List Op × Nat
  | _, pushed, [] => ([], pushed)
  | i, pushed, a :: rest =>
      let stepOps : List Op :=
        [ .pure (.const .w64 (BitVec.ofNat 64 i)) [],
          .pure (.cmp .eq .w64) [scrutVar + pushed + 1, 0],
          .pure a.toPureOp [],
          .pure (.select (.int .w64)) [1, 0, 3] ]
      let (tailOps, pushed') := arm64SwitchTableSelectOps scrutVar (i + 1) (pushed + 4) rest
      (stepOps ++ tailOps, pushed')

/-- Canonical L1 assertion sequence for an arbitrary explicit jump table (`armAddrs` + optional
    `defAddr?`): asserts `rn == table[scrut]` before `Term.switch scrut' arms defTgt`.
    Returns `(ops, shiftedScrutVar, pushedCount)`. -/
@[expose] def arm64SwitchTableOps (armAddrs : List Arm64SwitchAddr)
    (defAddr? : Option Arm64SwitchAddr)
    (rn : Reg) (scrutLoc : Arm64Loc) (locMap : LocMap Arm64Loc) :
    Option (List Op × VarId × Nat) :=
  if arm64IsGprLoc scrutLoc then
    match arm64GprLoc? rn with
    | none => none
    | some rnLoc =>
        match arm64Lookup locMap rnLoc, arm64Lookup locMap scrutLoc with
        | some tgtVar, some scrutVar =>
            match defAddr?, armAddrs with
            | none, [] =>
                some ([], scrutVar, 0)
            | none, a0 :: rest =>
                let (selOps, pushed) := arm64SwitchTableSelectOps scrutVar 1 1 rest
                let tailOps : List Op :=
                  [ .pure (.cmp .eq .w64) [tgtVar + pushed, 0], .assert 0 ]
                some (.pure a0.toPureOp [] :: (selOps ++ tailOps),
                      scrutVar + pushed + 1, pushed + 1)
            | some d, _ =>
                let (selOps, pushed) := arm64SwitchTableSelectOps scrutVar 0 1 armAddrs
                let tailOps : List Op :=
                  [ .pure (.cmp .eq .w64) [tgtVar + pushed, 0], .assert 0 ]
                some (.pure d.toPureOp [] :: (selOps ++ tailOps),
                      scrutVar + pushed + 1, pushed + 1)
        | _, _ => none
  else none

/-- Decoded jump-table target-address assertion extracted from a `BR rn` terminator's `ops`. -/
inductive Arm64SwitchSpec where
  /-- Empty unreachable switch: `ops = []`, `arms = []`, `defTgt = none`. -/
  | empty
  /-- Uniform-stride jump table: `rn == anchor + (scrut <<< shift)`, `defTgt = none`. -/
  | stride (anchor : Arm64SwitchAddr) (shift : Nat) (tgtVar scrutVar pushed : Nat)
  /-- Explicit per-arm target table via `select` chain:
      `initAddr` is arm 0 (when `defTgt = none`, `startIdx = 1`) or the default arm
      (when `defTgt = some _`, `startIdx = 0`), and `restAddrs` are the remaining `select` entries. -/
  | table (initAddr : Arm64SwitchAddr) (restAddrs : List Arm64SwitchAddr)
      (startIdx tgtVar scrutVar pushed : Nat)
  deriving Repr

@[expose] section
deriving instance DecidableEq for Arm64SwitchSpec
end

/-- Match a canonical uniform-stride assertion sequence (`shift = 0` or `0 < shift < 64`). -/
@[expose] def matchArm64SwitchStrideOps (scrutInTerm : VarId) (ops : List Op) :
    Option (Arm64SwitchAddr × Nat × VarId × VarId × Nat) :=
  match ops with
  | [.pure anchorOp [], .pure (.bin .add .w64) [0, scArg],
     .pure (.cmp .eq .w64) [tgtArg, 0], .assert 0] =>
      match Arm64SwitchAddr.ofPureOp? anchorOp with
      | none => none
      | some anchor =>
          if decide (3 ≤ scrutInTerm) && decide (2 ≤ tgtArg) &&
             (scArg == (scrutInTerm - 3) + 1) then
            some (anchor, 0, tgtArg - 2, scrutInTerm - 3, 3)
          else none
  | [.pure anchorOp [], .pure (.const .w64 shBv) [],
     .pure (.bin .shl .w64) [scArg, 0], .pure (.bin .add .w64) [2, 0],
     .pure (.cmp .eq .w64) [tgtArg, 0], .assert 0] =>
      match Arm64SwitchAddr.ofPureOp? anchorOp with
      | none => none
      | some anchor =>
          if decide (0 < shBv.toNat ∧ shBv.toNat < 64) && decide (5 ≤ scrutInTerm) &&
             decide (4 ≤ tgtArg) && (scArg == (scrutInTerm - 5) + 2) then
            some (anchor, shBv.toNat, tgtArg - 4, scrutInTerm - 5, 5)
          else none
  | _ => none

/-- Match zero or more 4-op `select` steps followed by
    `[.pure (.cmp .eq .w64) [tgtCmp, 0], .assert 0]`. -/
@[expose] def matchArm64SwitchTableTail (scrutVar : VarId)
    (i pushed : Nat) (tailOps : List Op) : Option (List Arm64SwitchAddr × VarId × Nat) :=
  match tailOps with
  | [.pure (.cmp .eq .w64) [tgtCmp, 0], .assert 0] =>
      if decide (pushed ≤ tgtCmp) then
        some ([], tgtCmp - pushed, pushed + 1)
      else none
  | .pure (.const .w64 idxBv) [] ::
    .pure (.cmp .eq .w64) [scCmp, 0] ::
    .pure addrOp [] ::
    .pure (.select (.int .w64)) [1, 0, 3] :: rest =>
      if (idxBv == BitVec.ofNat 64 i) && (scCmp == scrutVar + pushed + 1) then
        match Arm64SwitchAddr.ofPureOp? addrOp with
        | none => none
        | some a =>
            match matchArm64SwitchTableTail scrutVar (i + 1) (pushed + 4) rest with
            | none => none
            | some (more, tgtVar, totalPushed) => some (a :: more, tgtVar, totalPushed)
      else none
  | _ => none

/-- Match an empty switch or an explicit `select`-chain jump table assertion sequence. -/
@[expose] def matchArm64SwitchTableOps (scrutInTerm : VarId) (hasDefault : Bool) (ops : List Op) :
    Option Arm64SwitchSpec :=
  match ops with
  | [] => some .empty
  | .pure initOp [] :: rest =>
      match Arm64SwitchAddr.ofPureOp? initOp with
      | none => none
      | some initAddr =>
          if decide (rest.length ≤ scrutInTerm) then
            match matchArm64SwitchTableTail (scrutInTerm - rest.length)
                (if hasDefault then 0 else 1) 1 rest with
            | none => none
            | some (restAddrs, tgtVar, totalPushed) =>
                if totalPushed == rest.length then
                  some (.table initAddr restAddrs (if hasDefault then 0 else 1)
                    tgtVar (scrutInTerm - rest.length) totalPushed)
                else none
          else none
  | _ => none

/-- Parse a `BR rn` jump-table terminator's `ops` into an `Arm64SwitchSpec`
    (checking O(1)-op stride form first, then empty/explicit `select` table form). -/
@[expose] def matchArm64SwitchOps (scrutInTerm : VarId) (hasDefault : Bool) (ops : List Op) :
    Option Arm64SwitchSpec :=
  match matchArm64SwitchStrideOps scrutInTerm ops with
  | some (anchor, shift, tgtVar, scrutVar, pushed) =>
      some (.stride anchor shift tgtVar scrutVar pushed)
  | none =>
      matchArm64SwitchTableOps scrutInTerm hasDefault ops

/-- True iff `op` is `.pure (.symAddr sym _) []`. -/
@[expose] def arm64OpUsesSym (sym : SymId) : Op → Bool
  | .pure (.symAddr s _) [] => s == sym
  | _ => false

/-- True iff `op` is not a `.symAddr` for a symbol other than `selfSym`. -/
@[expose] def arm64OpSymEq (selfSym : SymId) : Op → Bool
  | .pure (.symAddr s _) [] => s == selfSym
  | _ => true

/-- True iff `ops` references `sym` via a nullary `.symAddr sym _` pure op. -/
@[expose] def arm64SwitchUsesSym (ops : List Op) (sym : SymId) : Bool :=
  ops.any (arm64OpUsesSym sym)

/-- True iff every nullary `.symAddr s _` pure op in `ops` refers to `selfSym`. -/
@[expose] def arm64SwitchAllSymsEq (selfSym : SymId) (ops : List Op) : Bool :=
  ops.all (arm64OpSymEq selfSym)

theorem arm64SwitchAllSymsEq_usesSym {selfSym s : SymId} {ops : List Op}
    (hAll : arm64SwitchAllSymsEq selfSym ops = true)
    (hUse : arm64SwitchUsesSym ops s = true) :
    s = selfSym := by
  simp only [arm64SwitchUsesSym, List.any_eq_true] at hUse
  simp only [arm64SwitchAllSymsEq, List.all_eq_true] at hAll
  rcases hUse with ⟨op, hMem, hOpUse⟩
  have hOpEq := hAll op hMem
  cases op with
  | pure pop args =>
      cases pop with
      | symAddr s' addend =>
          cases args with
          | nil =>
              simp only [arm64OpUsesSym, beq_iff_eq] at hOpUse
              simp only [arm64OpSymEq, beq_iff_eq] at hOpEq
              rw [← hOpUse, hOpEq]
          | cons _ _ => simp [arm64OpUsesSym] at hOpUse
      | _ => simp [arm64OpUsesSym] at hOpUse
  | _ => simp [arm64OpUsesSym] at hOpUse

/-- True iff every target-address expression in a decoded switch `ops` sequence is a
    relocatable `.symAddr` (so `checkArm64SwitchTerm_shiftBase` applies). -/
@[expose] def arm64SwitchIsRelocatable (scrut : VarId) (hasDefault : Bool) (ops : List Op) : Bool :=
  match matchArm64SwitchOps scrut hasDefault ops with
  | some .empty => true
  | some (.stride anchor _ _ _ _) => anchor.isSym
  | some (.table initAddr restAddrs _ _ _ _) => initAddr.isSym && restAddrs.all Arm64SwitchAddr.isSym
  | none => false

/-- Check stride jump-table arms starting at index `i`: arm `j` must target
    `anchorPc + BitVec.ofNat 64 (j <<< shift)`. -/
@[expose] def checkSwitchStrideArms (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState)
    (anchorPc : BitVec 64) (shift : Nat) :
    Nat → List (BlockId × List VarId) → Bool
  | _, [] => true
  | i, (tgt, argVars) :: rest =>
      checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st (anchorPc + BitVec.ofNat 64 (i <<< shift)) tgt argVars &&
      checkSwitchStrideArms mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st anchorPc shift (i + 1) rest

/-- Check explicit-table jump-table arms zipped with their target address expressions. -/
@[expose] def checkSwitchTableArms (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState)
    (symBase : BitVec 64) :
    List Arm64SwitchAddr → List (BlockId × List VarId) → Bool
  | [], [] => true
  | a :: addrsRest, (tgt, argVars) :: rest =>
      checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st (a.evalWithBase symBase) tgt argVars &&
      checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st symBase addrsRest rest
  | _, _ => false

/-- Decidable checker lifting an AArch64 indirect branch `BR rn` (with target-address
    assertion ops) to `Term.switch scrut arms defTgt`. Supports both O(1)-op stride
    jump tables (`rn == anchor + (scrut <<< shift)`) and arbitrary explicit `select`
    tables (with optional `defTgt`), using either absolute `.const` or relocatable
    `.symAddr` targets evaluated at `symBase`. -/
@[expose] def checkArm64SwitchTerm (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (symBase : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term) : Bool :=
  match insn, term with
  | .br rn, .switch scrut arms defTgt =>
      match arm64GprLoc? rn with
      | none => false
      | some rnLoc =>
          match matchArm64SwitchOps scrut defTgt.isSome ops with
          | none => false
          | some .empty =>
              arms.isEmpty && defTgt.isNone
          | some (.stride anchor shift tgtVar scrutVar pushed) =>
              defTgt.isNone &&
              decide (shift < 64) &&
              (arm64Lookup st.locMap rnLoc == some tgtVar) &&
              arm64HasGprVar st.locMap scrutVar &&
              checkSwitchStrideArms mcfg entryLocs blkSpOff blkSaved blkRetState
                (LocMap.shift st.locMap pushed) st (anchor.evalWithBase symBase) shift 0 arms
          | some (.table initAddr restAddrs startIdx tgtVar scrutVar pushed) =>
              decide (arms.length < 2 ^ 64) &&
              (arm64Lookup st.locMap rnLoc == some tgtVar) &&
              arm64HasGprVar st.locMap scrutVar &&
              match defTgt with
              | none =>
                  (startIdx == 1) &&
                  checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState
                    (LocMap.shift st.locMap pushed) st symBase (initAddr :: restAddrs) arms
              | some (defBlk, defArgs) =>
                  (startIdx == 0) &&
                  checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
                    (LocMap.shift st.locMap pushed) st (initAddr.evalWithBase symBase) defBlk defArgs &&
                  checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState
                    (LocMap.shift st.locMap pushed) st symBase restAddrs arms
  | _, _ => false

private theorem Arm64SwitchAddr.ofPureOp?_toPureOp {pop : CorePureOp} {a : Arm64SwitchAddr}
    (h : Arm64SwitchAddr.ofPureOp? pop = some a) : pop = a.toPureOp := by
  cases pop with
  | const w v =>
      cases w with
      | w64 =>
          simp only [Arm64SwitchAddr.ofPureOp?, Option.some.injEq] at h
          subst h; rfl
      | w8 | w16 | w32 => simp [Arm64SwitchAddr.ofPureOp?] at h
  | symAddr s addend =>
      simp only [Arm64SwitchAddr.ofPureOp?, Option.some.injEq] at h
      subst h; rfl
  | _ => simp [Arm64SwitchAddr.ofPureOp?] at h

private theorem Arm64SwitchAddr.eval_toPureOp (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (a : Arm64SwitchAddr) :
    evalCorePureOp symAddr ab tls a.toPureOp [] = .int .w64 (a.eval symAddr) := by
  cases a <;> rfl

private theorem Arm64SwitchAddr.eval_eq_evalWithBase {symAddr : SymId → BitVec 64}
    {symBase : BitVec 64} {a : Arm64SwitchAddr}
    (h : ∀ s, a.usesSym s = true → symAddr s = symBase) :
    a.eval symAddr = a.evalWithBase symBase := by
  cases a with
  | const addr => rfl
  | sym s addend =>
      simp only [Arm64SwitchAddr.eval, Arm64SwitchAddr.evalWithBase]
      rw [h s (by simp [Arm64SwitchAddr.usesSym])]

private theorem Arm64SwitchAddr.evalWithBase_shift (base : BitVec 64) {a : Arm64SwitchAddr}
    (hSym : a.isSym = true) :
    base + a.evalWithBase 0#64 = a.evalWithBase base := by
  cases a with
  | const _ => cases hSym
  | sym _ addend =>
      simp only [Arm64SwitchAddr.evalWithBase, BitVec.zero_add]

private theorem Arm64SwitchAddr.usesSym_of_op {a : Arm64SwitchAddr} {s : SymId}
    (h : a.usesSym s = true) : arm64OpUsesSym s (.pure a.toPureOp []) = true := by
  cases a with
  | const _ => cases h
  | sym s' addend => exact h

private theorem arm64HasGprVar_sound {locMap : LocMap Arm64Loc} {v : VarId}
    {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hGpr : arm64HasGprVar locMap v = true) :
    ∃ bv : BitVec 64, envGet env v = .int .w64 bv := by
  simp only [arm64HasGprVar, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hGpr
  rcases hGpr with ⟨⟨l, _⟩, _, hIsGpr, hLu⟩
  have hRead := hMatch l v hLu
  cases l with
  | x n =>
      simp only [Arm64Loc.readLoc] at hRead
      exact ⟨_, hRead.symm⟩
  | sp | v _ | flagN | flagZ | flagC | flagV =>
      simp [arm64IsGprLoc] at hIsGpr

private theorem envGet_append_right (prefixEnv env : List Val) (v : VarId) :
    envGet (prefixEnv ++ env) (v + prefixEnv.length) = envGet env v := by
  simp only [envGet, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_add_left prefixEnv.length v)]
  simp

private theorem bv64_shiftLeft_eq_ofNat (v : BitVec 64) (sh : Nat) :
    v <<< sh = BitVec.ofNat 64 (v.toNat <<< sh) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem checkSwitchStrideArms_getElem? {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {locMap : LocMap Arm64Loc} {st : Arm64StepState}
    {anchorPc : BitVec 64} {shift : Nat} :
    ∀ {startIdx : Nat} {arms : List (BlockId × List VarId)} {k : Nat}
      {tgt : BlockId} {argVars : List VarId},
      checkSwitchStrideArms mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st anchorPc shift startIdx arms = true →
      arms[k]? = some (tgt, argVars) →
      checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st (anchorPc + BitVec.ofNat 64 ((startIdx + k) <<< shift)) tgt argVars = true
  | _, [], _, _, _, _, hGet => by simp at hGet
  | startIdx, (t, a) :: rest, 0, tgt, argVars, hChk, hGet => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hGet
      rcases hGet with ⟨rfl, rfl⟩
      simp only [checkSwitchStrideArms, Bool.and_eq_true] at hChk
      simpa using hChk.1
  | startIdx, (t, a) :: rest, k + 1, tgt, argVars, hChk, hGet => by
      simp only [List.getElem?_cons_succ] at hGet
      simp only [checkSwitchStrideArms, Bool.and_eq_true] at hChk
      have hRec := checkSwitchStrideArms_getElem? hChk.2 hGet
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hRec

private theorem checkSwitchTableArms_length {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {locMap : LocMap Arm64Loc} {st : Arm64StepState} {symBase : BitVec 64} :
    ∀ {addrs : List Arm64SwitchAddr} {arms : List (BlockId × List VarId)},
      checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st symBase addrs arms = true →
      addrs.length = arms.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [checkSwitchTableArms] at h
  | [], _ :: _, h => by simp [checkSwitchTableArms] at h
  | _ :: addrsRest, (_, _) :: rest, h => by
      simp only [checkSwitchTableArms, Bool.and_eq_true] at h
      simp [checkSwitchTableArms_length h.2]

private theorem checkSwitchTableArms_getElem? {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {locMap : LocMap Arm64Loc} {st : Arm64StepState} {symBase : BitVec 64} :
    ∀ {addrs : List Arm64SwitchAddr} {arms : List (BlockId × List VarId)} {k : Nat}
      {tgt : BlockId} {argVars : List VarId},
      checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st symBase addrs arms = true →
      arms[k]? = some (tgt, argVars) →
      ∃ a : Arm64SwitchAddr, addrs[k]? = some a ∧
        checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
          locMap st (a.evalWithBase symBase) tgt argVars = true
  | [], [], _, _, _, _, hGet => by simp at hGet
  | _ :: _, [], _, _, _, hChk, _ => by simp [checkSwitchTableArms] at hChk
  | [], _ :: _, _, _, _, hChk, _ => by simp [checkSwitchTableArms] at hChk
  | a :: addrsRest, (t, av) :: rest, 0, tgt, argVars, hChk, hGet => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hGet
      rcases hGet with ⟨rfl, rfl⟩
      simp only [checkSwitchTableArms, Bool.and_eq_true] at hChk
      exact ⟨a, rfl, hChk.1⟩
  | _ :: addrsRest, (_, _) :: rest, k + 1, tgt, argVars, hChk, hGet => by
      simp only [List.getElem?_cons_succ] at hGet ⊢
      simp only [checkSwitchTableArms, Bool.and_eq_true] at hChk
      exact checkSwitchTableArms_getElem? hChk.2 hGet

private theorem matchArm64SwitchTableTail_syms {scrutVar : VarId}
    {startIdx pushed totalPushed : Nat} {restAddrs : List Arm64SwitchAddr}
    {tgtVar : VarId} {tailOps : List Op}
    (hTail : matchArm64SwitchTableTail scrutVar startIdx pushed tailOps =
      some (restAddrs, tgtVar, totalPushed)) :
    ∀ a ∈ restAddrs, ∀ s, a.usesSym s = true → arm64SwitchUsesSym tailOps s = true := by
  unfold matchArm64SwitchTableTail at hTail
  split at hTail
  · split at hTail
    · simp only [Option.some.injEq, Prod.mk.injEq] at hTail
      rcases hTail with ⟨rfl, _, _⟩
      intro a ha; cases ha
    · cases hTail
  · rename_i idxBv scCmp addrOp rest
    split at hTail
    · cases hAddr : Arm64SwitchAddr.ofPureOp? addrOp with
      | none => rw [hAddr] at hTail; cases hTail
      | some a0 =>
          simp only [hAddr] at hTail
          have hOpEq := Arm64SwitchAddr.ofPureOp?_toPureOp hAddr
          cases hRec : matchArm64SwitchTableTail scrutVar (startIdx + 1) (pushed + 4) rest with
          | none => simp only [hRec] at hTail; cases hTail
          | some r =>
              rcases r with ⟨more, tv, tp⟩
              simp only [hRec, Option.some.injEq, Prod.mk.injEq] at hTail
              rcases hTail with ⟨rfl, rfl, rfl⟩
              intro a ha s hs
              simp only [List.mem_cons] at ha
              rcases ha with rfl | hMemMore
              · simp only [arm64SwitchUsesSym, List.any_cons, hOpEq,
                  Arm64SwitchAddr.usesSym_of_op hs, Bool.true_or, Bool.or_true]
              · have hRest := matchArm64SwitchTableTail_syms hRec a hMemMore s hs
                simp only [arm64SwitchUsesSym, List.any_cons] at hRest ⊢
                simp [hRest]
    · cases hTail
  · cases hTail
termination_by tailOps.length

private theorem Arm64SwitchAddr.wpOp_toPureOp (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (a : Arm64SwitchAddr) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.pure a.toPureOp []) env k =
      k (.int .w64 (a.eval envCtx.symAddr) :: env) := by
  cases a <;> rfl

private theorem matchArm64SwitchTableTail_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    {scrutVar : VarId} {env : List Val} {scBv tgtBv : BitVec 64}
    (k : List Val → AtomSep.SepProp)
    {startIdx pushed totalPushed : Nat} {restAddrs : List Arm64SwitchAddr}
    {tgtVar : VarId} {tailOps : List Op} {prefixEnv : List Val} {accBv : BitVec 64}
    (hTail : matchArm64SwitchTableTail scrutVar startIdx pushed tailOps =
      some (restAddrs, tgtVar, totalPushed))
    (hPrefLen : prefixEnv.length = pushed)
    (hHead : envGet (prefixEnv ++ env) 0 = .int .w64 accBv)
    (hScrut : envGet env scrutVar = .int .w64 scBv)
    (hTgt : envGet env tgtVar = .int .w64 tgtBv)
    (hBound : startIdx + restAddrs.length < 2 ^ 64) :
    (wpOps arm64V4Arch lm envCtx cfg ab onExit tailOps (prefixEnv ++ env) k) ⊢
      ∃ₛ pushed' : List Val,
        ⌜pushed'.length = totalPushed ∧
         tgtBv =
           (if startIdx ≤ scBv.toNat ∧ scBv.toNat < startIdx + restAddrs.length then
             (restAddrs.getD (scBv.toNat - startIdx) (.const 0#64)).eval envCtx.symAddr
            else accBv)⌝ ∗
        k (pushed' ++ env) := by
  unfold matchArm64SwitchTableTail at hTail
  split at hTail
  · rename_i tgtCmp
    split at hTail
    · rename_i hLe
      have hLe' : pushed ≤ tgtCmp := of_decide_eq_true hLe
      simp only [Option.some.injEq, Prod.mk.injEq] at hTail
      rcases hTail with ⟨rfl, rfl, rfl⟩
      have hTgtAt : envGet (prefixEnv ++ env) tgtCmp = .int .w64 tgtBv := by
        have hSub : tgtCmp - pushed + prefixEnv.length = tgtCmp := by
          rw [hPrefLen]; exact Nat.sub_add_cancel hLe'
        rw [← hSub, envGet_append_right, hTgt]
      have hEvCmp : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          (.cmp .eq .w64) (envGetList (prefixEnv ++ env) [tgtCmp, 0]) =
          .bool (tgtBv == accBv) := by
        simp only [envGetList, List.map, hTgtAt, hHead, evalCorePureOp, argAt, evalCmpPred]
        rfl
      simp only [wpOps, wpOp, hEvCmp, v4_sepConj, v4_pure]
      change (⌜(envGet (Val.bool (tgtBv == accBv) :: (prefixEnv ++ env)) 0).asBool = true⌝ ∗
        k (Val.bool (tgtBv == accBv) :: (prefixEnv ++ env))) ⊢ _
      simp only [envGet, List.getD_cons_zero, Val.asBool]
      refine pure_sepConj_elim_left fun hEqBv => ?_
      have hEq : tgtBv = accBv := beq_iff_eq.mp hEqBv
      refine exists_intro' (Val.bool (tgtBv == accBv) :: prefixEnv) ?_
      refine pure_sepConj_intro_left ?_ Entails.rfl
      refine ⟨by simp [hPrefLen], ?_⟩
      split
      · rename_i hAbs; simp at hAbs; omega
      · exact hEq
    · cases hTail
  · rename_i idxBv scCmp addrOp rest
    split at hTail
    · rename_i hConds
      simp only [Bool.and_eq_true, beq_iff_eq] at hConds
      rcases hConds with ⟨rfl, rfl⟩
      cases hAddr : Arm64SwitchAddr.ofPureOp? addrOp with
      | none => simp only [hAddr] at hTail; cases hTail
      | some a0 =>
          simp only [hAddr] at hTail
          have hOpEq := Arm64SwitchAddr.ofPureOp?_toPureOp hAddr
          cases hRec : matchArm64SwitchTableTail scrutVar (startIdx + 1) (pushed + 4) rest with
          | none => simp only [hRec] at hTail; cases hTail
          | some r =>
              rcases r with ⟨more, tv, tp⟩
              simp only [hRec, Option.some.injEq, Prod.mk.injEq] at hTail
              rcases hTail with ⟨rfl, rfl, rfl⟩
              have hStartLt : startIdx < 2 ^ 64 := by simp at hBound; omega
              have hScAt : envGet (.int .w64 (BitVec.ofNat 64 startIdx) :: (prefixEnv ++ env))
                  (scrutVar + pushed + 1) = .int .w64 scBv := by
                have h1 := envGet_append_right (.int .w64 (BitVec.ofNat 64 startIdx) :: prefixEnv) env scrutVar
                rw [List.cons_append, List.length_cons, hPrefLen, ← Nat.add_assoc] at h1
                exact h1.trans hScrut
              let cond : Bool := scBv == BitVec.ofNat 64 startIdx
              let accBv' : BitVec 64 := if cond then a0.eval envCtx.symAddr else accBv
              let prefixEnv' : List Val :=
                [.int .w64 accBv', .int .w64 (a0.eval envCtx.symAddr), .bool cond,
                 .int .w64 (BitVec.ofNat 64 startIdx)] ++ prefixEnv
              have hStepEq :
                  wpOps arm64V4Arch lm envCtx cfg ab onExit
                    (.pure (.const .w64 (BitVec.ofNat 64 startIdx)) [] ::
                     .pure (.cmp .eq .w64) [scrutVar + pushed + 1, 0] ::
                     .pure addrOp [] ::
                     .pure (.select (.int .w64)) [1, 0, 3] :: rest)
                    (prefixEnv ++ env) k =
                  wpOps arm64V4Arch lm envCtx cfg ab onExit rest (prefixEnv' ++ env) k := by
                rw [hOpEq]
                have hEval1 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                    (.const .w64 (BitVec.ofNat 64 startIdx)) (envGetList (prefixEnv ++ env) []) =
                    .int .w64 (BitVec.ofNat 64 startIdx) := rfl
                have hEval2 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                    (.cmp .eq .w64)
                    (envGetList (.int .w64 (BitVec.ofNat 64 startIdx) :: (prefixEnv ++ env))
                      [scrutVar + pushed + 1, 0]) = .bool cond := by
                  simp only [envGetList, List.map, hScAt, evalCorePureOp, argAt, evalCmpPred, cond]
                  rfl
                have hAccAt3 : envGet (.int .w64 (a0.eval envCtx.symAddr) :: .bool cond ::
                    .int .w64 (BitVec.ofNat 64 startIdx) :: (prefixEnv ++ env)) 3 =
                    .int .w64 accBv := hHead
                have hEval4 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                    (.select (.int .w64))
                    (envGetList (.int .w64 (a0.eval envCtx.symAddr) :: .bool cond ::
                      .int .w64 (BitVec.ofNat 64 startIdx) :: (prefixEnv ++ env)) [1, 0, 3]) =
                    .int .w64 accBv' := by
                  simp only [envGetList, List.map, hAccAt3, evalCorePureOp, argAt]
                  have h1' : envGet (.int .w64 (a0.eval envCtx.symAddr) :: .bool cond ::
                      .int .w64 (BitVec.ofNat 64 startIdx) :: (prefixEnv ++ env)) 1 = .bool cond := rfl
                  have h0' : envGet (.int .w64 (a0.eval envCtx.symAddr) :: .bool cond ::
                      .int .w64 (BitVec.ofNat 64 startIdx) :: (prefixEnv ++ env)) 0 =
                      .int .w64 (a0.eval envCtx.symAddr) := rfl
                  rw [h1', h0']
                  dsimp only [Val.asBool, accBv', cond]
                  by_cases hC : (scBv == BitVec.ofNat 64 startIdx) = true <;> simp [hC]
                simp only [wpOps, Arm64SwitchAddr.wpOp_toPureOp]
                simp only [wpOp, hEval1, hEval2, hEval4]
                rfl
              rw [hStepEq]
              have hIH := matchArm64SwitchTableTail_wp lm envCtx cfg ab onExit k
                (prefixEnv := prefixEnv') (accBv := accBv')
                hRec (by simp [prefixEnv', hPrefLen]) rfl hScrut hTgt
                (by simp at hBound; omega)
              refine Entails.trans hIH (sepExists_elim fun pushed' => ?_)
              refine pure_sepConj_elim_left fun ⟨hLen, hTgtEq⟩ => ?_
              refine exists_intro' pushed' (pure_sepConj_intro_left ⟨hLen, ?_⟩ Entails.rfl)
              rw [hTgtEq]
              have hCondIff : cond = true ↔ scBv.toNat = startIdx := by
                simp only [cond, beq_iff_eq]
                constructor
                · intro heq; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStartLt]
                · intro heq; apply BitVec.eq_of_toNat_eq
                  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStartLt]
              by_cases hEqIdx : scBv.toNat = startIdx
              · have hc : cond = true := hCondIff.mpr hEqIdx
                split
                · omega
                · split
                  · simp [accBv', hc, hEqIdx]
                  · rename_i hNot; exfalso; apply hNot; simp; omega
              · have hc : cond = false := Bool.eq_false_iff.mpr fun h => hEqIdx (hCondIff.mp h)
                split <;> split
                · have hSub : scBv.toNat - startIdx = (scBv.toNat - (startIdx + 1)) + 1 := by omega
                  rw [hSub]; rfl
                · simp_all; omega
                · simp_all; omega
                · simp [accBv', hc]
    · cases hTail
  · cases hTail
termination_by tailOps.length

/-- Shared single-step `BR rn` jump dispatch helper for `checkArm64SwitchTerm_soundOpt`. -/
private theorem arm64_switch_br_step
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc expectedPc : BitVec 64) (rn : Reg) (st : Arm64StepState)
    (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env pushed : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (idx : Nat) (term : Term) (tgt : BlockId) (argVars : List VarId)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSp : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hPc : (MachineRegs.ofState s).readReg64 rn = expectedPc)
    (hChkTgt : checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
      (LocMap.shift st.locMap pushed.length) st expectedPc tgt argVars = true)
    (hMem : tgt ∈ termTargets term)
    (hJump : ∀ (tgt' : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
       (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt' ∈ termTargets term →
      mcfg.blocks[tgt']? = some tgtMb →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset (blkSpOff tgt'))
          (entryLocs tgt') (blkSaved tgt') (blkRetState tgt') tgtArgs.reverse tr' s' ∗
        jump tgt' tgtArgs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit tgtMb.addr cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.br rn) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      arm64V4Arch.emitLeak lm (.switchArm blkId idx) ∗
      jump tgt (envGetList (pushed ++ env) argVars)) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEff onExit pc cont := by
  simp only [checkBranchTarget] at hChkTgt
  cases hmb : mcfg.blocks[tgt]? with
  | none => rw [hmb] at hChkTgt; simp at hChkTgt
  | some tgtMb =>
      rw [hmb] at hChkTgt
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChkTgt
      rcases hChkTgt with ⟨⟨⟨⟨hAddr, hSpOff⟩, hSaved⟩, hRetSt⟩, hArgs⟩
      have hSavedEq := arm64SavedMapEq_sound hSaved
      have hRetEq := savedLocState_beq_sound hRetSt
      let s' := arm64ApplyRegs (MachineRegs.ofState s) s
      have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l :=
        arm64ApplyRegs_ofState_readLoc s
      have hMatchShift : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          (LocMap.shift st.locMap pushed.length) (pushed ++ env) s' := by
        intro l v hl
        rw [hReadEq]
        exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          st.locMap env pushed s hMatch l v hl
      refine pure_step_bind (useTpidr := useTpidr) (nextPc := expectedPc) (rb' := MachineRegs.ofState s)
        (by rw [← hPc]; rfl) rfl
        (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0) ?_
      rw [← hAddr]
      refine Entails.trans ?_ (hJump tgt (envGetList (pushed ++ env) argVars) tgtMb
        (tr ++ [.pc pc]) s' hMem hmb)
      refine Entails.trans
        (Q := arm64V4Arch.emitLeak lm (.switchArm blkId idx) ∗
          (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
            (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc]) ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
            jump tgt (envGetList (pushed ++ env) argVars)))
        (Entails.of_eq (by sep_perm))
        (Entails.trans (sepConj_elim_right _ _) (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
      rw [← hSavedEq, ← hRetEq, ← hSpOff,
        ← preservedMap_interp_congr hReadEq, ← retAddrRes_congr hReadEq]
      exact stepRel_intro (checkTargetArgs_sound hMatchShift hArgs)
        (by rw [arm64ApplyRegs_ofState_sp, hSp]) (by rw [arm64ApplyRegs_tpidr, hTls])

private theorem matchArm64SwitchOps_empty {scrut : VarId} {hasDefault : Bool} {ops : List Op}
    (h : matchArm64SwitchOps scrut hasDefault ops = some .empty) : ops = [] := by
  unfold matchArm64SwitchOps at h
  split at h
  · cases h
  · unfold matchArm64SwitchTableOps at h
    split at h
    · rfl
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h <;> cases h
        · cases h
    · cases h

private theorem matchArm64SwitchOps_stride {scrut : VarId} {hasDefault : Bool} {ops : List Op}
    {anchor : Arm64SwitchAddr} {shift tgtVar scrutVar pushed : Nat}
    (h : matchArm64SwitchOps scrut hasDefault ops =
      some (.stride anchor shift tgtVar scrutVar pushed)) :
    matchArm64SwitchStrideOps scrut ops = some (anchor, shift, tgtVar, scrutVar, pushed) := by
  unfold matchArm64SwitchOps at h
  split at h
  · rename_i a' sh' tv' sv' p' hSt
    simp only [Option.some.injEq, Arm64SwitchSpec.stride.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact hSt
  · unfold matchArm64SwitchTableOps at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h <;> cases h
        · cases h
    · cases h

private theorem matchArm64SwitchOps_table {scrut : VarId} {hasDefault : Bool} {ops : List Op}
    {initAddr : Arm64SwitchAddr} {restAddrs : List Arm64SwitchAddr}
    {startIdx tgtVar scrutVar pushed : Nat}
    (h : matchArm64SwitchOps scrut hasDefault ops =
      some (.table initAddr restAddrs startIdx tgtVar scrutVar pushed)) :
    matchArm64SwitchTableOps scrut hasDefault ops =
      some (.table initAddr restAddrs startIdx tgtVar scrutVar pushed) := by
  unfold matchArm64SwitchOps at h
  split at h
  · cases h
  · exact h

private theorem matchArm64SwitchStrideOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    {scrut : VarId} {ops : List Op} {anchor : Arm64SwitchAddr}
    {shift tgtVar scrutVar pushed : Nat} {symBase : BitVec 64}
    {env : List Val} {scBv tgtBv : BitVec 64}
    (k : List Val → AtomSep.SepProp)
    (hStride : matchArm64SwitchStrideOps scrut ops = some (anchor, shift, tgtVar, scrutVar, pushed))
    (hSym : ∀ sym, arm64SwitchUsesSym ops sym = true → envCtx.symAddr sym = symBase)
    (hScrut : envGet env scrutVar = .int .w64 scBv)
    (hTgt : envGet env tgtVar = .int .w64 tgtBv) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushedVals : List Val,
        ⌜pushedVals.length = pushed ∧
         tgtBv = anchor.evalWithBase symBase + BitVec.ofNat 64 (scBv.toNat <<< shift) ∧
         envGet (pushedVals ++ env) scrut = .int .w64 scBv⌝ ∗
        k (pushedVals ++ env) := by
  unfold matchArm64SwitchStrideOps at hStride
  split at hStride
  · rename_i anchorOp scArg tgtArg
    cases hOf : Arm64SwitchAddr.ofPureOp? anchorOp with
    | none => simp only [hOf] at hStride; cases hStride
    | some a' =>
      simp only [hOf] at hStride
      split at hStride
      · rename_i hBds
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBds
        rcases hBds with ⟨⟨hScGe, hTgtGe⟩, hScEq⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hStride
        rcases hStride with ⟨hAEq, rfl, rfl, rfl, rfl⟩
        subst hAEq
        have hOpEq := Arm64SwitchAddr.ofPureOp?_toPureOp hOf
        have hAnchorEq : a'.eval envCtx.symAddr = a'.evalWithBase symBase := by
          refine Arm64SwitchAddr.eval_eq_evalWithBase fun sym hs => hSym sym ?_
          simp only [arm64SwitchUsesSym, List.any_cons, hOpEq,
            Arm64SwitchAddr.usesSym_of_op hs, Bool.true_or]
        have hTgtSub : tgtArg = (tgtArg - 2) + 2 := Nat.eq_add_of_sub_eq hTgtGe rfl
        have hScSub : scrut = (scrut - 3) + 3 := Nat.eq_add_of_sub_eq hScGe rfl
        rw [hOpEq, hScEq, hTgtSub]
        let e1 : List Val := .int .w64 (a'.eval envCtx.symAddr) :: env
        have hEv2 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (.bin .add .w64) (envGetList e1 [0, scrut - 3 + 1]) =
            .int .w64 (a'.eval envCtx.symAddr + scBv) := by
          have hSc1 : envGet e1 (scrut - 3 + 1) = .int .w64 scBv := hScrut
          simp only [envGetList, List.map, hSc1, evalCorePureOp, evalBinOp, argAt]
          rfl
        let e2 : List Val := .int .w64 (a'.eval envCtx.symAddr + scBv) :: e1
        have hEv3 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (.cmp .eq .w64) (envGetList e2 [tgtArg - 2 + 2, 0]) =
            .bool (tgtBv == a'.eval envCtx.symAddr + scBv) := by
          have hTgt2 : envGet e2 (tgtArg - 2 + 2) = .int .w64 tgtBv := hTgt
          simp only [envGetList, List.map, hTgt2, evalCorePureOp, evalCmpPred, argAt]
          rfl
        let pv : List Val :=
          [.bool (tgtBv == a'.eval envCtx.symAddr + scBv),
           .int .w64 (a'.eval envCtx.symAddr + scBv),
           .int .w64 (a'.eval envCtx.symAddr)]
        dsimp only [e1, e2] at hEv2 hEv3
        simp only [wpOps, Arm64SwitchAddr.wpOp_toPureOp]
        simp only [wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, hEv2, hEv3, v4_sepConj, v4_pure]
        change (⌜(envGet (pv ++ env) 0).asBool = true⌝ ∗ k (pv ++ env)) ⊢ _
        simp only [pv, envGet, List.cons_append, List.getD_cons_zero, Val.asBool]
        refine pure_sepConj_elim_left fun hEqBv => ?_
        have hEq : tgtBv = a'.eval envCtx.symAddr + scBv := beq_iff_eq.mp hEqBv
        refine exists_intro' pv (pure_sepConj_intro_left ?_ Entails.rfl)
        refine ⟨rfl, ?_, ?_⟩
        · rw [hEq, hAnchorEq]
          have h0 : BitVec.ofNat 64 (scBv.toNat <<< 0) = scBv := by simp
          rw [h0]
        · rw [hScSub]; exact (envGet_append_right pv env (scrut - 3)).trans hScrut
      · cases hStride
  · rename_i anchorOp shBv scArg tgtArg
    cases hOf : Arm64SwitchAddr.ofPureOp? anchorOp with
    | none => simp only [hOf] at hStride; cases hStride
    | some a' =>
      simp only [hOf] at hStride
      split at hStride
      · rename_i hBds
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBds
        rcases hBds with ⟨⟨⟨⟨_, hShLt⟩, hScGe⟩, hTgtGe⟩, hScEq⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hStride
        rcases hStride with ⟨hAEq, rfl, rfl, rfl, rfl⟩
        subst hAEq
        have hOpEq := Arm64SwitchAddr.ofPureOp?_toPureOp hOf
        have hAnchorEq : a'.eval envCtx.symAddr = a'.evalWithBase symBase := by
          refine Arm64SwitchAddr.eval_eq_evalWithBase fun sym hs => hSym sym ?_
          simp only [arm64SwitchUsesSym, List.any_cons, hOpEq,
            Arm64SwitchAddr.usesSym_of_op hs, Bool.true_or]
        have hTgtSub : tgtArg = (tgtArg - 4) + 4 := Nat.eq_add_of_sub_eq hTgtGe rfl
        have hScSub : scrut = (scrut - 5) + 5 := Nat.eq_add_of_sub_eq hScGe rfl
        rw [hOpEq, hScEq, hTgtSub]
        let e1 : List Val := .int .w64 (a'.eval envCtx.symAddr) :: env
        have hEv2 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (.const .w64 shBv) (envGetList e1 []) = .int .w64 shBv := rfl
        let e2 : List Val := .int .w64 shBv :: e1
        have hEv3 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (.bin .shl .w64) (envGetList e2 [scrut - 5 + 2, 0]) =
            .int .w64 (scBv <<< shBv.toNat) := by
          have hSc2 : envGet e2 (scrut - 5 + 2) = .int .w64 scBv := hScrut
          have h0 : envGet e2 0 = .int .w64 shBv := rfl
          simp only [envGetList, List.map, hSc2, h0, evalCorePureOp, evalBinOp, argAt,
            List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, W.bits, Nat.mod_eq_of_lt hShLt]
        let e3 : List Val := .int .w64 (scBv <<< shBv.toNat) :: e2
        have hEv4 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (.bin .add .w64) (envGetList e3 [2, 0]) =
            .int .w64 (a'.eval envCtx.symAddr + (scBv <<< shBv.toNat)) := rfl
        let e4 : List Val := .int .w64 (a'.eval envCtx.symAddr + (scBv <<< shBv.toNat)) :: e3
        have hEv5 : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (.cmp .eq .w64) (envGetList e4 [tgtArg - 4 + 4, 0]) =
            .bool (tgtBv == a'.eval envCtx.symAddr + (scBv <<< shBv.toNat)) := by
          have hTgt4 : envGet e4 (tgtArg - 4 + 4) = .int .w64 tgtBv := hTgt
          simp only [envGetList, List.map, hTgt4, evalCorePureOp, evalCmpPred, argAt]
          rfl
        let pv : List Val :=
          [.bool (tgtBv == a'.eval envCtx.symAddr + (scBv <<< shBv.toNat)),
           .int .w64 (a'.eval envCtx.symAddr + (scBv <<< shBv.toNat)),
           .int .w64 (scBv <<< shBv.toNat),
           .int .w64 shBv,
           .int .w64 (a'.eval envCtx.symAddr)]
        dsimp only [e1, e2, e3, e4] at hEv2 hEv3 hEv4 hEv5
        simp only [wpOps, Arm64SwitchAddr.wpOp_toPureOp]
        simp only [wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
          hEv2, hEv3, hEv4, hEv5, v4_sepConj, v4_pure]
        change (⌜(envGet (pv ++ env) 0).asBool = true⌝ ∗ k (pv ++ env)) ⊢ _
        simp only [pv, envGet, List.cons_append, List.getD_cons_zero, Val.asBool]
        refine pure_sepConj_elim_left fun hEqBv => ?_
        have hEq : tgtBv = a'.eval envCtx.symAddr + (scBv <<< shBv.toNat) := beq_iff_eq.mp hEqBv
        refine exists_intro' pv (pure_sepConj_intro_left ?_ Entails.rfl)
        refine ⟨rfl, ?_, ?_⟩
        · rw [hEq, hAnchorEq, bv64_shiftLeft_eq_ofNat]
        · rw [hScSub]; exact (envGet_append_right pv env (scrut - 5)).trans hScrut
      · cases hStride
  · cases hStride

/-- Full effect-aware soundness theorem for `checkArm64SwitchTerm`, parameterized by `useTpidr`
    (both `.erased` and `.traced`, arbitrary `onExit`, supporting both stride and explicit
    `select` jump tables). -/
theorem checkArm64SwitchTerm_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc symBase : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState
      symBase insn st ops term = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSym : ∀ sym, arm64SwitchUsesSym ops sym = true → envCtx.symAddr sym = symBase)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
       (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEff onExit tgtMb.addr cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
    (arm64L0MachineOpt useTpidr).wpAtEff onExit pc cont := by
  cases insn with
  | br rn =>
    cases term with
    | switch scrut arms defTgt =>
      simp only [checkArm64SwitchTerm] at hChk
      cases hLoc : arm64GprLoc? rn with
      | none => simp only [hLoc] at hChk; cases hChk
      | some rnLoc =>
        simp only [hLoc] at hChk
        cases hSpec : matchArm64SwitchOps scrut defTgt.isSome ops with
        | none => simp only [hSpec] at hChk; cases hChk
        | some spec =>
          simp only [hSpec] at hChk
          cases spec with
          | empty =>
            simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hChk
            rcases hChk with ⟨hArmsNil, hDefNone⟩
            subst hArmsNil; subst hDefNone
            have hOpsNil := matchArm64SwitchOps_empty hSpec
            subst hOpsNil
            simp only [wpOps, wpTerm, List.getElem?_nil, v4_pure]
            refine Entails.trans (Q := ⌜False⌝ ∗ _) (Entails.of_eq (by sep_perm))
              (pure_sepConj_elim_left False.elim)
          | stride anchor shift tgtVar scrutVar pushed =>
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
              beq_iff_eq] at hChk
            rcases hChk with ⟨⟨⟨⟨hDefNone, _⟩, hTgtLu⟩, hScGpr⟩, hArmsChk⟩
            subst hDefNone
            refine elim_stepRel4 fun hMatch hSp hTls => ?_
            rcases arm64HasGprVar_sound hMatch hScGpr with ⟨scBv, hScVal⟩
            have hTgtVal : envGet env tgtVar = .int .w64 ((MachineRegs.ofState s).readReg64 rn) := by
              rw [← hMatch rnLoc tgtVar hTgtLu]
              exact readReg64_of_readLoc_gpr s rn rnLoc hLoc
            have hStride := matchArm64SwitchOps_stride hSpec
            have hStrideWp := matchArm64SwitchStrideOps_wp lm envCtx cfg fs.ab onExit
              (fun env' => wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
                (.switch scrut arms none) env')
              hStride hSym hScVal hTgtVal
            refine Entails.trans
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ hStrideWp))))))) ?_
            simp only [sepExists_sepConj_right]; apply sepExists_elim; intro pushedVals
            refine Entails.trans
              (Q := ⌜pushedVals.length = pushed ∧
                     (MachineRegs.ofState s).readReg64 rn =
                       anchor.evalWithBase symBase + BitVec.ofNat 64 (scBv.toNat <<< shift) ∧
                     envGet (pushedVals ++ env) scrut = .int .w64 scBv⌝ ∗
                (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.br rn) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                  wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
                    (.switch scrut arms none) (pushedVals ++ env)))
              (Entails.of_eq (by sep_perm))
              (pure_sepConj_elim_left fun ⟨hPushLen, hRnPc, hScPost⟩ => ?_)
            simp only [wpTerm, hScPost, Val.asNat, v4_sepConj, v4_pure]
            cases hArm : arms[scBv.toNat]? with
            | none =>
              dsimp only
              refine Entails.trans (Q := ⌜False⌝ ∗ _) (Entails.of_eq (by sep_perm))
                (pure_sepConj_elim_left False.elim)
            | some armPair =>
              rcases armPair with ⟨tgt, argVars⟩
              dsimp only
              have hChkTgt := checkSwitchStrideArms_getElem? hArmsChk hArm
              simp only [Nat.zero_add] at hChkTgt
              rw [← hPushLen] at hChkTgt
              have hMem : tgt ∈ termTargets (.switch scrut arms none) := by
                simp only [termTargets, List.append_nil, List.mem_map]
                exact ⟨(tgt, argVars), List.mem_of_getElem? hArm, rfl⟩
              exact arm64_switch_br_step useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
                blkId pc (anchor.evalWithBase symBase + BitVec.ofNat 64 (scBv.toNat <<< shift))
                rn st cfg fs onExit jump cont env pushedVals tr s scBv.toNat
                (.switch scrut arms none) tgt argVars hMatch hSp hTls hRnPc hChkTgt hMem hJump
          | table initAddr restAddrs startIdx tgtVar scrutVar pushed =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
            rcases hChk with ⟨⟨⟨hLenBound, hTgtLu⟩, hScGpr⟩, hTableArmsChk⟩
            refine elim_stepRel4 fun hMatch hSp hTls => ?_
            rcases arm64HasGprVar_sound hMatch hScGpr with ⟨scBv, hScVal⟩
            have hTgtVal : envGet env tgtVar = .int .w64 ((MachineRegs.ofState s).readReg64 rn) := by
              rw [← hMatch rnLoc tgtVar hTgtLu]
              exact readReg64_of_readLoc_gpr s rn rnLoc hLoc
            have hTableSpec := matchArm64SwitchOps_table hSpec
            unfold matchArm64SwitchTableOps at hTableSpec
            split at hTableSpec
            · cases hTableSpec
            · rename_i initOp restOps
              cases hInitOf : Arm64SwitchAddr.ofPureOp? initOp with
              | none => simp only [hInitOf] at hTableSpec; cases hTableSpec
              | some ia =>
                simp only [hInitOf] at hTableSpec
                split at hTableSpec
                · rename_i hScGe
                  have hScGe' : restOps.length ≤ scrut := of_decide_eq_true hScGe
                  cases hTail : matchArm64SwitchTableTail (scrut - restOps.length)
                      (if defTgt.isSome then 0 else 1) 1 restOps with
                  | none => simp only [hTail] at hTableSpec; cases hTableSpec
                  | some res =>
                    rcases res with ⟨ra, tv, tp⟩
                    simp only [hTail] at hTableSpec
                    split at hTableSpec
                    · rename_i hTpEq
                      simp only [beq_iff_eq] at hTpEq
                      simp only [Option.some.injEq, Arm64SwitchSpec.table.injEq] at hTableSpec
                      rcases hTableSpec with ⟨hIaEq, rfl, rfl, rfl, rfl, rfl⟩
                      subst hIaEq
                      have hInitOpEq := Arm64SwitchAddr.ofPureOp?_toPureOp hInitOf
                      have hInitSym : ia.eval envCtx.symAddr = ia.evalWithBase symBase := by
                        refine Arm64SwitchAddr.eval_eq_evalWithBase fun sym hs => hSym sym ?_
                        simp only [arm64SwitchUsesSym, List.any_cons, hInitOpEq,
                          Arm64SwitchAddr.usesSym_of_op hs, Bool.true_or]
                      have hRestSyms : ∀ a ∈ ra,
                          a.eval envCtx.symAddr = a.evalWithBase symBase := by
                        intro a ha
                        refine Arm64SwitchAddr.eval_eq_evalWithBase fun sym hs => hSym sym ?_
                        have hInRest := matchArm64SwitchTableTail_syms hTail a ha sym hs
                        simp only [arm64SwitchUsesSym, List.any_cons] at hInRest ⊢
                        simp [hInRest]
                      have hStartBound : (if defTgt.isSome then 0 else 1) + ra.length < 2 ^ 64 := by
                        cases defTgt with
                        | none =>
                          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                            Bool.and_eq_true, beq_iff_eq] at hTableArmsChk ⊢
                          have hLen := checkSwitchTableArms_length hTableArmsChk.2
                          simp only [List.length_cons] at hLen; omega
                        | some _ =>
                          simp only [Option.isSome_some, ↓reduceIte, Bool.and_eq_true,
                            beq_iff_eq] at hTableArmsChk ⊢
                          have hLen := checkSwitchTableArms_length hTableArmsChk.2
                          omega
                      have hTableWp :
                          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (.pure initOp [] :: restOps) env
                            (fun env' => wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
                              (.switch scrut arms defTgt) env') ⊢
                          ∃ₛ pushedVals : List Val,
                            ⌜pushedVals.length = tp ∧
                             (MachineRegs.ofState s).readReg64 rn =
                               (if (if defTgt.isSome then 0 else 1) ≤ scBv.toNat ∧
                                   scBv.toNat < (if defTgt.isSome then 0 else 1) + ra.length then
                                 (ra.getD (scBv.toNat - (if defTgt.isSome then 0 else 1))
                                   (.const 0#64)).eval envCtx.symAddr
                                else ia.eval envCtx.symAddr) ∧
                             envGet (pushedVals ++ env) scrut = .int .w64 scBv⌝ ∗
                            wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
                              (.switch scrut arms defTgt) (pushedVals ++ env) := by
                        rw [hInitOpEq]
                        simp only [wpOps, Arm64SwitchAddr.wpOp_toPureOp]
                        have hTailWp := matchArm64SwitchTableTail_wp lm envCtx cfg fs.ab onExit
                          (fun env' => wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
                            (.switch scrut arms defTgt) env')
                          (prefixEnv := [.int .w64 (ia.eval envCtx.symAddr)])
                          (accBv := ia.eval envCtx.symAddr)
                          hTail rfl rfl hScVal hTgtVal hStartBound
                        refine Entails.trans hTailWp (sepExists_elim fun pushedVals => ?_)
                        refine pure_sepConj_elim_left fun ⟨hPLen, hTgtEq⟩ => ?_
                        refine exists_intro' pushedVals (pure_sepConj_intro_left ?_ Entails.rfl)
                        refine ⟨hPLen, hTgtEq, ?_⟩
                        have hScEq : scrut = (scrut - restOps.length) + pushedVals.length := by
                          rw [hPLen, hTpEq]; exact (Nat.sub_add_cancel hScGe').symm
                        rw [hScEq]
                        exact (envGet_append_right pushedVals env _).trans hScVal
                      refine Entails.trans
                        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                            (sepConj_mono_right _ hTableWp))))))) ?_
                      simp only [sepExists_sepConj_right]; apply sepExists_elim; intro pushedVals
                      refine Entails.trans
                        (Q := ⌜pushedVals.length = tp ∧
                               (MachineRegs.ofState s).readReg64 rn =
                                 (if (if defTgt.isSome then 0 else 1) ≤ scBv.toNat ∧
                                     scBv.toNat < (if defTgt.isSome then 0 else 1) + ra.length then
                                   (ra.getD (scBv.toNat - (if defTgt.isSome then 0 else 1))
                                     (.const 0#64)).eval envCtx.symAddr
                                  else ia.eval envCtx.symAddr) ∧
                               envGet (pushedVals ++ env) scrut = .int .w64 scBv⌝ ∗
                          (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc (.br rn) ∗
                            arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                            wpTerm arm64V4Arch lm envCtx blkId jump post tailPost
                              (.switch scrut arms defTgt) (pushedVals ++ env)))
                        (Entails.of_eq (by sep_perm))
                        (pure_sepConj_elim_left fun ⟨hPushLen, hRnPc, hScPost⟩ => ?_)
                      simp only [wpTerm, hScPost, Val.asNat, v4_sepConj, v4_pure]
                      cases defTgt with
                      | none =>
                        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hRnPc
                        simp only [Bool.and_eq_true, beq_iff_eq] at hTableArmsChk
                        rcases hTableArmsChk with ⟨_, hArmsChk⟩
                        cases hArm : arms[scBv.toNat]? with
                        | none =>
                          dsimp only
                          refine Entails.trans (Q := ⌜False⌝ ∗ _) (Entails.of_eq (by sep_perm))
                            (pure_sepConj_elim_left False.elim)
                        | some armPair =>
                          rcases armPair with ⟨tgt, argVars⟩
                          dsimp only
                          rcases checkSwitchTableArms_getElem? hArmsChk hArm with ⟨a, hAGet, hChkTgt⟩
                          rw [← hPushLen] at hChkTgt
                          have hLenEq := checkSwitchTableArms_length hArmsChk
                          have hIdxLt : scBv.toNat < (ia :: ra).length := by
                            rw [hLenEq]
                            exact (List.getElem?_eq_some_iff.mp hArm).1
                          have hPcEq : (MachineRegs.ofState s).readReg64 rn = a.evalWithBase symBase := by
                            cases hIdx : scBv.toNat with
                            | zero =>
                              rw [hIdx] at hAGet hRnPc
                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hAGet
                              subst hAGet
                              split at hRnPc
                              · omega
                              · exact hRnPc.trans hInitSym
                            | succ k =>
                              rw [hIdx] at hAGet hRnPc hIdxLt
                              simp only [List.getElem?_cons_succ] at hAGet
                              simp only [List.length_cons] at hIdxLt
                              split at hRnPc
                              · have hGetD : ra.getD (k + 1 - 1) (.const 0#64) = a := by
                                  simp [List.getD_eq_getElem?_getD, hAGet]
                                rw [hGetD] at hRnPc
                                exact hRnPc.trans (hRestSyms a (List.mem_of_getElem? hAGet))
                              · omega
                          have hMem : tgt ∈ termTargets (.switch scrut arms none) := by
                            simp only [termTargets, List.append_nil, List.mem_map]
                            exact ⟨(tgt, argVars), List.mem_of_getElem? hArm, rfl⟩
                          exact arm64_switch_br_step useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
                            blkId pc (a.evalWithBase symBase) rn st cfg fs onExit jump cont env pushedVals tr s
                            scBv.toNat (.switch scrut arms none) tgt argVars
                            hMatch hSp hTls hPcEq hChkTgt hMem hJump
                      | some defPair =>
                        rcases defPair with ⟨defBlk, defArgs⟩
                        simp only [Option.isSome_some, ↓reduceIte] at hRnPc
                        simp only [Bool.and_eq_true, beq_iff_eq] at hTableArmsChk
                        rcases hTableArmsChk with ⟨⟨_, hDefChk⟩, hArmsChk⟩
                        have hLenEq := checkSwitchTableArms_length hArmsChk
                        cases hArm : arms[scBv.toNat]? with
                        | some armPair =>
                          rcases armPair with ⟨tgt, argVars⟩
                          dsimp only
                          rcases checkSwitchTableArms_getElem? hArmsChk hArm with ⟨a, hAGet, hChkTgt⟩
                          rw [← hPushLen] at hChkTgt
                          have hIdxLt : scBv.toNat < ra.length := by
                            rw [hLenEq]
                            exact (List.getElem?_eq_some_iff.mp hArm).1
                          have hPcEq : (MachineRegs.ofState s).readReg64 rn = a.evalWithBase symBase := by
                            split at hRnPc
                            · have hGetD : ra.getD (scBv.toNat - 0) (.const 0#64) = a := by
                                simp [List.getD_eq_getElem?_getD, hAGet]
                              rw [hGetD] at hRnPc
                              exact hRnPc.trans (hRestSyms a (List.mem_of_getElem? hAGet))
                            · omega
                          have hMem : tgt ∈ termTargets (.switch scrut arms (some (defBlk, defArgs))) := by
                            simp only [termTargets, List.mem_append, List.mem_map]
                            exact Or.inl ⟨(tgt, argVars), List.mem_of_getElem? hArm, rfl⟩
                          exact arm64_switch_br_step useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
                            blkId pc (a.evalWithBase symBase) rn st cfg fs onExit jump cont env pushedVals tr s
                            scBv.toNat (.switch scrut arms (some (defBlk, defArgs))) tgt argVars
                            hMatch hSp hTls hPcEq hChkTgt hMem hJump
                        | none =>
                          dsimp only
                          rw [← hPushLen] at hDefChk
                          have hGe : ra.length ≤ scBv.toNat := by
                            rw [hLenEq]
                            exact List.getElem?_eq_none_iff.mp hArm
                          have hPcEq : (MachineRegs.ofState s).readReg64 rn = ia.evalWithBase symBase := by
                            split at hRnPc
                            · omega
                            · exact hRnPc.trans hInitSym
                          have hMem : defBlk ∈ termTargets (.switch scrut arms (some (defBlk, defArgs))) := by
                            simp [termTargets]
                          exact arm64_switch_br_step useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
                            blkId pc (ia.evalWithBase symBase) rn st cfg fs onExit jump cont env pushedVals tr s
                            scBv.toNat (.switch scrut arms (some (defBlk, defArgs))) defBlk defArgs
                            hMatch hSp hTls hPcEq hDefChk hMem hJump
                    · cases hTableSpec
                · cases hTableSpec
            · cases hTableSpec
    | br _ _ | condBr _ _ _ _ _ | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable =>
      simp [checkArm64SwitchTerm] at hChk
  | _ => simp [checkArm64SwitchTerm] at hChk

/-- `useTpidr = true` specialization of `checkArm64SwitchTerm_soundOpt`. -/
theorem checkArm64SwitchTerm_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc symBase : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hChk : checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState
      symBase insn st ops term = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSym : ∀ sym, arm64SwitchUsesSym ops sym = true → envCtx.symAddr sym = symBase)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
       (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      arm64L0Machine.wpAtEff onExit tgtMb.addr cont) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
    arm64L0Machine.wpAtEff onExit pc cont :=
  checkArm64SwitchTerm_soundOpt true lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
    blkId pc symBase insn st ops term hChk envCtx cfg fs post tailPost onExit jump cont env tr s
    hSym hJump

/-- Parameterized fixed-address (`Arm64SwitchAddr.const` only) corollary of
    `checkArm64SwitchTerm_soundOpt`, yielding `Arm64TermSimOkOpt` directly for all `envCtx`. -/
theorem checkArm64SwitchTerm_const_soundOpt (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hNoSym : ∀ sym, arm64SwitchUsesSym ops sym = false)
    (hChk : checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState
      0#64 insn st ops term = true) :
    Arm64TermSimOkOpt useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId pc insn st ops term := by
  intro envCtx cfg fs post tailPost onExit jump cont env tr s hJump _
  exact checkArm64SwitchTerm_soundOpt useTpidr lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
    blkId pc 0#64 insn st ops term hChk envCtx cfg fs post tailPost onExit jump cont env tr s
    (fun sym h => by rw [hNoSym sym] at h; cases h) hJump

/-- Fixed-address (`Arm64SwitchAddr.const` only) corollary of `checkArm64SwitchTerm_sound`,
    yielding `Arm64TermSimOk` directly for all `envCtx`. -/
theorem checkArm64SwitchTerm_const_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (pc : BitVec 64) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (hNoSym : ∀ sym, arm64SwitchUsesSym ops sym = false)
    (hChk : checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState
      0#64 insn st ops term = true) :
    Arm64TermSimOk lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId pc insn st ops term :=
  checkArm64SwitchTerm_const_soundOpt true lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
    blkId pc insn st ops term hNoSym hChk

/-- Generic base-shift lemma for `checkBranchTarget` between any two CFGs whose block addresses
    differ by `+ base`. -/
theorem checkBranchTarget_shiftBase_gen (base : BitVec 64)
    (mcfg0 mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState)
    (expectedOff : BitVec 64) (tgt : BlockId) (argVars : List VarId)
    (hBlocks : ∀ (b : BlockId), mcfg.blocks[b]? =
      mcfg0.blocks[b]?.map fun (mb : MachBlock Instr) => { mb with addr := base + mb.addr })
    (h : checkBranchTarget mcfg0 entryLocs blkSpOff blkSaved blkRetState
      locMap st expectedOff tgt argVars = true) :
    checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState
      locMap st (base + expectedOff) tgt argVars = true := by
  simp only [checkBranchTarget, hBlocks tgt] at h ⊢
  cases hMb : mcfg0.blocks[tgt]? with
  | none => simp only [hMb] at h; cases h
  | some mb =>
      simp only [hMb, Option.map_some, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rcases h with ⟨⟨⟨⟨hAddr, hSp⟩, hSav⟩, hRet⟩, hArgs⟩
      exact ⟨⟨⟨⟨by rw [hAddr], hSp⟩, hSav⟩, hRet⟩, hArgs⟩

private theorem checkSwitchStrideArms_shiftBase (base : BitVec 64)
    (mcfg0 mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState)
    (anchorOff : BitVec 64) (shift : Nat)
    (hBlocks : ∀ (b : BlockId), mcfg.blocks[b]? =
      mcfg0.blocks[b]?.map fun (mb : MachBlock Instr) => { mb with addr := base + mb.addr }) :
    ∀ (startIdx : Nat) (arms : List (BlockId × List VarId)),
      checkSwitchStrideArms mcfg0 entryLocs blkSpOff blkSaved blkRetState
        locMap st anchorOff shift startIdx arms = true →
      checkSwitchStrideArms mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st (base + anchorOff) shift startIdx arms = true
  | _, [], _ => rfl
  | i, (tgt, argVars) :: rest, h => by
      simp only [checkSwitchStrideArms, Bool.and_eq_true] at h ⊢
      refine ⟨?_, checkSwitchStrideArms_shiftBase base mcfg0 mcfg entryLocs blkSpOff blkSaved
        blkRetState locMap st anchorOff shift hBlocks (i + 1) rest h.2⟩
      rw [BitVec.add_assoc]
      exact checkBranchTarget_shiftBase_gen base mcfg0 mcfg entryLocs blkSpOff blkSaved
        blkRetState locMap st (anchorOff + BitVec.ofNat 64 (i <<< shift)) tgt argVars hBlocks h.1

private theorem checkSwitchTableArms_shiftBase (base : BitVec 64)
    (mcfg0 mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState)
    (hBlocks : ∀ (b : BlockId), mcfg.blocks[b]? =
      mcfg0.blocks[b]?.map fun (mb : MachBlock Instr) => { mb with addr := base + mb.addr }) :
    ∀ (addrs : List Arm64SwitchAddr) (arms : List (BlockId × List VarId)),
      addrs.all Arm64SwitchAddr.isSym = true →
      checkSwitchTableArms mcfg0 entryLocs blkSpOff blkSaved blkRetState
        locMap st 0#64 addrs arms = true →
      checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState
        locMap st base addrs arms = true
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by simp [checkSwitchTableArms] at h
  | [], _ :: _, _, h => by simp [checkSwitchTableArms] at h
  | a :: addrsRest, (tgt, argVars) :: rest, hSyms, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hSyms
      simp only [checkSwitchTableArms, Bool.and_eq_true] at h ⊢
      refine ⟨?_, checkSwitchTableArms_shiftBase base mcfg0 mcfg entryLocs blkSpOff blkSaved
        blkRetState locMap st hBlocks addrsRest rest hSyms.2 h.2⟩
      rw [← Arm64SwitchAddr.evalWithBase_shift base hSyms.1]
      exact checkBranchTarget_shiftBase_gen base mcfg0 mcfg entryLocs blkSpOff blkSaved
        blkRetState locMap st (a.evalWithBase 0#64) tgt argVars hBlocks h.1

/-- Base-shift lemma for `checkArm64SwitchTerm`: a relocatable switch checked at `0#64`
    remains valid when shifted to any symbolic placement `base`. -/
theorem checkArm64SwitchTerm_shiftBase (base : BitVec 64)
    (mcfg0 mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (hBlocks : ∀ (b : BlockId), mcfg.blocks[b]? =
      mcfg0.blocks[b]?.map fun (mb : MachBlock Instr) => { mb with addr := base + mb.addr })
    (hReloc : match term with
      | .switch scrut _ defTgt => arm64SwitchIsRelocatable scrut defTgt.isSome ops = true
      | _ => True)
    (hChk : checkArm64SwitchTerm mcfg0 entryLocs blkSpOff blkSaved blkRetState
      0#64 insn st ops term = true) :
    checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState
      base insn st ops term = true := by
  cases insn with
  | br rn =>
    cases term with
    | switch scrut arms defTgt =>
      simp only [checkArm64SwitchTerm] at hChk ⊢
      cases hLoc : arm64GprLoc? rn with
      | none => simp only [hLoc] at hChk; cases hChk
      | some rnLoc =>
        simp only [hLoc] at hChk ⊢
        simp only [arm64SwitchIsRelocatable] at hReloc
        cases hSpec : matchArm64SwitchOps scrut defTgt.isSome ops with
        | none => simp only [hSpec] at hChk; cases hChk
        | some spec =>
          simp only [hSpec] at hChk hReloc ⊢
          cases spec with
          | empty => exact hChk
          | stride anchor shift tgtVar scrutVar pushed =>
            simp only [Bool.and_eq_true] at hChk ⊢
            rcases hChk with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hArms⟩
            refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
            rw [← Arm64SwitchAddr.evalWithBase_shift base hReloc]
            exact checkSwitchStrideArms_shiftBase base mcfg0 mcfg entryLocs blkSpOff blkSaved
              blkRetState (LocMap.shift st.locMap pushed) st (anchor.evalWithBase 0#64) shift
              hBlocks 0 arms hArms
          | table initAddr restAddrs startIdx tgtVar scrutVar pushed =>
            simp only [Bool.and_eq_true] at hReloc hChk ⊢
            rcases hChk with ⟨⟨⟨h1, h2⟩, h3⟩, hArms⟩
            refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
            cases defTgt with
            | none =>
              simp only [Bool.and_eq_true] at hArms ⊢
              refine ⟨hArms.1, ?_⟩
              exact checkSwitchTableArms_shiftBase base mcfg0 mcfg entryLocs blkSpOff blkSaved
                blkRetState (LocMap.shift st.locMap pushed) st hBlocks (initAddr :: restAddrs) arms
                (by simp [hReloc.1, hReloc.2]) hArms.2
            | some defPair =>
              rcases defPair with ⟨defBlk, defArgs⟩
              simp only [Bool.and_eq_true] at hArms ⊢
              refine ⟨⟨hArms.1.1, ?_⟩, ?_⟩
              · rw [← Arm64SwitchAddr.evalWithBase_shift base hReloc.1]
                exact checkBranchTarget_shiftBase_gen base mcfg0 mcfg entryLocs blkSpOff blkSaved
                  blkRetState (LocMap.shift st.locMap pushed) st (initAddr.evalWithBase 0#64)
                  defBlk defArgs hBlocks hArms.1.2
              · exact checkSwitchTableArms_shiftBase base mcfg0 mcfg entryLocs blkSpOff blkSaved
                  blkRetState (LocMap.shift st.locMap pushed) st hBlocks restAddrs arms
                  hReloc.2 hArms.2
    | br _ _ | condBr _ _ _ _ _ | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable =>
      simp [checkArm64SwitchTerm] at hChk
  | _ => simp [checkArm64SwitchTerm] at hChk

end

end ProofLib.Arm64.V4
