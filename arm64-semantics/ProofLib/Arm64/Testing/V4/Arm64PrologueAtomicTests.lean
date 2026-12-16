/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.ISA.Decode
import ProofLib.Arm64.V4
import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomSynth

/-!
# ProofLib V4 AArch64 Prologue, Outline-Atomic, Island, & Syscall Regression Tests

Exercises six additive ProofLib V4 AArch64 backend capabilities against real
`Arm64.decode` instruction words across both `LeakModel.erased` and `LeakModel.traced`:

1. **Multi-SP-adjust assembly-kernel prologue & epilogue**:
   real `stp x29, x30, [sp, #-16]!`, `stp x19, x20, [sp, #-16]!`, `sub sp, sp, #32`,
   `adds`/`adcs`, `add sp, sp, #32`, `ldp x19, x20, [sp], #16`, `ldp x29, x30, [sp], #16`,
   `ret`; `scanMultiSpPrologue`, `scanMultiSpSavedLocs`, `PrologueShape.isValidArm64`,
   `PreservedMap` & `retAddrRes` (`x30` LR) spill/reload soundness, and end-to-end
   `L0 → L1` `Arm64Cert1` (`arm64_l0ToL1_sound_of_check_acyclic`).
2. **Outline-atomic `CallConv` (`outlineAtomicCallConv 2`) + zero-assumption traced `STXR`**:
   real `Arm64.decode` words (`0xC8007C3F`, `0xC8007C41`, plus `CONSTRAINED UNPREDICTABLE`
   negative `0xC8007C01`), `arm64DefaultCallConvTable.lookup ccIdOutlineAtomic2`,
   `arm64V4Arch.exclFuel`, and zero-assumption `checkArm64StxrInsn_eff_sound` directly on
   `AtomSep.Effects.WpAtEff` across `.erased` and `.traced`.
3. **Zero-assumption `IslandMachineBridge` (`arm64IslandMachineBridgeDitSafe`) + 3-input
   `simdSqadd16B` `.leakInputs` & fail-closed `fdivF64` `.varTime`**:
   `checkIsaIslandOp_sound` on `aese v0.16b, v1.16b` with `stepCond` and zero hooks,
   3-input `sqadd v0.16b, v1.16b, v2.16b` (`inLocs = [v1, v2, v0]`), and `.varTime` `fdiv`.
4. **Traced `SVC #0` `ctTraceOwn` threading**:
   real `svc #0` (`0xD4000001`), returning (`SYS_WRITE`) and exiting (`SYS_EXIT_GROUP`)
   syscalls through `arm64WpSyscall`, `arm64_step_svc_{noExit,exiting}_wp`, and
   `Arm64RulesCtrl` (`checkArm64Svc{NoExitInsn,ExitingTerm}_sound`).
5. **Exploded-flag `subs`/`sbcs` (`boolNot`), `mrs tpidr_el0`, and `udf` (`Term.unreachable`)**.
6. **Whole-atom bridge (`Arm64AtomBridge` / `Arm64AtomSynth`)**:
   `.PreIndex`/`.PostIndex` single-register `STR`/`LDR` spill/reload, `NoTpidr` lowering
   (`checkAtomNoTpidr`, `checkArm64AtomNoTpidr`, `insnUsesTpidr`,
   `Arm64AbiLowerSoundTermNoTpidr{,With}`), `BLR` indirect calls (`checkArm64AtomBlr`,
   `indCalls`, `synthArm64AtomL2`), and standalone `.adrpHi21` + `.ldst64Lo12` data references.

- **Layer / Role**: AArch64 V4 regression test suite (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.Arm64.V4
open AtomSep.IPM

namespace ProofLib.Arm64.Testing.V4.Arm64PrologueAtomicTests

private def x0r : Reg := .gpr 0#5
private def x1r : Reg := .gpr 1#5
private def x2r : Reg := .gpr 2#5
private def x3r : Reg := .gpr 3#5
private def x19r : Reg := .gpr 19#5
private def x20r : Reg := .gpr 20#5
private def x29r : Reg := .gpr 29#5
private def x30r : Reg := .gpr 30#5
private def v0r : VReg := 0#5
private def v1r : VReg := 1#5
private def v2r : VReg := 2#5

private def mkTestBlock (addr : BitVec 64) (insns : List Instr) : MachBlock Instr :=
  { addr := addr
    insns := insns
    staticPcs := (List.range insns.length).map fun i => addr + BitVec.ofNat 64 (4 * i) }

private def mkEntryState (cc : CallConv Arm64Loc) : Arm64StepState :=
  { locMap := @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs
    spOffset := 0
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp cc
    retState := .inReg }

private abbrev Cert1Sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr) (fn : V4Fn) (entryPc : BitVec 64) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryPc
      (L1ExitRel arm64L0Machine lm cfg cc fs post tailPost)

private def cc3In1Out : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false
private def cc4In1Out : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
private def cc2Vec1Vec : CallConv Arm64Loc := aapcs64CallConv 0 0 2 1 false
private def cc3Vec1Vec : CallConv Arm64Loc := aapcs64CallConv 0 0 3 1 false
private def ccSys7 : CallConv Arm64Loc :=
  mkArm64CallConv
    [Arm64Loc.x8, Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5]
    [] Arm64Loc.aapcs64Preserved 16 false

private def testCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [ (0, aapcs64Default), (1, cc3In1Out), (2, cc4In1Out),
      (3, cc2Vec1Vec), (4, cc3Vec1Vec), (5, ccSys7),
      (ccIdOutlineAtomic2, outlineAtomicCallConv 2),
      (ccIdOutlineAtomic3, outlineAtomicCallConv 3) ]

private theorem arm64Loc_decide_eq (a b : Arm64Loc) : decide (a = b) = arm64LocEq a b := by
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl]; simp [arm64LocEq]
  · rw [decide_eq_false h]
    cases hEq : arm64LocEq a b with
    | false => rfl
    | true =>
        simp only [arm64LocEq, beq_iff_eq] at hEq
        exact absurd (arm64LocIdx_inj hEq) h

/-! ## Section 1: Multi-SP-Adjust Prologue & Epilogue (Assembly-Kernel Style) -/

private def insnStpFpLr : Instr := .stp .W64 x29r x30r (.PreIndex .sp (0#64 - 16#64))
private def insnStp1920 : Instr := .stp .W64 x19r x20r (.PreIndex .sp (0#64 - 16#64))
private def insnSubSp32 : Instr := .addSubImm .W64 .SUB .sp .sp 32#12 false
private def insnAdds01  : Instr := .addSubShift .W64 .ADDS x0r x0r x1r .LSL 0
private def insnAdcs02  : Instr := .addSubCarry .W64 .ADDS x0r x0r x2r
private def insnAddSp32 : Instr := .addSubImm .W64 .ADD .sp .sp 32#12 false
private def insnLdp1920 : Instr := .ldp .W64 false x19r x20r (.PostIndex .sp 16#64)
private def insnLdpFpLr : Instr := .ldp .W64 false x29r x30r (.PostIndex .sp 16#64)
private def insnRet     : Instr := .ret x30r

-- Real `Arm64.decode` verification for the entire assembly-kernel instruction sequence.
theorem test_decode_kernel_prologue_epilogue :
    Arm64.decode 0xA9BF7BFD#32 = some insnStpFpLr ∧
    Arm64.decode 0xA9BF53F3#32 = some insnStp1920 ∧
    Arm64.decode 0xD10083FF#32 = some insnSubSp32 ∧
    Arm64.decode 0xAB010000#32 = some insnAdds01 ∧
    Arm64.decode 0xBA020000#32 = some insnAdcs02 ∧
    Arm64.decode 0x910083FF#32 = some insnAddSp32 ∧
    Arm64.decode 0xA8C153F3#32 = some insnLdp1920 ∧
    Arm64.decode 0xA8C17BFD#32 = some insnLdpFpLr ∧
    Arm64.decode 0xD65F03C0#32 = some insnRet := by
  decide +kernel

private def kernelInsns : List Instr :=
  [ insnStpFpLr, insnStp1920, insnSubSp32, insnAdds01, insnAdcs02,
    insnAddSp32, insnLdp1920, insnLdpFpLr, insnRet ]

private def kernelPrologue : PrologueShape := scanMultiSpPrologue kernelInsns

theorem test_kernel_prologue_shape :
    kernelPrologue.spAdjusts.length = 3 ∧
    kernelPrologue.totalFrameBytes = 64 ∧
    kernelPrologue.netDelta = -64 ∧
    kernelPrologue.isValidArm64 = true := by
  decide +kernel

theorem test_kernel_prologue_saved_locs :
    scanMultiSpSavedLocs kernelInsns =
      [(Arm64Loc.x29, -16), (Arm64Loc.x30, -8), (Arm64Loc.x19, -32), (Arm64Loc.x20, -24)] := rfl

theorem test_kernel_prologue_sp_roundtrip (sp0 : BitVec 64) :
    let mb := mkTestBlock 0x1000#64 kernelInsns
    applySpAdjusts sp0 (scanArm64Prologue mb).spAdjusts +
      BitVec.ofNat 64 (scanArm64Prologue mb).totalFrameBytes = sp0 :=
  scanArm64Prologue_epilogue_restores_sp sp0 (mkTestBlock 0x1000#64 kernelInsns) (by decide +kernel)

-- Step-by-step `PreservedMap` + `retAddrRes` (`x30` LR) spill & reload states.
private def stEntry3 : Arm64StepState := mkEntryState cc3In1Out

private def stAfterStpFpLr : Arm64StepState :=
  { stEntry3 with
    spOffset := -16
    savedMap := @PreservedMap.setState Arm64Loc arm64LocDecEq stEntry3.savedMap Arm64Loc.x29 (.spilled (-16) .w64)
    retState := .spilled (-8) .w64 }

private def stAfterStp1920 : Arm64StepState :=
  { stAfterStpFpLr with
    spOffset := -32
    savedMap :=
      @PreservedMap.setState Arm64Loc arm64LocDecEq
        (@PreservedMap.setState Arm64Loc arm64LocDecEq stAfterStpFpLr.savedMap Arm64Loc.x19 (.spilled (-32) .w64))
        Arm64Loc.x20 (.spilled (-24) .w64) }

theorem test_stp_fp_lr_check :
    checkArm64PrologueStpSpill cc3In1Out insnStpFpLr stEntry3 = some (-16, stAfterStpFpLr) := by
  simp only [checkArm64PrologueStpSpill, spillSingleReg]; rfl

theorem test_stp_19_20_check :
    checkArm64PrologueStpSpill cc3In1Out insnStp1920 stAfterStpFpLr = some (-32, stAfterStp1920) := by
  simp only [checkArm64PrologueStpSpill, spillSingleReg]; rfl

theorem test_ldp_19_20_check :
    checkArm64EpilogueLdpReload cc3In1Out insnLdp1920 stAfterStp1920 = some (-32, stAfterStpFpLr) := by
  simp only [checkArm64EpilogueLdpReload, reloadSingleReg]; rfl

theorem test_ldp_fp_lr_check :
    checkArm64EpilogueLdpReload cc3In1Out insnLdpFpLr stAfterStpFpLr = some (-16, stEntry3) := by
  simp only [checkArm64EpilogueLdpReload, reloadSingleReg]; rfl

/-- Prologue `stp x29, x30, [sp, #-16]!` spills both `PreservedMap` (`x29`) and `retAddrRes`
    (`x30` LR) across both `LeakModel.erased` and `LeakModel.traced`. -/
theorem test_stp_fp_lr_spill_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insnStpFpLr ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stEntry3.spOffset }
        stEntry3.locMap stEntry3.savedMap stEntry3.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (-16)) 8 ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (-16 + 8)) 8) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stAfterStpFpLr.spOffset }
          stAfterStpFpLr.locMap stAfterStpFpLr.savedMap stAfterStpFpLr.retState env tr' s') :=
  checkArm64PrologueStpSpill_sound lm ctx cfg cc3In1Out onExit pc insnStpFpLr
    stEntry3 stAfterStpFpLr (-16) fs env tr s test_stp_fp_lr_check hSpAl

/-- Second chained push `stp x19, x20, [sp, #-16]!` spills `x19`/`x20` while keeping `x30` spilled. -/
theorem test_stp_19_20_spill_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insnStp1920 ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stAfterStpFpLr.spOffset }
        stAfterStpFpLr.locMap stAfterStpFpLr.savedMap stAfterStpFpLr.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (-32)) 8 ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (-32 + 8)) 8) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stAfterStp1920.spOffset }
          stAfterStp1920.locMap stAfterStp1920.savedMap stAfterStp1920.retState env tr' s') :=
  checkArm64PrologueStpSpill_sound lm ctx cfg cc3In1Out onExit pc insnStp1920
    stAfterStpFpLr stAfterStp1920 (-32) fs env tr s test_stp_19_20_check hSpAl

/-- Epilogue `ldp x19, x20, [sp], #16` reloads `x19`/`x20` back to `.inReg` across both modes. -/
theorem test_ldp_19_20_reload_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insnLdp1920 ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stAfterStp1920.spOffset }
        stAfterStp1920.locMap stAfterStp1920.savedMap stAfterStp1920.retState env tr s) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1 bs2 : List (BitVec 8),
          ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
          L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stAfterStpFpLr.spOffset }
            stAfterStpFpLr.locMap stAfterStpFpLr.savedMap stAfterStpFpLr.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (-32)) .full bs1 ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (-32 + 8)) .full bs2) :=
  checkArm64EpilogueLdpReload_sound lm ctx cfg cc3In1Out onExit pc insnLdp1920
    stAfterStp1920 stAfterStpFpLr (-32) fs env tr s test_ldp_19_20_check hSpAl hSavedTy

/-- Epilogue `ldp x29, x30, [sp], #16` restores `x29` and `retAddrRes` (`x30` LR) back to `.inReg`. -/
theorem test_ldp_fp_lr_reload_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insnLdpFpLr ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stAfterStpFpLr.spOffset }
        stAfterStpFpLr.locMap stAfterStpFpLr.savedMap stAfterStpFpLr.retState env tr s) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1 bs2 : List (BitVec 8),
          ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
          L1StepRel arm64L0Machine lm cfg cc3In1Out { fs with spOffset := stEntry3.spOffset }
            stEntry3.locMap stEntry3.savedMap stEntry3.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (-16)) .full bs1 ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (-16 + 8)) .full bs2) :=
  checkArm64EpilogueLdpReload_sound lm ctx cfg cc3In1Out onExit pc insnLdpFpLr
    stAfterStpFpLr stEntry3 (-16) fs env tr s test_ldp_fp_lr_check hSpAl hSavedTy

-- End-to-end `L0 → L1` `Arm64Cert1` (`arm64_l0ToL1_sound_of_check_acyclic`, wrapping
-- `l0ToL1_sound_of_check_acyclic`) on a multi-SP-adjust `adds`/`adcs` kernel across both modes.
private def multiSpAddsMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x1100#64
          [ insnSubSp32, .addSubImm .W64 .SUB .sp .sp 16#12 false,
            insnAdds01, insnAdcs02,
            .addSubImm .W64 .ADD .sp .sp 16#12 false, insnAddSp32, insnRet ] ] }

private def multiSpAddsFn : V4Fn :=
  { cc := 1, entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64]
          ops :=
            [ .pure (.bin .add .w64) [2, 1], .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
              .pure (.ovf .addU .w64) [6, 5], .pure (.ovf .addS .w64) [7, 6],
              .pure (.adc .w64) [5, 6, 1], .pure (.adcCarry .w64) [6, 7, 2],
              .pure (.adcOvf .w64) [7, 8, 3], .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [3, 0], .pure (.cmp .eq .w64) [4, 1] ]
          term := .ret [5] } ] }

theorem test_multi_sp_adds_cert1_sound (lm : LeakModel) :
    Cert1Sound lm cc3In1Out multiSpAddsMcfg multiSpAddsFn 0x1100#64 := by
  intro envCtx cfg fs post tailPost onExit entryArgs tr0 s0
  cases lm with
  | erased =>
      exact arm64_l0ToL1_sound_of_check_acyclic .erased testCcTable (arm64DefaultHints cc3In1Out)
        multiSpAddsMcfg multiSpAddsFn (by decide +kernel) (by decide +kernel)
        cc3In1Out rfl envCtx cfg fs post tailPost onExit entryArgs tr0 s0
        (multiSpAddsMcfg.blocks[0]) rfl
  | traced =>
      exact arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable (arm64DefaultHints cc3In1Out)
        multiSpAddsMcfg multiSpAddsFn (by decide +kernel) (by decide +kernel)
        cc3In1Out rfl envCtx cfg fs post tailPost onExit entryArgs tr0 s0
        (multiSpAddsMcfg.blocks[0]) rfl

/-! ## Section 2: Outline-Atomic `CallConv` + Zero-Assumption Traced `STXR` -/

private def insnStxrW0XzrX1 : Instr := .stxr .X64 false x0r x1r .xzr
private def insnStxrW0X1X2  : Instr := .stxr .X64 false x0r x2r x1r

/-- Real `Arm64.decode` words for `stxr w0, xzr, [x1]`, `stxr w0, x1, [x2]`, and the
    `CONSTRAINED UNPREDICTABLE` (`Rs == Rn`) rejection `0xC8007C01`. -/
theorem test_decode_stxr_words :
    Arm64.decode 0xC8007C3F#32 = some insnStxrW0XzrX1 ∧
    Arm64.decode 0xC8007C41#32 = some insnStxrW0X1X2 ∧
    Arm64.decode 0xC8007C01#32 = none := by
  decide +kernel

theorem test_outline_atomic2_lookup_and_shape :
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic2 = some (outlineAtomicCallConv 2) ∧
    (outlineAtomicCallConv 2).argLocs = [Arm64Loc.x0, Arm64Loc.x1] ∧
    (outlineAtomicCallConv 2).retLocs = [Arm64Loc.x0] ∧
    (outlineAtomicCallConv 2).preservedLocs.length = 61 ∧
    (outlineAtomicCallConv 2).preservedLocs.any (arm64LocEq · Arm64Loc.x2) = true ∧
    (outlineAtomicCallConv 2).preservedLocs.any (arm64LocEq · Arm64Loc.x29) = true ∧
    (outlineAtomicCallConv 2).preservedLocs.any (arm64LocEq · Arm64Loc.v0) = true ∧
    (outlineAtomicCallConv 2).preservedLocs.any (arm64LocEq · Arm64Loc.sp) = true ∧
    (outlineAtomicCallConv 2).preservedLocs.any (arm64LocEq · Arm64Loc.x0) = false ∧
    (∀ k : Nat, arm64V4Arch.exclFuel k = AtomSep.exclFuel k) :=
  ⟨arm64DefaultCallConvTable_lookup_outlineAtomic2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    arm64V4Arch_exclFuel⟩

/-- At `fuel = 0`, `wpOp ... (.storeExcl ...)` discharges the `succeeded = false` branch
    vacuously via `0 < 0`. -/
theorem test_storeExcl_fuel_zero_vacuous (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (addr v : BitVec 64) (k : List Val → AtomSep.SepProp) :
    let env := [Val.int .w64 addr, Val.int .w64 v]
    (AtomSep.exclFuel 0 ∗ AtomSep.ptsToUninit addr 8 ∗
      (AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k (.bool true :: env))) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeExcl .w64 .release 0 1) env k := by
  change (AtomSep.exclFuel 0 ∗ AtomSep.ptsToUninit addr 8 ∗
      (AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
        k (.bool true :: [Val.int .w64 addr, Val.int .w64 v]))) ⊢
    ∃ₛ kFuel : Nat,
      AtomSep.exclFuel kFuel ∗ AtomSep.emp ∗
      ((AtomSep.ptsToUninit addr 8 ∗
        ∀ₛ succeeded : Bool,
          if succeeded then
            AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
              k (.bool true :: [Val.int .w64 addr, Val.int .w64 v])
          else
            ⌜0 < kFuel⌝ -∗ AtomSep.exclFuel (kFuel - 1) -∗ AtomSep.ptsToUninit addr 8 -∗
              k (.bool false :: [Val.int .w64 addr, Val.int .w64 v])) ∨ₛ
       ∃ₛ oldBs : List (BitVec 8),
         ⌜oldBs.length = 8⌝ ∗ AtomSep.ptsTo addr .full oldBs ∗
           ∀ₛ succeeded : Bool,
             if succeeded then
               AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
                 k (.bool true :: [Val.int .w64 addr, Val.int .w64 v])
             else
               ⌜0 < kFuel⌝ -∗ AtomSep.exclFuel (kFuel - 1) -∗ AtomSep.ptsTo addr .full oldBs -∗
                 k (.bool false :: [Val.int .w64 addr, Val.int .w64 v]))
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ 0)
  rw [AtomSep.emp_sepConj]
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.sepForall_intro fun succeeded => ?_
  cases succeeded with
  | true => exact AtomSep.Entails.refl _
  | false =>
      refine AtomSep.sepImp_intro ?_
      rw [AtomSep.sepConj_comm]
      exact AtomSep.pure_sepConj_elim_left fun h => False.elim (Nat.not_lt_zero 0 h)

private def stOutline2 : Arm64StepState := mkEntryState (outlineAtomicCallConv 2)
private def stOutline3 : Arm64StepState := mkEntryState (outlineAtomicCallConv 3)

private def stxrZeroOps : List Op :=
  natAlignAssertOps 0 .X64 ++
    [ .pure (.const .w64 0#64) [], .storeExcl .w64 .relaxed 5 0,
      .pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [],
      .pure (.select (.int .w64)) [2, 1, 0] ]

private def stxrRegOps : List Op :=
  natAlignAssertOps 0 .X64 ++
    [ .storeExcl .w64 .relaxed 4 5,
      .pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [],
      .pure (.select (.int .w64)) [2, 1, 0] ]

private def stOutline2AfterStxr : Arm64StepState :=
  { stOutline2 with
    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift stOutline2.locMap 9) Arm64Loc.x0 0 }

theorem test_stxr_outline2_check (lm : LeakModel) :
    checkArm64StxrInsn lm (outlineAtomicCallConv 2) insnStxrW0XzrX1 stOutline2 stxrZeroOps =
      some stOutline2AfterStxr := by
  cases lm <;> rfl

/-- Negative test: writing `STXR` status into `w2` (`x2`) is rejected under
    `outlineAtomicCallConv 2`, where `x2` is callee-saved. -/
theorem test_stxr_outline2_clobber_x2_rejected :
    checkArm64StxrInsn .traced (outlineAtomicCallConv 2)
      (.stxr .X64 false x2r x1r .xzr) stOutline2 stxrZeroOps = none := by
  decide +kernel

/-- Zero-assumption `STXR` soundness directly on `AtomSep.Effects.WpAtEff` across BOTH
    `LeakModel.erased` and `LeakModel.traced` under `outlineAtomicCallConv 2`. -/
theorem test_stxr_outline2_eff_sound (lm : LeakModel) (ctx : AtomSep.SepProp)
    (pc : BitVec 64) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insnStxrW0XzrX1 ∗
      L1StepRel arm64L0Machine lm cfg (outlineAtomicCallConv 2)
        (fs.withSpOffset stOutline2.spOffset) stOutline2.locMap stOutline2.savedMap
        stOutline2.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit stxrZeroOps env k) ⊢
    AtomSep.Effects.WpAtEff onExit pc
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg (outlineAtomicCallConv 2)
            (fs.withSpOffset stOutline2AfterStxr.spOffset) stOutline2AfterStxr.locMap
            stOutline2AfterStxr.savedMap stOutline2AfterStxr.retState env' tr' s' ∗
          k env')) :=
  checkArm64StxrInsn_eff_sound lm ctx (outlineAtomicCallConv 2) pc insnStxrW0XzrX1
    stOutline2 stOutline2AfterStxr stxrZeroOps (test_stxr_outline2_check lm)
    envCtx cfg fs onExit env tr s k

/-- Companion `stxr w0, x1, [x2]` (`0xC8007C41`) under `outlineAtomicCallConv 3`. -/
theorem test_stxr_outline3_eff_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (pc : BitVec 64) :
    Arm64InsnSimOk lm ctx (outlineAtomicCallConv 3) pc (pc + 4#64) insnStxrW0X1X2
      stOutline3
      { stOutline3 with
        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift stOutline3.locMap 8) Arm64Loc.x0 0 }
      stxrRegOps :=
  checkArm64StxrInsn_eff_sound lm ctx (outlineAtomicCallConv 3) pc insnStxrW0X1X2
    stOutline3 _ stxrRegOps (by cases lm <;> rfl)

private def insnStlxrW0W1X2  : Instr := .stxr .W32 true x0r x2r x1r
private def insnStlxrW0WzrX1 : Instr := .stxr .W32 true x0r x1r .xzr

/-- Real `Arm64.decode` words for 32-bit `stlxr w0, w1, [x2]` and `stlxr w0, wzr, [x1]`. -/
theorem test_decode_stlxr32_words :
    Arm64.decode 0x8800FC41#32 = some insnStlxrW0W1X2 ∧
    Arm64.decode 0x8800FC3F#32 = some insnStlxrW0WzrX1 := by
  decide +kernel

private def stlxr32RegOps : List Op :=
  natAlignAssertOps 0 .W32 ++
    [ .pure (.trunc .w64 .w32) [5],
      .storeExcl .w32 .release 5 0,
      .pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [],
      .pure (.select (.int .w64)) [2, 1, 0] ]

private def stlxr32ZeroOps : List Op :=
  natAlignAssertOps 0 .W32 ++
    [ .pure (.const .w64 0#64) [],
      .pure (.trunc .w64 .w32) [0],
      .storeExcl .w32 .release 6 0,
      .pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [],
      .pure (.select (.int .w64)) [2, 1, 0] ]

private def stOutline3AfterStlxr32 : Arm64StepState :=
  { stOutline3 with
    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift stOutline3.locMap 9) Arm64Loc.x0 0 }

private def stOutline2AfterStlxr32 : Arm64StepState :=
  { stOutline2 with
    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift stOutline2.locMap 10) Arm64Loc.x0 0 }

theorem test_stlxr32_outline3_check (lm : LeakModel) :
    checkArm64StxrInsn lm (outlineAtomicCallConv 3) insnStlxrW0W1X2 stOutline3 stlxr32RegOps =
      some stOutline3AfterStlxr32 := by
  cases lm <;> rfl

/-- Zero-assumption 32-bit `stlxr w0, w1, [x2]` (`0x8800FC41`) soundness across both `.erased`
    and `.traced` modes. -/
theorem test_stlxr32_outline3_eff_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (pc : BitVec 64) :
    Arm64InsnSimOk lm ctx (outlineAtomicCallConv 3) pc (pc + 4#64) insnStlxrW0W1X2
      stOutline3 stOutline3AfterStlxr32 stlxr32RegOps :=
  checkArm64StxrInsn_eff_sound lm ctx (outlineAtomicCallConv 3) pc insnStlxrW0W1X2
    stOutline3 stOutline3AfterStlxr32 stlxr32RegOps (test_stlxr32_outline3_check lm)

/-- Companion 32-bit `stlxr w0, wzr, [x1]` (`0x8800FC3F`) soundness across both `.erased` and
    `.traced` modes. -/
theorem test_stlxr32_outline2_eff_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (pc : BitVec 64) :
    Arm64InsnSimOk lm ctx (outlineAtomicCallConv 2) pc (pc + 4#64) insnStlxrW0WzrX1
      stOutline2 stOutline2AfterStlxr32 stlxr32ZeroOps :=
  checkArm64StxrInsn_eff_sound lm ctx (outlineAtomicCallConv 2) pc insnStlxrW0WzrX1
    stOutline2 stOutline2AfterStlxr32 stlxr32ZeroOps (by cases lm <;> rfl)

/-- Direct `AtomSep.Reaches` soundness of 32-bit `stlxr w0, w1, [x2]` in `.erased` mode. -/
theorem test_stlxr32_outline3_reaches_sound (pc : BitVec 64)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onExitEff : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp) :
    AtomSep.Reaches onExit pc
      (arm64DecodedAt pc insnStlxrW0W1X2 ∗
        L1StepRel arm64L0Machine .erased cfg (outlineAtomicCallConv 3)
          { fs with spOffset := stOutline3.spOffset }
          stOutline3.locMap stOutline3.savedMap stOutline3.retState env [] s ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab onExitEff stlxr32RegOps env k)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
        L1StepRel arm64L0Machine .erased cfg (outlineAtomicCallConv 3)
          { fs with spOffset := stOutline3AfterStlxr32.spOffset }
          stOutline3AfterStlxr32.locMap stOutline3AfterStlxr32.savedMap
          stOutline3AfterStlxr32.retState env' [] s' ∗ k env') :=
  checkArm64StxrInsn_reaches_sound (outlineAtomicCallConv 3) pc insnStlxrW0W1X2
    stOutline3 stOutline3AfterStlxr32 stlxr32RegOps (test_stlxr32_outline3_check .erased)
    envCtx cfg fs onExit onExitEff env s k

private def insnLdrX0X0 : Instr := .ldr .W64 .X64 false x0r (.Offset x0r 0#64)
private def stAapcs2 : Arm64StepState := mkEntryState aapcs64Default
private def stAapcs2AfterLdr : Arm64StepState :=
  { stAapcs2 with
    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift stAapcs2.locMap 1) Arm64Loc.x0 0 }

theorem test_decode_ldr_uninit :
    Arm64.decode 0xF9400000#32 = some insnLdrX0X0 := by
  decide +kernel

/-- `Op.load` over `ptsToUninit`: the right disjunct of `wpOp ... (.load ...)` materializes
    arbitrary initialized bytes via `WpAtEff.materialize_uninit` across both `.erased` and
    `.traced` modes. -/
theorem test_ldr_load_ptsToUninit_sound (lm : LeakModel) (ctx : AtomSep.SepProp) (pc : BitVec 64)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) :
    let ea := (envGet env 1).as64
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insnLdrX0X0 ∗
      L1StepRel arm64L0Machine lm cfg aapcs64Default (fs.withSpOffset stAapcs2.spOffset)
        stAapcs2.locMap stAapcs2.savedMap stAapcs2.retState env tr s ∗
      (arm64V4Arch.emitLeak lm (.memRead ea .w64) ∗
        AtomSep.ptsToUninit ea 8 ∗
        ∀ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ -∗
          AtomSep.ptsTo ea .full bs -∗ k (Val.decodeLE .w64 bs :: env))) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg aapcs64Default (fs.withSpOffset stAapcs2AfterLdr.spOffset)
          stAapcs2AfterLdr.locMap stAapcs2AfterLdr.savedMap stAapcs2AfterLdr.retState env' tr' s' ∗
        k env') := by
  have hSim := checkArm64MemInsn_sound lm ctx aapcs64Default pc insnLdrX0X0
    stAapcs2 stAapcs2AfterLdr [.load .w64 1] (by cases lm <;> rfl)
    envCtx cfg fs onExit env tr s k
  refine AtomSep.Entails.trans ?_ hSim
  refine AtomSep.sepConj_mono (AtomSep.Entails.refl _)
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_)))
  dsimp only [wpOps, wpOp, MemW.bytes]
  exact AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepOr_intro_right _ _)

/-! ## Section 3: Zero-Assumption `IslandMachineBridge` + 3-Input `simdSqadd16B` & `fdivF64` -/

private def insnAese  : Instr := .aes .AESE v0r v1r
private def insnSqadd : Instr := .simdThreeSame true false 0b00#2 v2r 0b00001#5 v1r v0r
private def insnFdiv  : Instr := .fpDataProc2 0b01#2 v1r 0b0001#4 v0r v0r

theorem test_decode_islands :
    Arm64.decode 0x4E284820#32 = some insnAese ∧
    Arm64.decode 0x4E220C20#32 = some insnSqadd ∧
    Arm64.decode 0x1E611800#32 = some insnFdiv := by
  decide +kernel

private def aeseLocMap : LocMap Arm64Loc := [(Arm64Loc.v1, 0), (Arm64Loc.v0, 1)]
private def aeseLocMap' : LocMap Arm64Loc :=
  @LocMap.pushLocs Arm64Loc arm64LocDecEq aeseLocMap [Arm64Loc.v0]
private def aeseOp : Op := .isaRaw Arm64RawId.aese.toRawId [1, 0]

theorem test_aese_checkIsaIslandOp (lm : LeakModel) :
    @checkIsaIslandOp Instr _root_.Arm64.State Arm64CallCfg Arm64Loc RegWidth arm64LocDecEq
      arm64IslandSpec lm insnAese aeseLocMap aeseOp = some aeseLocMap' := by
  cases lm <;>
    simp only [checkIsaIslandOp, arm64IslandSpec_classify, arm64IslandSpec_table,
      arm64IslandSpec_eligibleLocs] <;> rfl

/-- Zero-assumption real `IslandMachineBridge` (`arm64IslandMachineBridgeDitSafe`) exercised
    directly through `ProofLib.V4.L1.checkIsaIslandOp_sound` on `aese v0.16b, v1.16b` across
    both `LeakModel.erased` and `LeakModel.traced`. -/
theorem test_aese_island_bridge_sound (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hCfgDit : cfg.ditEnabled = true) (hRun : s.status = .Running)
    (hPc : s.pc = pc) (hDit : s.dit = true) :
    let ctx := arm64ModeCtx lm ∗ arm64DecodedAt pc insnAese
    let savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp cc2Vec1Vec
    (l1Ctx arm64L0Machine lm ctx ∗
      L1StepRel arm64L0Machine lm cfg cc2Vec1Vec fs aeseLocMap savedMap .inReg env tr s ∗
      wpOp arm64V4Arch lm envCtx cfg fs.ab onExit aeseOp env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc2Vec1Vec fs aeseLocMap' savedMap .inReg env' tr' s' ∗
        k env') := by
  refine checkIsaIslandOp_sound arm64L0Machine arm64IslandSpec arm64IslandMachineBridgeDitSafe
    lm (arm64ModeCtx lm ∗ arm64DecodedAt pc insnAese) envCtx cfg cc2Vec1Vec fs onExit
    pc (pc + 4#64) insnAese aeseLocMap aeseLocMap'
    (@PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp cc2Vec1Vec) .inReg aeseOp
    env tr s k (test_aese_checkIsaIslandOp lm) ?_ ?_
  · intro r inLocs outLocs hCls
    simp only [arm64IslandSpec_classify, arm64RawClassify, insnAese] at hCls
    rcases hCls with ⟨_, _, rfl⟩
    constructor <;> decide +kernel
  · exact ⟨AtomSep.Entails.refl _, rfl, hCfgDit, hRun, hPc, hDit,
      Arm64RawId.aese.toRawId, [Arm64Loc.v0, Arm64Loc.v1], [Arm64Loc.v0],
      by simp only [arm64IslandSpec_classify]; rfl, rawTiming?_aese, rfl⟩

-- 3-input `simdSqadd16B` (`sqadd v0.16b, v1.16b, v2.16b`, `inLocs = [v1, v2, v0]`)
theorem test_sqadd_classify_3_inputs :
    arm64RawClassify insnSqadd =
      some (Arm64RawId.simdSqadd16B.toRawId, [Arm64Loc.v1, Arm64Loc.v2, Arm64Loc.v0], [Arm64Loc.v0]) ∧
    rawTiming? arm64RawTable Arm64RawId.simdSqadd16B.toRawId = some .leakInputs :=
  ⟨rfl, rawTiming?_simdSqadd16B⟩

private def sqaddSt : Arm64StepState := mkEntryState cc3Vec1Vec
private def sqaddOp : Op := .isaRaw Arm64RawId.simdSqadd16B.toRawId [1, 0, 2]

theorem test_sqadd_checkIsaIslandOp_and_insn (lm : LeakModel) :
    (@checkIsaIslandOp Instr _root_.Arm64.State Arm64CallCfg Arm64Loc RegWidth arm64LocDecEq
      arm64IslandSpec lm insnSqadd sqaddSt.locMap sqaddOp).isSome = true ∧
    (checkArm64Insn lm cc3Vec1Vec 0x3000#64 insnSqadd sqaddSt [sqaddOp]).isSome = true := by
  cases lm <;>
    simp only [checkIsaIslandOp, arm64IslandSpec_classify, arm64IslandSpec_table,
      arm64IslandSpec_eligibleLocs] <;> exact ⟨rfl, rfl⟩

private def sqaddMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x3000#64 [ insnSqadd, insnRet ] ] }
private def sqaddFn : V4Fn :=
  { cc := 4, entry := 0,
    blocks := [ { params := [.v128, .v128, .v128], ops := [sqaddOp], term := .ret [0] } ] }

theorem test_sqadd_l0ToL1_sound (lm : LeakModel) :
    Cert1Sound lm cc3Vec1Vec sqaddMcfg sqaddFn 0x3000#64 := by
  intro envCtx cfg fs post tailPost onExit entryArgs tr0 s0
  cases lm with
  | erased =>
      exact arm64_l0ToL1_sound_of_check_acyclic .erased testCcTable (arm64DefaultHints cc3Vec1Vec)
        sqaddMcfg sqaddFn (by decide +kernel) (by decide +kernel) cc3Vec1Vec rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (sqaddMcfg.blocks[0]) rfl
  | traced =>
      exact arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable (arm64DefaultHints cc3Vec1Vec)
        sqaddMcfg sqaddFn (by decide +kernel) (by decide +kernel) cc3Vec1Vec rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (sqaddMcfg.blocks[0]) rfl

-- Fail-closed `.varTime` `fdivF64`: accepted in `.erased`, rejected in `.traced`.
private def fdivOp : Op := .isaRaw Arm64RawId.fdivF64.toRawId [1, 0]
private def fdivSt : Arm64StepState := mkEntryState cc2Vec1Vec

theorem test_fdiv_erased_accepted :
    (@checkIsaIslandOp Instr _root_.Arm64.State Arm64CallCfg Arm64Loc RegWidth arm64LocDecEq
      arm64IslandSpec .erased insnFdiv aeseLocMap fdivOp).isSome = true ∧
    (checkArm64Insn .erased cc2Vec1Vec 0x3100#64 insnFdiv fdivSt [fdivOp]).isSome = true := by
  simp only [checkIsaIslandOp, arm64IslandSpec_classify, arm64IslandSpec_table,
    arm64IslandSpec_eligibleLocs]
  exact ⟨rfl, rfl⟩

theorem test_fdiv_traced_rejected :
    @checkIsaIslandOp Instr _root_.Arm64.State Arm64CallCfg Arm64Loc RegWidth arm64LocDecEq
      arm64IslandSpec .traced insnFdiv aeseLocMap fdivOp = none ∧
    checkArm64Insn .traced cc2Vec1Vec 0x3100#64 insnFdiv fdivSt [fdivOp] = none := by
  refine ⟨?_, by decide +kernel⟩
  exact @checkIsaIslandOp_rejects_varTime_traced Instr _root_.Arm64.State Arm64CallCfg
    Arm64Loc RegWidth arm64LocDecEq arm64IslandSpec insnFdiv Arm64RawId.fdivF64.toRawId
    [Arm64Loc.v0, Arm64Loc.v1] [Arm64Loc.v0] .pureDet [.v128]
    (by simp only [arm64IslandSpec_classify]; rfl)
    (by simp only [arm64IslandSpec_table]; rfl)
    aeseLocMap fdivOp

/-! ## Section 4: Traced `SVC #0` `ctTraceOwn` Threading (`Arm64L0Machine` & `Arm64RulesCtrl`) -/

private def insnSvc0 : Instr := .system false 0#16

theorem test_decode_svc0_and_whitelist :
    Arm64.decode 0xD4000001#32 = some insnSvc0 ∧
    arm64SyscallContract.whitelist SYS_WRITE = some .write ∧
    SyscallId.write.isExiting = false ∧
    arm64SyscallContract.whitelist SYS_EXIT_GROUP = some .exitGroup ∧
    SyscallId.exitGroup.isExiting = true := by
  decide +kernel

/-- Disallowed syscalls fail closed to `⌜False⌝` in `arm64WpSyscall`. -/
theorem test_wpSyscall_disallowed_false (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp) :
    arm64V4Arch.wpSyscall lm cfg onExit 999#64 args k = AtomSep.pure False :=
  arm64V4Arch_wpSyscall_disallowed lm cfg onExit 999#64 args k (by decide +kernel)

/-- Returning syscall (`SYS_WRITE`) in `LeakModel.traced`: `arm64_step_svc_noExit_wp` threads
    `AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr` into `arm64WpSyscall` and returns
    `AtomSep.ctTraceOwn tr' ∗ arm64LeakInv tr'` alongside the 64-bit `x0` return value. -/
theorem test_svc_write_traced_ctTraceOwn_thread
    (cfg : Arm64CallCfg) (pc : BitVec 64) (args : List Val)
    (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth)) (k : Val → AtomSep.SepProp)
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch SYS_WRITE args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc insnSvc0 ∗
      arm64StateOwn s ∗ (AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr) ∗
      arm64WpSyscall .traced cfg (fun _ _ => False) SYS_WRITE args k) ⊢
    arm64L0Machine.wpAtEffAt (fun _ _ => False) pc (pc + 4#64)
      (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        arm64StateOwn (arm64ApplyRegs { AtomSep.MachineRegs.ofState s with x0 := r } s) ∗
        (AtomSep.ctTraceOwn tr' ∗ arm64LeakInv tr') ∗
        k (.int .w64 r)) :=
  arm64_step_svc_noExit_wp .traced hTls hMatch

/-- Exiting syscall (`SYS_EXIT_GROUP`) in `LeakModel.traced`: `arm64_step_svc_exiting_wp` passes
    `AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr` into `arm64WpSyscall` to discharge any `onExit`/`Q`. -/
theorem test_svc_exit_group_traced_ctTraceOwn
    (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (args : List Val)
    (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth))
    (k : Val → AtomSep.SepProp) (Q : BitVec 64 → AtomSep.SepProp)
    (hTls : s.tpidrEl0 = cfg.tlsBase)
    (hMatch : arm64SyscallRegsMatch SYS_EXIT_GROUP args (AtomSep.MachineRegs.ofState s)) :
    (arm64DecodedAt pc insnSvc0 ∗
      arm64StateOwn s ∗ (AtomSep.ctTraceOwn tr ∗ arm64LeakInv tr) ∗
      arm64WpSyscall .traced cfg onExit SYS_EXIT_GROUP args k) ⊢
    arm64L0Machine.wpAtEff onExit pc Q :=
  arm64_step_svc_exiting_wp .traced (sc := .exitGroup) (by decide +kernel) rfl hTls hMatch

-- `Arm64RulesCtrl` soundness for traced returning & exiting `SVC #0` rules.
private def stSvc7 : Arm64StepState := mkEntryState ccSys7
private def stSvc7AfterNoExit : Arm64StepState :=
  { stSvc7 with
    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift stSvc7.locMap 1) Arm64Loc.x0 0 }
private def svcNoExitOps : List Op := [.syscall 6 [5, 4, 3, 2, 1, 0]]
private def svcExitOps : List Op :=
  [ .pure (.const .w64 94#64) [], .pure (.cmp .eq .w64) [7, 0], .assert 0,
    .syscall 8 [7, 6, 5, 4, 3, 2] ]
private def svcExitMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x4000#64 [ insnSvc0 ] ] }

theorem test_rulesCtrl_svc_noExit_traced_sound (ctx : AtomSep.SepProp) (pc : BitVec 64)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) :
    (l1Ctx arm64L0Machine .traced ctx ∗
      arm64ModeCtx .traced ∗ arm64DecodedAt pc insnSvc0 ∗
      L1StepRel arm64L0Machine .traced cfg ccSys7 (fs.withSpOffset stSvc7.spOffset)
        stSvc7.locMap stSvc7.savedMap stSvc7.retState env tr s ∗
      wpOps arm64V4Arch .traced envCtx cfg fs.ab (fun _ _ => False) svcNoExitOps env k) ⊢
    arm64L0Machine.wpAtEffAt (fun _ _ => False) pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine .traced cfg ccSys7 (fs.withSpOffset stSvc7AfterNoExit.spOffset)
          stSvc7AfterNoExit.locMap stSvc7AfterNoExit.savedMap stSvc7AfterNoExit.retState
          env' tr' s' ∗ k env') :=
  checkArm64SvcNoExitInsn_sound .traced ctx ccSys7 pc insnSvc0 stSvc7 stSvc7AfterNoExit
    svcNoExitOps (by decide +kernel) envCtx cfg fs env tr s k

theorem test_rulesCtrl_svc_exiting_term_traced_sound (ctx : AtomSep.SepProp) :
    let h := arm64DefaultHints ccSys7
    Arm64TermSimOk .traced ctx ccSys7 svcExitMcfg h.entryLocs h.blkSpOff h.blkSaved h.blkRetState
      0 0x4000#64 insnSvc0 stSvc7 svcExitOps .unreachable :=
  checkArm64SvcExitingTerm_sound .traced ctx ccSys7 svcExitMcfg
    (arm64DefaultHints ccSys7).entryLocs (arm64DefaultHints ccSys7).blkSpOff
    (arm64DefaultHints ccSys7).blkSaved (arm64DefaultHints ccSys7).blkRetState
    0 0x4000#64 insnSvc0 stSvc7 svcExitOps .unreachable (by decide +kernel)

/-! ## Section 5: Exploded-Flag `subs`/`sbcs` (`boolNot`), `mrs tpidr_el0`, `udf`, & Axiom Audit -/

private def insnSubs02 : Instr := .addSubShift .W64 .SUBS x0r x0r x2r .LSL 0
private def insnSbcs13 : Instr := .addSubCarry .W64 .SUBS x0r x1r x3r
private def insnMrsTls : Instr := .sysReg true 0x5e82#15 x0r
private def insnUdf1   : Instr := .udf 1#16

theorem test_decode_subs_sbcs_mrs_udf :
    Arm64.decode 0xEB020000#32 = some insnSubs02 ∧
    Arm64.decode 0xFA030020#32 = some insnSbcs13 ∧
    Arm64.decode 0xD53BD040#32 = some insnMrsTls ∧
    Arm64.decode 0x00000001#32 = some insnUdf1 ∧
    Arm64.decode 0x00000000#32 = none := by
  decide +kernel

private def sbcsMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x5000#64 [ insnSubs02, insnSbcs13, insnRet ] ] }

private def sbcsFn : V4Fn :=
  { cc := 2, entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64, .int .w64]
          ops :=
            [ .pure (.bin .sub .w64) [3, 1], .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
              .pure (.cmp .uge .w64) [7, 5], .pure (.ovf .subS .w64) [8, 6],
              .pure .boolNot [1], .pure (.sbb .w64) [9, 7, 0],
              .pure (.sbbBorrow .w64) [10, 8, 1], .pure .boolNot [0],
              .pure (.sbbOvf .w64) [12, 10, 3], .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [4, 0], .pure (.cmp .eq .w64) [5, 1] ]
          term := .ret [6] } ] }

private def mrsMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x5100#64 [ insnMrsTls, insnRet ] ] }
private def mrsFn : V4Fn :=
  { cc := 0, entry := 0,
    blocks := [ { params := [.int .w64, .int .w64], ops := [.pure .tlsBase []], term := .ret [0] } ] }

private def udfMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x5200#64 [ insnUdf1 ] ] }
private def udfFn : V4Fn :=
  { cc := 0, entry := 0,
    blocks := [ { params := [.int .w64, .int .w64], ops := [], term := .unreachable } ] }

theorem test_sbcs_boolNot_sound (lm : LeakModel) :
    Cert1Sound lm cc4In1Out sbcsMcfg sbcsFn 0x5000#64 := by
  intro envCtx cfg fs post tailPost onExit entryArgs tr0 s0
  cases lm with
  | erased =>
      exact arm64_l0ToL1_sound_of_check_acyclic .erased testCcTable (arm64DefaultHints cc4In1Out)
        sbcsMcfg sbcsFn (by decide +kernel) (by decide +kernel) cc4In1Out rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (sbcsMcfg.blocks[0]) rfl
  | traced =>
      exact arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable (arm64DefaultHints cc4In1Out)
        sbcsMcfg sbcsFn (by decide +kernel) (by decide +kernel) cc4In1Out rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (sbcsMcfg.blocks[0]) rfl

theorem test_mrs_tpidr_sound (lm : LeakModel) :
    Cert1Sound lm aapcs64Default mrsMcfg mrsFn 0x5100#64 := by
  intro envCtx cfg fs post tailPost onExit entryArgs tr0 s0
  cases lm with
  | erased =>
      exact arm64_l0ToL1_sound_of_check_acyclic .erased testCcTable (arm64DefaultHints aapcs64Default)
        mrsMcfg mrsFn (by decide +kernel) (by decide +kernel) aapcs64Default rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (mrsMcfg.blocks[0]) rfl
  | traced =>
      exact arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable (arm64DefaultHints aapcs64Default)
        mrsMcfg mrsFn (by decide +kernel) (by decide +kernel) aapcs64Default rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (mrsMcfg.blocks[0]) rfl

theorem test_udf_unreachable_sound (lm : LeakModel) :
    Cert1Sound lm aapcs64Default udfMcfg udfFn 0x5200#64 := by
  intro envCtx cfg fs post tailPost onExit entryArgs tr0 s0
  cases lm with
  | erased =>
      exact arm64_l0ToL1_sound_of_check_acyclic .erased testCcTable (arm64DefaultHints aapcs64Default)
        udfMcfg udfFn (by decide +kernel) (by decide +kernel) aapcs64Default rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (udfMcfg.blocks[0]) rfl
  | traced =>
      exact arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable (arm64DefaultHints aapcs64Default)
        udfMcfg udfFn (by decide +kernel) (by decide +kernel) aapcs64Default rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (udfMcfg.blocks[0]) rfl

/-! ## 6. Whole-Atom Bridge: Pre/PostIndex Spill/Reload, `NoTpidr`, `BLR`, & Standalone `ADRP`+`:lo12:` -/

section AtomBridgeTests

open AtomSep.ObjLink
open AtomSep.ABI.V2

private def x8r : Reg := .gpr 8#5

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap fun w =>
    [ w.extractLsb' 0 8,
      w.extractLsb' 8 8,
      w.extractLsb' 16 8,
      w.extractLsb' 24 8 ]

private def atomCc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def atomCc2In1Out : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false

private def atomCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [ (0, atomCc1In1Out),
      (1, atomCc2In1Out) ]

-- Real AArch64 32-bit instruction encodings
private def wordStrPreX30Sp16 : BitVec 32 := 0xf81f0ffe#32   -- STR x30, [sp, #-0x10]!
private def wordLdrPostX30Sp16 : BitVec 32 := 0xf84107fe#32  -- LDR x30, [sp], #0x10
private def wordStrPreX30Sp8 : BitVec 32 := 0xf81f8ffe#32    -- STR x30, [sp, #-0x8]!
private def wordLdrPostX30Sp8 : BitVec 32 := 0xf84087fe#32   -- LDR x30, [sp], #0x8
private def wordAddX0X0_1 : BitVec 32 := 0x91000400#32       -- ADD x0, x0, #1
private def wordAddX8X1_0 : BitVec 32 := 0x91000028#32       -- ADD x8, x1, #0
private def wordMrsTpidrX0 : BitVec 32 := 0xd53bd040#32      -- MRS x0, TPIDR_EL0
private def wordBlrX8 : BitVec 32 := 0xd63f0100#32           -- BLR x8
private def wordAdrpX8Zero : BitVec 32 := 0x90000008#32      -- ADRP x8, #0
private def wordNop : BitVec 32 := 0xd503201f#32             -- NOP
private def wordLdrX0X8Zero : BitVec 32 := 0xf9400100#32     -- LDR x0, [x8, #0]
private def wordRet : BitVec 32 := 0xd65f03c0#32             -- RET

/-! ### 6A. PreIndex / PostIndex Single-Register Spill & Reload -/

theorem test_decode_str_pre_ldr_post_x30 :
    Arm64.decode wordStrPreX30Sp16 = some (.str .X64 x30r (.PreIndex .sp (-16#64))) ∧
    Arm64.decode wordLdrPostX30Sp16 = some (.ldr .W64 .X64 false x30r (.PostIndex .sp 16#64)) := by
  decide +kernel

private def stPreEntry : Arm64StepState := mkEntryState atomCc1In1Out

private def stAfterStrPreX30 : Arm64StepState :=
  { stPreEntry with
    locMap := @LocMap.kill Arm64Loc arm64LocDecEq stPreEntry.locMap .sp
    spOffset := -16
    retState := .spilled (-16) .w64 }

theorem test_prologue_str_preindex_x30_accept :
    checkArm64PrologueStrSpill atomCc1In1Out
      (.str .X64 x30r (.PreIndex .sp (-16#64))) stPreEntry =
    some (-16, stAfterStrPreX30) := rfl

theorem test_epilogue_ldr_postindex_x30_accept :
    checkArm64EpilogueLdrReload atomCc1In1Out
      (.ldr .W64 .X64 false x30r (.PostIndex .sp 16#64)) stAfterStrPreX30 =
    some (-16, { stAfterStrPreX30 with
      locMap := @LocMap.kill Arm64Loc arm64LocDecEq
        (@LocMap.kill Arm64Loc arm64LocDecEq stAfterStrPreX30.locMap .x30) .sp
      spOffset := 0
      retState := .inReg }) := rfl

theorem test_prologue_str_preindex_nonsp_reject :
    checkArm64PrologueStrSpill atomCc1In1Out
      (.str .X64 x30r (.PreIndex x0r (-16#64))) stPreEntry = none := by
  decide +kernel

theorem test_epilogue_ldr_postindex_nonsp_reject :
    checkArm64EpilogueLdrReload atomCc1In1Out
      (.ldr .W64 .X64 false x30r (.PostIndex x0r 16#64)) stAfterStrPreX30 = none := by
  decide +kernel

theorem test_epilogue_ldr_postindex_misaligned_offset_reject :
    checkArm64EpilogueLdrReload atomCc1In1Out
      (.ldr .W64 .X64 false x30r (.PostIndex .sp 16#64))
      { stAfterStrPreX30 with spOffset := -8 } = none := by
  decide +kernel

private def prePostX30Atom : CodeAtom :=
  { id := { unit := "widget", idx := 0 }
    debugName := "widget_prepost_x30"
    align := 4
    bytes := wordsToBytesLE [wordStrPreX30Sp16, wordLdrPostX30Sp16, wordRet]
    relocs := [] }

private def prePostX30Hints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .pad 8]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 3
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq atomCc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp atomCc1In1Out
          retState := .inReg
          freeSlots := [-16] } ] }

private def prePostX30Fn : V4Fn :=
  { cc := 0
    entry := 0
    blocks := [ { params := [.int .w64], ops := [], term := .ret [0] } ] }

theorem test_prepost_x30_atom_check_accept :
    checkArm64AtomNoTpidr prePostX30Atom atomCcTable prePostX30Hints prePostX30Fn = true := by
  decide +kernel

#guard (synthArm64Atom prePostX30Atom atomCcTable
  { fnCc := 0, frameSize := 16, maxCalleeStack := 0, chunks := [.saved, .pad 8] }).isOk

-- Negative: 8-byte misaligned PreIndex/PostIndex SP adjustment is rejected by `checkArm64Atom`
private def misalignedPrePostAtom : CodeAtom :=
  { id := { unit := "widget", idx := 1 }
    debugName := "widget_prepost_misaligned"
    align := 4
    bytes := wordsToBytesLE [wordStrPreX30Sp8, wordLdrPostX30Sp8, wordRet]
    relocs := [] }

theorem test_prepost_misaligned_atom_reject :
    checkArm64Atom misalignedPrePostAtom atomCcTable prePostX30Hints prePostX30Fn = false := by
  decide +kernel

theorem test_prepost_x30_atom_lower_sound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : AtomSep.SepProp) [AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded prePostX30Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded prePostX30Atom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr prePostX30Atom.id) ctx envCtx
      atomCc1In1Out 16 .sysv prePostX30Fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr onExit prePostX30Atom pl ctx atomCcTable atomCc1In1Out
    prePostX30Hints prePostX30Fn envCtx rfl (fun _ h => h) hCode hVen
    (Bool.and_eq_true _ _ |>.mp test_prepost_x30_atom_check_accept).1
    (Bool.and_eq_true _ _ |>.mp test_prepost_x30_atom_check_accept).2
    (fun _ _ _ _ h => nomatch h)

/-! ### 6B. `NoTpidr` (`checkAtomNoTpidr`, `checkArm64AtomNoTpidr`, `insnUsesTpidr`, `Arm64AbiLowerSoundTermNoTpidr{,With}`) -/

theorem test_insnUsesTpidr_pos_neg :
    (Arm64.decode wordMrsTpidrX0).map insnUsesTpidr = some true ∧
    (Arm64.decode 0xd4000001#32).map insnUsesTpidr = some true ∧
    (Arm64.decode wordAddX0X0_1).map insnUsesTpidr = some false ∧
    (Arm64.decode wordRet).map insnUsesTpidr = some false := by
  decide +kernel

private def pureAdd1Atom : CodeAtom :=
  { id := { unit := "widget", idx := 2 }
    debugName := "widget_add1"
    align := 4
    bytes := wordsToBytesLE [wordAddX0X0_1, wordRet]
    relocs := [] }

private def pureAdd1Hints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 2
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq atomCc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp atomCc1In1Out
          retState := .inReg
          freeSlots := [] } ] }

private def pureAdd1Fn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64]
          ops := [ .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0] ]
          term := .ret [0] } ] }

theorem test_pure_atom_noTpidr_accept :
    checkArm64Atom pureAdd1Atom atomCcTable pureAdd1Hints pureAdd1Fn = true ∧
    checkAtomNoTpidr pureAdd1Atom pureAdd1Hints = true ∧
    checkArm64AtomNoTpidr pureAdd1Atom atomCcTable pureAdd1Hints pureAdd1Fn = true := by
  decide +kernel

#guard (match synthArm64Atom pureAdd1Atom atomCcTable
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [] } with
  | .ok (h, fn) => checkArm64AtomNoTpidr pureAdd1Atom atomCcTable h fn
  | .error _ => false)

theorem test_pure_atom_abiLowerSoundTermNoTpidr_and_With
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : AtomSep.SepProp) [AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded pureAdd1Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded pureAdd1Atom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr pureAdd1Atom.id) ctx envCtx
      atomCc1In1Out 0 .sysv pureAdd1Fn ∧
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr pureAdd1Atom.id) ctx envCtx
      atomCc1In1Out 0 .sysv (FrameChunksAbLayout 0 []) pureAdd1Fn :=
  ⟨arm64AtomBridge_abiLowerSoundTermNoTpidr onExit pureAdd1Atom pl ctx atomCcTable atomCc1In1Out
      pureAdd1Hints pureAdd1Fn envCtx rfl (fun _ h => h) hCode hVen
      test_pure_atom_noTpidr_accept.1 test_pure_atom_noTpidr_accept.2.1
      (fun _ _ _ _ h => nomatch h),
   arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit pureAdd1Atom pl ctx atomCcTable atomCc1In1Out
      pureAdd1Hints pureAdd1Fn envCtx 0 (fun _ => 0) rfl (fun _ h => h) hCode hVen
      test_pure_atom_noTpidr_accept.1 test_pure_atom_noTpidr_accept.2.1
      (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)⟩

private def mrsTpidrAtom : CodeAtom :=
  { id := { unit := "widget", idx := 3 }
    debugName := "widget_mrs_tpidr"
    align := 4
    bytes := wordsToBytesLE [wordMrsTpidrX0, wordRet]
    relocs := [] }

private def mrsTpidrFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64]
          ops := [ .pure .tlsBase [] ]
          term := .ret [0] } ] }

theorem test_mrs_tpidr_atom_accept :
    checkArm64Atom mrsTpidrAtom atomCcTable pureAdd1Hints mrsTpidrFn = true := by
  decide +kernel

theorem test_mrs_tpidr_atom_noTpidr_reject :
    checkAtomNoTpidr mrsTpidrAtom pureAdd1Hints = false ∧
    checkArm64AtomNoTpidr mrsTpidrAtom atomCcTable pureAdd1Hints mrsTpidrFn = false := by
  decide +kernel

#guard (synthArm64Atom mrsTpidrAtom atomCcTable
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [] }).isOk

#guard (match synthArm64Atom mrsTpidrAtom atomCcTable
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [] } with
  | .ok (h, fn) =>
      !checkAtomNoTpidr mrsTpidrAtom h &&
      !checkArm64AtomNoTpidr mrsTpidrAtom atomCcTable h fn
  | .error _ => false)

/-! ### 6C. `BLR` Indirect Calls (`checkArm64AtomBlr` / `synthArm64AtomL2`) -/

private def blrAtom : CodeAtom :=
  { id := { unit := "widget", idx := 4 }
    debugName := "widget_blr_x8"
    align := 4
    bytes := wordsToBytesLE
      [ wordStrPreX30Sp16, wordAddX8X1_0, wordBlrX8, wordLdrPostX30Sp16, wordRet ]
    relocs := [] }

private def blrHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 0
    chunks := [.saved, .pad 8]
    spills := []
    callees := []
    indCalls := [ { offset := 8, ccId := 0, flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq atomCc2In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp atomCc2In1Out
          retState := .inReg
          freeSlots := [-16] } ] }

private def blrFn : V4Fn :=
  { cc := 1
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 0#64) [],
              .pure (.bin .add .w64) [1, 0],
              .callInd 0 0 [3] ]
          term := .ret [0] } ] }

private def blrUnitState : Arm64StepState :=
  { locMap := [(Arm64Loc.x8, 0), (Arm64Loc.x0, 3), (Arm64Loc.x1, 2)]
    spOffset := -16
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp atomCc2In1Out
    retState := .spilled (-16) .w64 }

theorem test_checkArm64AtomBlr_accept :
    (checkArm64AtomBlr atomCcTable atomCc2In1Out blrHints 8 (.blr x8r)
      blrUnitState (.callInd 0 0 [3])).isSome = true := by
  decide +kernel

theorem test_checkArm64AtomBlr_empty_indCalls_reject :
    checkArm64AtomBlr atomCcTable atomCc2In1Out { blrHints with indCalls := [] } 8 (.blr x8r)
      blrUnitState (.callInd 0 0 [3]) = none := by
  decide +kernel

theorem test_blr_atom_check_accept :
    checkArm64AtomNoTpidr blrAtom atomCcTable blrHints blrFn = true := by
  decide +kernel

theorem test_blr_atom_empty_indCalls_reject :
    checkArm64Atom blrAtom atomCcTable { blrHints with indCalls := [] } blrFn = false := by
  decide +kernel

#guard (synthArm64AtomL2 blrAtom atomCcTable
  { fnCc := 1, frameSize := 16, maxCalleeStack := 0, chunks := [.saved, .pad 8],
    indCalls := [ { offset := 8, ccId := 0, flavor := .sysv } ] }).isOk

#guard !(synthArm64AtomL2 blrAtom atomCcTable
  { fnCc := 1, frameSize := 16, maxCalleeStack := 0, chunks := [.saved, .pad 8],
    indCalls := [] }).isOk

/-! ### 6D. Standalone `.adrpHi21` + `.ldst64Lo12` -/

private def adrpLdstAtom : CodeAtom :=
  { id := { unit := "widget", idx := 5 }
    debugName := "widget_standalone_adrp_ldr"
    align := 4
    bytes := wordsToBytesLE [wordAdrpX8Zero, wordNop, wordLdrX0X8Zero, wordRet]
    relocs :=
      [ { offset := 0, kind := .adrpHi21, target := .sym "target_sym" false, addend := 0 },
        { offset := 8, kind := .ldst64Lo12, target := .sym "target_sym" false, addend := 0 } ] }

private def adrpLdstHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    dataRefs := [ { sym := 0, target := .sym "target_sym" false, addend := 0, symAddend := 0 } ]
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq atomCc1In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp atomCc1In1Out
          retState := .inReg
          freeSlots := [] } ] }

private def adrpLdstFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfffffffffffff000#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.symAddr 0 0) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [3, 0],
              .load .w64 0 ]
          term := .ret [0] } ] }

theorem test_standalone_adrp_ldst64_check_accept :
    checkArm64AtomNoTpidr adrpLdstAtom atomCcTable adrpLdstHints adrpLdstFn = true := by
  decide +kernel

theorem test_standalone_adrp_ldst64_empty_dataRefs_reject :
    checkArm64Atom adrpLdstAtom atomCcTable
      { adrpLdstHints with dataRefs := [] } adrpLdstFn = false := by
  decide +kernel

#guard (synthArm64AtomL2 adrpLdstAtom atomCcTable
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [],
    dataRefs := [ { sym := 0, target := .sym "target_sym" false, addend := 0, symAddend := 0 } ] }).isOk

#guard !(synthArm64AtomL2 adrpLdstAtom atomCcTable
  { fnCc := 0, frameSize := 0, maxCalleeStack := 0, chunks := [],
    dataRefs := [] }).isOk

end AtomBridgeTests

end ProofLib.Arm64.Testing.V4.Arm64PrologueAtomicTests
