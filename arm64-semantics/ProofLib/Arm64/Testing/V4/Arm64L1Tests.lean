/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V4

/-!
# End-to-End AArch64 V4 `L0 → L1` Cert 1 Regression Tests (`ProofLib.Arm64.Testing.V4.Arm64L1Tests`)

Exercises `arm64L1BlockChecker`, `arm64_l0ToL1_sound_of_check_acyclic`,
`arm64_l0ToL1_sound_of_check_fuel`, and sharded `arm64_l0ToL1_sound_of_blocks_acyclic` via
`decide +kernel` in both `LeakModel.erased` and `LeakModel.traced`:

1. ALU / Move-Wide / `UDIV` (`.divOp` in traced)
2. Exploded flags (`SUBS`) + `SBCS` carry-polarity inversion (`boolNot` bridge)
3. Branchless `CMP` + `CSEL` / `CSINC` (constant-time select)
4. Multi-SP prologue/epilogue (`SUB`/`ADD SP, SP, #imm`, `PrologueShape.isValidArm64`) +
   `[sp + imm]` spill demotion (`CorePureOp.allocaAddr`) + scalar `LDR`/`STR`
5. Pure `.ditSafe` `Arm64Raw` islands (`UMULH`, `AESE`) in `.erased` & `.traced`
6. Fail-closed `.varTime` `Arm64Raw` island (`FDIV`): passes `.erased`, rejected in `.traced`
7. Multi-block diamond CFG (`B.cond` + `B` + sharded `checkL0L1Slice`) + `BRK` → `unreachable`
8. Cyclic countdown loop (`CBZ` + `SUB` + `B` back-edge) via `arm64_l0ToL1_sound_of_check_fuel`
9. `MRS X0, TPIDR_EL0` → `tlsBase` + whitelisted `SVC #0` syscalls (exiting & non-exiting)
10. Fused `ADRP`+`ADD` → `symAddr`, `LDXR` → `loadAtm`, `STXR` → `storeExcl`, `BL`/tail-call

- **Layer / Role**: AArch64 V4 L1 Cert 1 regression test suite (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.Arm64.V4
open AtomSep.IPM

namespace ProofLib.Arm64.Testing.V4.Arm64L1Tests

private def x0r : Reg := .gpr 0#5
private def x1r : Reg := .gpr 1#5
private def x2r : Reg := .gpr 2#5
private def x3r : Reg := .gpr 3#5
private def x4r : Reg := .gpr 4#5
private def x5r : Reg := .gpr 5#5
private def x8r : Reg := .gpr 8#5
private def x30r : Reg := .gpr 30#5
private def v0r : VReg := 0#5
private def v1r : VReg := 1#5

private def mkTestBlock (addr : BitVec 64) (insns : List Instr) : MachBlock Instr :=
  { addr := addr
    insns := insns
    staticPcs := (List.range insns.length).map fun i => addr + BitVec.ofNat 64 (4 * i) }

private def cc4In1Out : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
private def cc2Vec1Vec : CallConv Arm64Loc := aapcs64CallConv 0 0 2 1 false
private def ccSysExit : CallConv Arm64Loc :=
  mkArm64CallConv
    [Arm64Loc.x8, Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5]
    [] Arm64Loc.aapcs64Preserved 16 false

private def testCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [ (0, aapcs64Default),
      (1, cc4In1Out),
      (2, cc2Vec1Vec),
      (3, ccSysExit),
      (4, aapcs64CallConv 1 1 0 0 false) ]

/-! ## Test 1: ALU + Move-Wide + `UDIV` (`.divOp` in traced mode) -/

private def aluMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x1000#64
          [ .moveWide .W64 .MOVZ x2r 7#16 0,
            .addSubShift .W64 .ADD x2r x0r x2r .LSL 0,
            .dataProc2 .W64 .UDIV x0r x2r x1r,
            .ret x30r ] ] }

-- Entry params: argLocs = [x0, x1] => ofParams = [(x1, 0), (x0, 1)]
-- MOVZ x2, #7       => [const 7]           => x2=0, x1=1, x0=2
-- ADD x2, x0, x2    => [bin .add [2, 0]]   => x2=0, x1=2, x0=3
-- UDIV x0, x2, x1   => [bin .udiv [0, 2]]  => x0=0, x2=1, x1=3
-- RET               => ret [0]
private def aluFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 7#64) [],
              .pure (.bin .add .w64) [2, 0],
              .pure (.bin .udiv .w64) [0, 2] ]
          term := .ret [0] } ] }

private def aluHints : Arm64BlockHints := arm64DefaultHints aapcs64Default

theorem test_alu_udiv_erased_check :
    checkL0L1 (arm64CheckData .erased testCcTable aluHints aluMcfg) aluMcfg aluFn = true := by
  decide +kernel

theorem test_alu_udiv_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints aluMcfg) aluMcfg aluFn = true := by
  decide +kernel

theorem test_alu_udiv_sound (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm aluMcfg) ∗
      L1EntryRel arm64L0Machine lm cfg aapcs64Default fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg aluFn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit 0x1000#64
      (L1ExitRel arm64L0Machine lm cfg aapcs64Default fs post tailPost) := by
  cases lm with
  | erased =>
      exact arm64_l0ToL1_sound_of_check_acyclic .erased testCcTable aluHints aluMcfg aluFn
        (by decide +kernel) test_alu_udiv_erased_check aapcs64Default rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (aluMcfg.blocks[0]) rfl
  | traced =>
      exact arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable aluHints aluMcfg aluFn
        (by decide +kernel) test_alu_udiv_traced_check aapcs64Default rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (aluMcfg.blocks[0]) rfl

/-! ## Test 2: Exploded Flags (`SUBS`) + `SBCS` Carry-Polarity Inversion (`boolNot` Bridge) -/

private def sbcsMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x2000#64
          [ .addSubShift .W64 .SUBS x0r x0r x2r .LSL 0,
            .addSubCarry .W64 .SUBS x0r x1r x3r,
            .ret x30r ] ] }

-- Entry params: [x0, x1, x2, x3] => x3=0, x2=1, x1=2, x0=3
-- SUBS x0, x0, x2 (6 ops pushed):
--   op0: bin .sub [3, 1]      (res:    depth 1)  [x3=1,x2=2,x1=3,x0=4]
--   op1: const 0              (zero:   depth 2)
--   op2: cmp .slt [1, 0]      (flagN:  depth 3)
--   op3: cmp .eq  [2, 1]      (flagZ:  depth 4)
--   op4: cmp .uge [7, 5]      (flagC:  depth 5)  -- inverted borrow!
--   op5: ovf .subS [8, 6]     (flagV:  depth 6)
--   Post SUBS: flagV=0, flagC=1, flagZ=2, flagN=3, x0=5, x3=6, x2=7, x1=8
-- SBCS x0, x1, x3 (8 ops pushed):
--   op0: boolNot [1]          (bIn:    depth 1)  [x3=7, x1=9]
--   op1: sbb [9, 7, 0]        (res:    depth 2)  [bIn=1, x3=8, x1=10]
--   op2: sbbBorrow [10, 8, 1] (bOut:   depth 3)
--   op3: boolNot [0]          (flagC:  depth 4)  -- inverted borrow-out!
--   op4: sbbOvf [12, 10, 3]   (flagV:  depth 5)
--   op5: const 0              (zero:   depth 6)
--   op6: cmp .slt [4, 0]      (flagN:  depth 7)
--   op7: cmp .eq  [5, 1]      (flagZ:  depth 8)
--   Post SBCS: x0=6 (res at op1, 8-1-1=6)
private def sbcsFn : V4Fn :=
  { cc := 1
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64, .int .w64, .int .w64]
          ops :=
            [ -- SUBS x0, x0, x2
              .pure (.bin .sub .w64) [3, 1],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [1, 0],
              .pure (.cmp .eq .w64) [2, 1],
              .pure (.cmp .uge .w64) [7, 5],
              .pure (.ovf .subS .w64) [8, 6],
              -- SBCS x0, x1, x3 (with boolNot carry polarity inversion)
              .pure .boolNot [1],
              .pure (.sbb .w64) [9, 7, 0],
              .pure (.sbbBorrow .w64) [10, 8, 1],
              .pure .boolNot [0],
              .pure (.sbbOvf .w64) [12, 10, 3],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [4, 0],
              .pure (.cmp .eq .w64) [5, 1] ]
          term := .ret [6] } ] }

private def sbcsHints : Arm64BlockHints := arm64DefaultHints cc4In1Out

theorem test_sbcs_erased_check :
    checkL0L1 (arm64CheckData .erased testCcTable sbcsHints sbcsMcfg) sbcsMcfg sbcsFn = true := by
  decide +kernel

theorem test_sbcs_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable sbcsHints sbcsMcfg) sbcsMcfg sbcsFn = true := by
  decide +kernel

theorem test_sbcs_traced_sound (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State) :
    (l1Ctx arm64L0Machine .traced (arm64CfgCtx .traced sbcsMcfg) ∗
      L1EntryRel arm64L0Machine .traced cfg cc4In1Out fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .traced envCtx cfg sbcsFn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit 0x2000#64
      (L1ExitRel arm64L0Machine .traced cfg cc4In1Out fs post tailPost) :=
  arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable sbcsHints sbcsMcfg sbcsFn
    (by decide +kernel) test_sbcs_traced_check cc4In1Out rfl
    envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (sbcsMcfg.blocks[0]) rfl

/-! ## Test 3: Branchless `CMP` + `CSEL` / `CSINC` (Constant-Time Select) -/

private def cselMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x3000#64
          [ .addSubShift .W64 .SUBS .xzr x0r x1r .LSL 0,
            .condSelect .W64 .CSEL x0r x0r x1r .EQ,
            .condSelect .W64 .CSINC x0r x0r x1r .NE,
            .ret x30r ] ] }

-- Entry: x1=0, x0=1
-- CMP x0, x1 (SUBS xzr, x0, x1, 6 ops):
--   op0: bin .sub [1, 0]
--   op1: const 0
--   op2: cmp .slt [1, 0]   (N)
--   op3: cmp .eq  [2, 1]   (Z)
--   op4: cmp .uge [5, 4]   (C)
--   op5: ovf .subS [6, 5]  (V)
--   Post CMP: V=0, C=1, Z=2, N=3, x1=6, x0=7
-- CSEL x0, x0, x1, EQ (1 op: arm64CondOps .EQ = ([], Z=2)):
--   op0: select (.int .w64) [2, 7, 6]
--   Post CSEL: x0=0, V=1, C=2, Z=3, N=4, x1=7
-- CSINC x0, x0, x1, NE (4 ops: arm64CondOps .NE = ([boolNot [3]], 0)):
--   op0: boolNot [3]       (condH at depth 1; x0=1, x1=8)
--   op1: const 1           (depth 2; x0=2, x1=9)
--   op2: bin .add [9, 0]   (depth 3; x0=3, cond=2)
--   op3: select (.int .w64) [2, 3, 0]
--   Post CSINC: x0=0
private def cselFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ -- CMP x0, x1
              .pure (.bin .sub .w64) [1, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [1, 0],
              .pure (.cmp .eq .w64) [2, 1],
              .pure (.cmp .uge .w64) [5, 4],
              .pure (.ovf .subS .w64) [6, 5],
              -- CSEL x0, x0, x1, EQ
              .pure (.select (.int .w64)) [2, 7, 6],
              -- CSINC x0, x0, x1, NE
              .pure .boolNot [3],
              .pure (.const .w64 1#64) [],
              .pure (.bin .add .w64) [9, 0],
              .pure (.select (.int .w64)) [2, 3, 0] ]
          term := .ret [0] } ] }

theorem test_csel_erased_check :
    checkL0L1 (arm64CheckData .erased testCcTable aluHints cselMcfg) cselMcfg cselFn = true := by
  decide +kernel

theorem test_csel_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints cselMcfg) cselMcfg cselFn = true := by
  decide +kernel

/-! ## Test 4: Multi-SP Prologue/Epilogue + `[sp + imm]` Spill Demotion + Scalar `LDR`/`STR` -/

private def spillSlot0 : SpillSlotDesc :=
  { slot := 0, offsetFromEntrySp := -48, size := 16 }

private def multiSpMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4000#64
          [ .addSubImm .W64 .SUB .sp .sp 32#12 false,
            .addSubImm .W64 .SUB .sp .sp 16#12 false,
            .str .X64 x0r (.Offset .sp 8#64),
            .ldr .W64 .X64 false x0r (.Offset .sp 8#64),
            .addSubImm .W64 .ADD .sp .sp 48#12 false,
            .ret x30r ] ] }

theorem test_multi_sp_prologue_scan_valid :
    (scanArm64Prologue (multiSpMcfg.blocks[0])).isValidArm64 = true := by
  decide +kernel

-- Entry: x1=0, x0=1, sp untracked (baseSpOps reads .undef .w64? Wait: sp is tracked when in locMap
-- or let's verify using a CallingConv with sp? No, sp is excluded from argLocs in AAPCS64;
-- checkSpillDemotePrefix uses baseSpOps -> if sp is not in locMap, baseSpOps checks none!
-- Let's also verify direct scalar LDR/STR on x0/x1 + multi-SP SUB/ADD SP!)
private def memMultiSpMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4100#64
          [ .addSubImm .W64 .SUB .sp .sp 32#12 false,
            .addSubImm .W64 .SUB .sp .sp 16#12 false,
            .str .X64 x1r (.Offset x0r 0#64),
            .ldr .W64 .X64 false x0r (.Offset x0r 0#64),
            .addSubImm .W64 .ADD .sp .sp 48#12 false,
            .ret x30r ] ] }

-- Entry: x1=0, x0=1
-- SUB SP, SP, #32  => [] (spOffset = -32)
-- SUB SP, SP, #16  => [] (spOffset = -48)
-- STR x1, [x0, #0] => [.store .w64 1 0] (0 values pushed; x1=0, x0=1)
-- LDR x0, [x0, #0] => [.load .w64 1]    (1 value pushed; x0=0)
-- ADD SP, SP, #48  => [] (spOffset = 0)
-- RET              => .ret [0]
private def memMultiSpFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .store .w64 1 0,
              .load .w64 1 ]
          term := .ret [0] } ] }

theorem test_multi_sp_ldr_str_erased_check :
    checkL0L1 (arm64CheckData .erased testCcTable aluHints memMultiSpMcfg) memMultiSpMcfg memMultiSpFn = true := by
  decide +kernel

theorem test_multi_sp_ldr_str_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints memMultiSpMcfg) memMultiSpMcfg memMultiSpFn = true := by
  decide +kernel

-- Direct spill-demotion check (`[sp + 8]` -> `CorePureOp.allocaAddr 0 8` via `checkSpillDemote`)
private def spillDemoteSt : Arm64StepState :=
  { locMap := [(Arm64Loc.sp, 0), (Arm64Loc.x0, 1)]
    spOffset := -48
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp aapcs64Default
    retState := .inReg
    spills := [spillSlot0] }

private def spillDemoteStrOps : List Op :=
  [ .pure (.allocaAddr 0 8) [],
    .pure (.const .w64 8#64) [],
    .pure (.bin .add .w64) [2, 0],
    .pure (.cmp .eq .w64) [2, 0],
    .assert 0 ] ++
  spAlignAssertOps 4 ++
  [ .store .w64 7 9 ]

private def spillDemoteLdrOps : List Op :=
  [ .pure (.allocaAddr 0 8) [],
    .pure (.const .w64 8#64) [],
    .pure (.bin .add .w64) [2, 0],
    .pure (.cmp .eq .w64) [2, 0],
    .assert 0 ] ++
  spAlignAssertOps 4 ++
  [ .load .w64 7 ]

theorem test_spill_demote_str_check :
    (checkArm64Insn .traced aapcs64Default 0x4008#64
      (.str .X64 x0r (.Offset .sp 8#64)) spillDemoteSt spillDemoteStrOps).isSome = true := by
  decide +kernel

theorem test_spill_demote_ldr_check :
    (checkArm64Insn .traced aapcs64Default 0x400c#64
      (.ldr .W64 .X64 false x0r (.Offset .sp 8#64)) spillDemoteSt spillDemoteLdrOps).isSome = true := by
  decide +kernel

/-! ## Test 5: Pure `.ditSafe` `Arm64Raw` Islands (`UMULH` & `AESE`) -/

private def umulhMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x5000#64
          [ .dataProc3 .W64 .UMULH x0r x0r x1r .xzr,
            .ret x30r ] ] }

private def umulhFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [ .isaRaw Arm64RawId.umulh.toRawId [1, 0] ]
          term := .ret [0] } ] }

theorem test_umulh_ditSafe_erased_check :
    checkL0L1 (arm64CheckData .erased testCcTable aluHints umulhMcfg) umulhMcfg umulhFn = true := by
  decide +kernel

theorem test_umulh_ditSafe_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints umulhMcfg) umulhMcfg umulhFn = true := by
  decide +kernel

theorem test_umulh_ditSafe_traced_sound (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State) :
    (l1Ctx arm64L0Machine .traced (arm64CfgCtx .traced umulhMcfg) ∗
      L1EntryRel arm64L0Machine .traced cfg aapcs64Default fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .traced envCtx cfg umulhFn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit 0x5000#64
      (L1ExitRel arm64L0Machine .traced cfg aapcs64Default fs post tailPost) :=
  arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable aluHints umulhMcfg umulhFn
    (by decide +kernel) test_umulh_ditSafe_traced_check aapcs64Default rfl
    envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (umulhMcfg.blocks[0]) rfl

private def aeseMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x5100#64
          [ .aes .AESE v0r v1r,
            .ret x30r ] ] }

private def aeseFn : V4Fn :=
  { cc := 2
    entry := 0
    blocks :=
      [ { params := [.v128, .v128]
          ops := [ .isaRaw Arm64RawId.aese.toRawId [1, 0] ]
          term := .ret [0] } ] }

private def vecHints : Arm64BlockHints := arm64DefaultHints cc2Vec1Vec

theorem test_aese_ditSafe_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable vecHints aeseMcfg) aeseMcfg aeseFn = true := by
  decide +kernel

/-! ## Test 6: Fail-Closed `.varTime` `Arm64Raw` Island (`FDIV D0, D0, D1`) -/

private def fdivMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x6000#64
          [ .fpDataProc2 0b01#2 v1r 0b0001#4 v0r v0r,
            .ret x30r ] ] }

private def fdivFn : V4Fn :=
  { cc := 2
    entry := 0
    blocks :=
      [ { params := [.v128, .v128]
          ops := [ .isaRaw Arm64RawId.fdivF64.toRawId [1, 0] ]
          term := .ret [0] } ] }

/-- `.varTime` `FDIV` is accepted under `LeakModel.erased`. -/
theorem test_fdiv_varTime_erased_passes :
    checkL0L1 (arm64CheckData .erased testCcTable vecHints fdivMcfg) fdivMcfg fdivFn = true := by
  decide +kernel

/-- `.varTime` `FDIV` MUST fail closed (`false`) under `LeakModel.traced`. -/
theorem test_fdiv_varTime_traced_fails_closed :
    checkL0L1 (arm64CheckData .traced testCcTable vecHints fdivMcfg) fdivMcfg fdivFn = false := by
  decide +kernel

theorem test_fdiv_erased_sound (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State) :
    (l1Ctx arm64L0Machine .erased (arm64CfgCtx .erased fdivMcfg) ∗
      L1EntryRel arm64L0Machine .erased cfg cc2Vec1Vec fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .erased envCtx cfg fdivFn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit 0x6000#64
      (L1ExitRel arm64L0Machine .erased cfg cc2Vec1Vec fs post tailPost) :=
  arm64_l0ToL1_sound_of_check_acyclic .erased testCcTable vecHints fdivMcfg fdivFn
    (by decide +kernel) test_fdiv_varTime_erased_passes cc2Vec1Vec rfl
    envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (fdivMcfg.blocks[0]) rfl

/-! ## Test 7: Diamond CFG (`CMP` + `B.cond` + `B`) + Sharded `checkL0L1Slice` + `BRK` -/

private def diamondMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x7000#64
          [ .addSubShift .W64 .SUBS .xzr x0r x1r .LSL 0,
            .bCond .EQ 0x10#64 ],        -- 0x7004 + 0x10 = 0x7014 (blk 2); else 0x7008 (blk 1)
        mkTestBlock 0x7008#64
          [ .addSubImm .W64 .SUB x0r x0r 1#12 false,
            .b 0x14#64 ],                -- 0x700c + 0x14 = 0x7020 (blk 3)
        mkTestBlock 0x7014#64
          [ .addSubImm .W64 .ADD x0r x0r 1#12 false,
            .b 0x8#64 ],                 -- 0x7018 + 0x8  = 0x7020 (blk 3)
        mkTestBlock 0x7020#64
          [ .ret x30r ] ] }

private def diamondHints : Arm64BlockHints :=
  arm64DefaultHints aapcs64Default
    (extraLocs := fun bid =>
      if bid == 1 || bid == 2 || bid == 3 then [(Arm64Loc.x0, 0)] else [])

private def diamondFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.bin .sub .w64) [1, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .slt .w64) [1, 0],
              .pure (.cmp .eq .w64) [2, 1],
              .pure (.cmp .uge .w64) [5, 4],
              .pure (.ovf .subS .w64) [6, 5] ]
          -- Post CMP: V=0, C=1, Z=2, N=3, x1=6, x0=7
          term := .condBr 2 2 [7] 1 [7] },
        { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 1#64) [],
              .pure (.bin .sub .w64) [1, 0] ]
          term := .br 3 [0] },
        { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 1#64) [],
              .pure (.bin .add .w64) [1, 0] ]
          term := .br 3 [0] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

theorem test_diamond_check :
    checkL0L1 (arm64CheckData .traced testCcTable diamondHints diamondMcfg) diamondMcfg diamondFn = true := by
  decide +kernel

theorem test_diamond_sharded_sound (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State) :
    (l1Ctx arm64L0Machine .traced (arm64CfgCtx .traced diamondMcfg) ∗
      L1EntryRel arm64L0Machine .traced cfg aapcs64Default fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .traced envCtx cfg diamondFn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit 0x7000#64
      (L1ExitRel arm64L0Machine .traced cfg aapcs64Default fs post tailPost) := by
  let D := arm64CheckData .traced testCcTable diamondHints diamondMcfg
  have hS0 := l0L1Slice_ok D diamondMcfg diamondFn 0 2 (by decide +kernel)
  have hS1 := l0L1Slice_ok D diamondMcfg diamondFn 2 2 (by decide +kernel)
  have hAll : L0L1BlocksOk D diamondMcfg diamondFn := ListForall2.append_zipIdx 2 hS0 hS1
  exact arm64_l0ToL1_sound_of_blocks_acyclic .traced testCcTable diamondHints diamondMcfg diamondFn
    (by decide +kernel) (by decide +kernel) hAll aapcs64Default rfl
    envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (diamondMcfg.blocks[0]) rfl

-- Cold panic block (`UDF #0` → `Term.unreachable`)
private def panicMcfg : MachCFG Instr :=
  { entry := 0
    blocks := [ mkTestBlock 0x7500#64 [ .udf 0#16 ] ] }

private def panicFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks := [ { params := [.int .w64, .int .w64], ops := [], term := .unreachable } ] }

theorem test_brk_unreachable_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints panicMcfg) panicMcfg panicFn = true := by
  decide +kernel

/-! ## Test 8: Cyclic Countdown Loop (`CBZ` + `SUB` + `B`) via `arm64_l0ToL1_sound_of_check_fuel` -/

private def loopMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x8000#64
          [ .cbz .W64 false x0r 0x10#64 ],     -- 0x8000 + 0x10 = 0x8010 (blk 2); else 0x8004 (blk 1)
        mkTestBlock 0x8004#64
          [ .addSubImm .W64 .SUB x0r x0r 1#12 false,
            .b (0#64 - 8#64) ],                -- 0x8008 - 8 = 0x8000 (blk 0 back-edge!)
        mkTestBlock 0x8010#64
          [ .ret x30r ] ] }

private def cc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false

private def loopHints : Arm64BlockHints :=
  arm64DefaultHints cc1In1Out
    (extraLocs := fun bid => if bid == 1 || bid == 2 then [(Arm64Loc.x0, 0)] else [])

private def loopFn : V4Fn :=
  { cc := 4
    entry := 0
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0] ]
          term := .condBr 0 2 [2] 1 [2] },
        { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 1#64) [],
              .pure (.bin .sub .w64) [1, 0] ]
          term := .br 0 [0] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

theorem test_cyclic_loop_erased_check :
    checkL0L1 (arm64CheckData .erased testCcTable loopHints loopMcfg) loopMcfg loopFn = true := by
  decide +kernel

theorem test_cyclic_loop_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable loopHints loopMcfg) loopMcfg loopFn = true := by
  decide +kernel

theorem test_cyclic_loop_fuel_sound (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State)
    (fuel : Nat) :
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm loopMcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc1In1Out fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg loopFn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit 0x8000#64
      (L1FuelPost arm64L0Machine lm cfg cc1In1Out loopMcfg fs loopHints.entryLocs
        loopHints.blkSpOff loopHints.blkSaved loopHints.blkRetState post tailPost) := by
  cases lm with
  | erased =>
      exact arm64_l0ToL1_sound_of_check_fuel .erased testCcTable loopHints loopMcfg loopFn
        test_cyclic_loop_erased_check cc1In1Out rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (loopMcfg.blocks[0]) rfl fuel
  | traced =>
      exact arm64_l0ToL1_sound_of_check_fuel .traced testCcTable loopHints loopMcfg loopFn
        test_cyclic_loop_traced_check cc1In1Out rfl
        envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (loopMcfg.blocks[0]) rfl fuel

/-! ## Test 9: `MRS X0, TPIDR_EL0` (`tlsBase`) + Whitelisted `SVC #0` Syscalls -/

private def tlsMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x9000#64
          [ .sysReg true 0x5e82#15 x0r,
            .ret x30r ] ] }

private def tlsFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [ .pure .tlsBase [] ]
          term := .ret [0] } ] }

theorem test_mrs_tpidr_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints tlsMcfg) tlsMcfg tlsFn = true := by
  decide +kernel

-- Exiting SVC #0 (`SYS_exit_group = 94#64`)
-- ccSysExit argLocs = [x8, x0, x1, x2, x3, x4, x5]
-- ofParams: x5=0, x4=1, x3=2, x2=3, x1=4, x0=5, x8=6
-- matchArm64SvcExitingOps:
--   op0: const 94          (depth 1) => nrCmp = nrVar + 1 = 7
--   op1: cmp .eq [7, 0]    (depth 2) => x8=8, x0=7, x1=6, x2=5, x3=4, x4=3, x5=2
--   op2: assert 0          (depth 2)
--   op3: syscall 8 [7, 6, 5, 4, 3, 2]
--   term: unreachable
private def svcExitMcfg : MachCFG Instr :=
  { entry := 0
    blocks := [ mkTestBlock 0x9100#64 [ .system false 0#16 ] ] }

private def svcExitFn : V4Fn :=
  { cc := 3
    entry := 0
    blocks :=
      [ { params := List.replicate 7 (.int .w64)
          ops :=
            [ .pure (.const .w64 94#64) [],
              .pure (.cmp .eq .w64) [7, 0],
              .assert 0,
              .syscall 8 [7, 6, 5, 4, 3, 2] ]
          term := .unreachable } ] }

private def svcExitHints : Arm64BlockHints := arm64DefaultHints ccSysExit

theorem test_svc_exit_group_erased_check :
    checkL0L1 (arm64CheckData .erased testCcTable svcExitHints svcExitMcfg) svcExitMcfg svcExitFn = true := by
  decide +kernel

theorem test_svc_exit_group_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable svcExitHints svcExitMcfg) svcExitMcfg svcExitFn = true := by
  decide +kernel

theorem test_svc_exit_group_traced_sound (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fs : FrameState Arm64Loc) (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State) :
    (l1Ctx arm64L0Machine .traced (arm64CfgCtx .traced svcExitMcfg) ∗
      L1EntryRel arm64L0Machine .traced cfg ccSysExit fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .traced envCtx cfg svcExitFn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit 0x9100#64
      (L1ExitRel arm64L0Machine .traced cfg ccSysExit fs post tailPost) :=
  arm64_l0ToL1_sound_of_check_acyclic .traced testCcTable svcExitHints svcExitMcfg svcExitFn
    (by decide +kernel) test_svc_exit_group_traced_check ccSysExit rfl
    envCtx cfg fs post tailPost onExit entryArgs tr0 s0 (svcExitMcfg.blocks[0]) rfl

-- Non-exiting SVC #0 (`checkArm64NoExitInsn`)
private def svcNoExitSt : Arm64StepState :=
  { locMap := @LocMap.ofParams Arm64Loc arm64LocDecEq ccSysExit.argLocs
    spOffset := 0
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp ccSysExit
    retState := .inReg }

theorem test_svc_noExit_insn_check :
    (checkArm64NoExitInsn .traced ccSysExit 0x9200#64 (.system false 0#16)
      svcNoExitSt [.syscall 6 [5, 4, 3, 2, 1, 0]]).isSome = true := by
  decide +kernel

/-! ## Test 10: Fused `ADRP`+`ADD` → `symAddr`, `LDXR` → `loadAtm`, `STXR` → `storeExcl`, `BL`/Tail-Call -/

private def adrpAddMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0xa000#64
          [ .adr true x0r 0x1000#64,            -- page(0xa000) + 0x1000 = 0xb000
            .addSubImm .W64 .ADD x0r x0r 0x40#12 false,
            .ret x30r ] ] }

private def adrpAddFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.symAddr 42 0) [],
              .pure (.const .w64 0xb040#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0 ]
          term := .ret [2] } ] }

theorem test_adrp_add_symAddr_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints adrpAddMcfg) adrpAddMcfg adrpAddFn = true := by
  decide +kernel

-- LDXR X0, [X0] → Op.loadAtm
private def ldxrMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0xa100#64
          [ .ldxr .X64 true x0r x0r,
            .ret x30r ] ] }

private def ldxrFn : V4Fn :=
  { cc := 0
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := natAlignAssertOps 1 .X64 ++ [ .loadAtm .w64 .acquire 5 ]
          term := .ret [0] } ] }

theorem test_ldxr_loadAtm_traced_check :
    checkL0L1 (arm64CheckData .traced testCcTable aluHints ldxrMcfg) ldxrMcfg ldxrFn = true := by
  decide +kernel

-- STXR W2, X1, [X0] → Op.storeExcl
private def stxrSt : Arm64StepState :=
  { locMap := [(Arm64Loc.x1, 0), (Arm64Loc.x0, 1)]
    spOffset := 0
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp aapcs64Default
    retState := .inReg }

private def stxrOps : List Op :=
  natAlignAssertOps 1 .X64 ++
  [ .storeExcl .w64 .release 5 4,
    .pure (.const .w64 0#64) [],
    .pure (.const .w64 1#64) [],
    .pure (.select (.int .w64)) [2, 1, 0] ]

theorem test_stxr_storeExcl_check :
    (checkArm64StxrInsn .erased aapcs64Default (.stxr .X64 true x2r x0r x1r)
      stxrSt stxrOps).isSome = true := by
  decide +kernel

-- BL & Tail-Call B checks
private def callSt : Arm64StepState :=
  { locMap := [(Arm64Loc.x1, 0), (Arm64Loc.x0, 1)]
    spOffset := 0
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp aapcs64Default
    retState := .spilled (-8) .w64 }

private def callNextSt : Arm64StepState :=
  { callSt with locMap := arm64CallNextLocMap callSt.locMap aapcs64Default }

theorem test_bl_call_check :
    checkArm64CallInsn testCcTable aapcs64Default (.bl 0x100#64)
      callSt callNextSt [.call 7 0 [1, 0]] = true := by
  decide +kernel

private def tailCallSt : Arm64StepState :=
  { locMap := [(Arm64Loc.x1, 0), (Arm64Loc.x0, 1)]
    spOffset := 0
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp aapcs64Default
    retState := .inReg }

theorem test_tailCall_b_check :
    checkArm64TailCallTerm testCcTable aapcs64Default (.b 0x200#64)
      tailCallSt [] (.tailCall 8 0 [1, 0]) = true := by
  decide +kernel

-- BFM (BFI / BFXIL) checks: both `imms < immr` (`bfi`) and `imms ≥ immr` (`bfxil`)
private def bfmSt : Arm64StepState :=
  { locMap := [(Arm64Loc.x1, 0), (Arm64Loc.x0, 1)]
    spOffset := 0
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp aapcs64Default
    retState := .inReg }

theorem test_bfm_bfi_w32_check :
    (checkArm64AluInsn .erased aapcs64Default
      (.bitfield .W32 .BFM x0r x1r 26 5) bfmSt
      (aluBfmOps .W32 x0r x1r 26 5 bfmSt.locMap).get!).isSome = true := by
  decide +kernel

theorem test_bfm_bfxil_w64_check :
    (checkArm64AluInsn .erased aapcs64Default
      (.bitfield .W64 .BFM x0r x1r 4 11) bfmSt
      (aluBfmOps .W64 x0r x1r 4 11 bfmSt.locMap).get!).isSome = true := by
  decide +kernel

theorem test_bfm_wrong_ops_reject :
    (checkArm64AluInsn .erased aapcs64Default
      (.bitfield .W32 .BFM x0r x1r 26 5) bfmSt []).isNone = true := by
  decide +kernel

end ProofLib.Arm64.Testing.V4.Arm64L1Tests
