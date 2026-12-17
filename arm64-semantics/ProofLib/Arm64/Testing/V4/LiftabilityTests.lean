/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Decode
public import ProofLib.Core.V4.L2.Raise
public import ProofLib.Arm64.V4

/-!
# End-to-End AArch64 V4 Liftability & SIMD Coverage Regression Tests

Kernel-checked (`0 sorry`, standard axioms only) end-to-end Cert 1 (`L0 → L1`), `V4Fn.wf`,
`L2.raiseFn_refines`, and `FEAT_DIT` tests covering:

1. Core pure `UMULH` & `SMULH` (`CorePureOp.bin .mulhU/.mulhS .w64`, zero islands) in both
   `LeakModel.erased` and `LeakModel.traced`, plus legacy `Arm64RawId.umulh` compatibility
2. Scalar + `Q128` `LdrSimd` / `StrSimd` (`B8`/`H16`/`S32`/`D64`/`Q128`) with `.ditSafe`
   `0x100..0x107` scalar↔`v128` bitcasts in `.erased` and `.traced`
3. Bitwise GPR ↔ vector `FmovGprVec` transfers (`0x110..0x115`, `.varTime`): passes `.erased`,
   fails closed in `.traced` (`emitLeak = pure False` and `checkArm64Insn`/`checkL0L1` rejection)
4. Parameterized `Arm64RawSimd` families (`0x200..0x7fff`):
   - `SimdThreeSame` (2-arg `.ditSafe`, 3-arg `BSL`, and `.leakInputs` `UQSUB`)
   - `SimdTwoRegMisc` (`REV64`, `CNT.8B`, `NOT`, `CMLT #0`, `CMGE #0`)
   - `SimdAcrossLanes` (`ADDV`, `UMAXV`)
   - `SimdPermute` (`UZP1`), `SimdExt` (`EXT`), `SimdAddpScalar` (`ADDP`), `SimdTbl` (`TBL`)
   - `SimdInsDup` (`DUP` GPR/elem, `INS` GPR, `UMOV`)
   - `SimdImmShift` (`SHL`, 2-arg `USRA`, 1-arg `SHRN` vs 2-arg `SHRN2` with distinct `0x4000` `RawId`s)
   - Extended NEON & ARMv8.2 SHA-2/SHA-512 islands (`modImmRmw`, `XTN2`, `MLA`, `UMAXP`, `SQDMULH`,
     `DUP` scalar, `SMLAL`, `SHA256*`, `SHA512*`) plus `.varTime` vector `FNEG` fail-closed CT test
   - AdvSIMD structure memory ops (`LD1R`, `LD1`/`ST1` single-lane & `st1SinglePost`, `LD1`/`ST1`
     multi-register, and `LD2`/`ST2` interleaved with post-index writeback)
5. Frozen `RawId` parity against `tools/vdec/vdec-arm64/src/raw_islands.rs`

- **Layer / Role**: AArch64 V4 liftability regression suite (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2
open ProofLib.Arm64.V4
open AtomSep.IPM

namespace ProofLib.Arm64.Testing.V4.LiftabilityTests

public def x0r : Reg := .gpr 0#5
public def x1r : Reg := .gpr 1#5
public def x2r : Reg := .gpr 2#5
private def x30r : Reg := .gpr 30#5
public def v0r : VReg := 0#5
private def v1r : VReg := 1#5
private def v2r : VReg := 2#5
private def v3r : VReg := 3#5
private def v4r : VReg := 4#5

private def mkTestBlock (addr : BitVec 64) (insns : List Instr) : MachBlock Instr :=
  { addr := addr
    insns := insns
    staticPcs := (List.range insns.length).map fun i => addr + BitVec.ofNat 64 (4 * i) }

public def cc2Gpr1Vec : CallConv Arm64Loc := aapcs64CallConv 2 0 0 1 false
public def cc1Vec1Gpr : CallConv Arm64Loc := aapcs64CallConv 0 1 1 0 false
public def cc1Gpr1Gpr : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
public def cc3Vec1Vec : CallConv Arm64Loc := aapcs64CallConv 0 0 3 1 false
public def cc2Vec1Vec : CallConv Arm64Loc := aapcs64CallConv 0 0 2 1 false
public def cc2Gpr2Vec1Gpr : CallConv Arm64Loc := aapcs64CallConv 2 1 2 0 false
public def cc1Gpr2Vec1Gpr : CallConv Arm64Loc := aapcs64CallConv 1 1 2 0 false

public def testCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [ (0, aapcs64Default), (1, cc2Gpr1Vec), (2, cc1Vec1Gpr), (3, cc1Gpr1Gpr),
      (4, cc3Vec1Vec), (5, cc2Vec1Vec), (6, cc2Gpr2Vec1Gpr), (7, cc1Gpr2Vec1Gpr) ]

private def hints0 : Arm64BlockHints := arm64DefaultHints aapcs64Default
private def hints1 : Arm64BlockHints := arm64DefaultHints cc2Gpr1Vec
public def hints2 : Arm64BlockHints := arm64DefaultHints cc1Vec1Gpr
public def hints3 : Arm64BlockHints := arm64DefaultHints cc1Gpr1Gpr
private def hints4 : Arm64BlockHints := arm64DefaultHints cc3Vec1Vec
public def hints5 : Arm64BlockHints := arm64DefaultHints cc2Vec1Vec
private def hints6 : Arm64BlockHints := arm64DefaultHints cc2Gpr2Vec1Gpr
private def hints7 : Arm64BlockHints := arm64DefaultHints cc1Gpr2Vec1Gpr

public def mkStepState (cc : CallConv Arm64Loc) (lm : LocMap Arm64Loc) : Arm64StepState :=
  { locMap := lm, spOffset := 0
    savedMap := @PreservedMap.allInReg Arm64Loc arm64LocDecEq Arm64Loc.sp cc
    retState := .inReg }

public def Cert1Sound (lm : LeakModel) (cc : CallConv Arm64Loc) (addr : BitVec 64)
    (mcfg : MachCFG Instr) (fn : V4Fn) : Prop :=
  ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect RegWidth)) (s0 : _root_.Arm64.State),
    (l1Ctx arm64L0Machine lm (arm64CfgCtx lm mcfg) ∗
      L1EntryRel arm64L0Machine lm cfg cc fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch lm envCtx cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit addr
      (L1ExitRel arm64L0Machine lm cfg cc fs post tailPost)

private theorem cert1Sound_of_check (lm : LeakModel) (hints : Arm64BlockHints)
    (mcfg : MachCFG Instr) (fn : V4Fn) {cc : CallConv Arm64Loc} {entryMb : MachBlock Instr}
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hChk : checkL0L1 (arm64CheckData lm testCcTable hints mcfg) mcfg fn = true)
    (hCc : testCcTable.lookup fn.cc = some cc)
    (hEntry : mcfg.blocks[mcfg.entry]? = some entryMb) :
    Cert1Sound lm cc entryMb.addr mcfg fn :=
  fun envCtx cfg fs post tailPost onExit entryArgs tr0 s0 =>
    arm64_l0ToL1_sound_of_check_acyclic lm testCcTable hints mcfg fn
      hAcyc hChk cc hCc envCtx cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntry

private theorem cert1Sound_both (hints : Arm64BlockHints) (mcfg : MachCFG Instr) (fn : V4Fn)
    {cc : CallConv Arm64Loc} {entryMb : MachBlock Instr}
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hErased : checkL0L1 (arm64CheckData .erased testCcTable hints mcfg) mcfg fn = true)
    (hTraced : checkL0L1 (arm64CheckData .traced testCcTable hints mcfg) mcfg fn = true)
    (hCc : testCcTable.lookup fn.cc = some cc)
    (hEntry : mcfg.blocks[mcfg.entry]? = some entryMb) :
    ∀ lm, Cert1Sound lm cc entryMb.addr mcfg fn := by
  intro lm
  cases lm with
  | erased => exact cert1Sound_of_check .erased hints mcfg fn hAcyc hErased hCc hEntry
  | traced => exact cert1Sound_of_check .traced hints mcfg fn hAcyc hTraced hCc hEntry

/-! ## 1. Core Pure `UMULH` & `SMULH` (0 Islands) + Legacy Island Path -/

@[expose] public def expectedUmulhInsn : Instr := .dataProc3 .W64 .UMULH x0r x0r x1r .xzr
@[expose] public def expectedSmulhInsn : Instr := .dataProc3 .W64 .SMULH x2r x0r x1r .xzr

public theorem test_mulh_machine_word_decode :
    Arm64.decode 0x9bc17c00#32 = some expectedUmulhInsn ∧
    Arm64.decode 0x9b417c02#32 = some expectedSmulhInsn := by
  decide +kernel

public def mulhCoreMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x1000#64
          [ .dataProc3 .W64 .UMULH x0r x0r x1r .xzr,
            .dataProc3 .W64 .SMULH x2r x0r x1r .xzr,
            .addSubShift .W64 .ADD x0r x0r x2r .LSL 0, .ret x30r ] ] }

-- Entry [x0, x1] => x1=0, x0=1; UMULH x0, x0, x1; SMULH x2, x0, x1; ADD x0, x0, x2
public def mulhCoreFn : V4Fn :=
  { cc := 0, entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [.pure (.bin .mulhU .w64) [1, 0], .pure (.bin .mulhS .w64) [0, 1],
                  .pure (.bin .add .w64) [1, 0]]
          term := .ret [0] } ] }

public theorem test_mulh_core_no_islands :
    (mulhCoreFn.blocks.all fun b =>
      b.ops.all fun o => match o with | .isaRaw _ _ => false | _ => true) = true := by
  rfl

public theorem test_mulh_core_wf_and_sound :
    mulhCoreFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm aapcs64Default 0x1000#64 mulhCoreMcfg mulhCoreFn :=
  ⟨by decide,
   cert1Sound_both hints0 mulhCoreMcfg mulhCoreFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_mulh_core_l2_raise_refines (lm : LeakModel) (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch lm ctx hPers
      (raiseFn lm mulhCoreFn (L2Hints.canonical lm [] [])) mulhCoreFn :=
  raiseFn_refines arm64V4Arch lm ctx hPers mulhCoreFn (L2Hints.canonical lm [] [])
    (rodataCtxOk_nil arm64V4Arch ctx) (fun _ _ h => nomatch h)

public theorem test_mulh_core_l2_wf :
    (raiseFn .traced mulhCoreFn (L2Hints.canonical .traced [] [])).wf
      arm64RawTable testCcTable.sigOf = true := by
  decide

public def umulhLegacyMcfg : MachCFG Instr :=
  { entry := 0
    blocks := [ mkTestBlock 0x1100#64 [ .dataProc3 .W64 .UMULH x0r x0r x1r .xzr, .ret x30r ] ] }

public def umulhLegacyFn : V4Fn :=
  { cc := 0, entry := 0
    blocks := [ { params := [.int .w64, .int .w64],
                  ops := [.isaRaw Arm64RawId.umulh.toRawId [1, 0]], term := .ret [0] } ] }

public theorem test_umulh_legacy_island_compat :
    umulhLegacyFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm aapcs64Default 0x1100#64 umulhLegacyMcfg umulhLegacyFn :=
  ⟨by decide,
   cert1Sound_both hints0 umulhLegacyMcfg umulhLegacyFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

/-! ## 2. Scalar + `Q128` `LdrSimd` & `StrSimd` (`B8`/`H16`/`S32`/`D64`/`Q128`) -/

public theorem test_bitcast_rawTable_0x100_0x107 :
    arm64RawTable 0x100 = some (.pureDet, .ditSafe, [.v128]) ∧
    arm64RawTable 0x101 = some (.pureDet, .ditSafe, [.v128]) ∧
    arm64RawTable 0x102 = some (.pureDet, .ditSafe, [.v128]) ∧
    arm64RawTable 0x103 = some (.pureDet, .ditSafe, [.v128]) ∧
    arm64RawTable 0x104 = some (.pureDet, .ditSafe, [.int .w8]) ∧
    arm64RawTable 0x105 = some (.pureDet, .ditSafe, [.int .w16]) ∧
    arm64RawTable 0x106 = some (.pureDet, .ditSafe, [.int .w32]) ∧
    arm64RawTable 0x107 = some (.pureDet, .ditSafe, [.int .w64]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public def simdMemMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x2000#64
          [ .ldrSimd .B8   v0r (.Offset x0r 0#64), .ldrSimd .H16  v1r (.Offset x0r 0#64),
            .ldrSimd .S32  v2r (.Offset x0r 0#64), .ldrSimd .D64  v3r (.Offset x0r 0#64),
            .ldrSimd .Q128 v4r (.Offset x0r 0#64), .strSimd .B8   v0r (.Offset x1r 0#64),
            .strSimd .H16  v1r (.Offset x1r 0#64), .strSimd .S32  v2r (.Offset x1r 0#64),
            .strSimd .D64  v3r (.Offset x1r 0#64), .strSimd .Q128 v4r (.Offset x1r 0#64),
            .ret x30r ] ] }

-- Entry [x0, x1] => x1=0, x0=1
public def simdMemFn : V4Fn :=
  { cc := 1, entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .load .w8 1,   .isaRaw 0x100 [0], .load .w16 3,  .isaRaw 0x101 [0],
              .load .w32 5,  .isaRaw 0x102 [0], .load .w64 7,  .isaRaw 0x103 [0],
              .load .w128 9,
              .isaRaw 0x104 [7], .store .w8  10 0, .isaRaw 0x105 [6], .store .w16 11 0,
              .isaRaw 0x106 [5], .store .w32 12 0, .isaRaw 0x107 [4], .store .w64 13 0,
              .store .w128 13 4 ]
          term := .ret [11] } ] }

public theorem test_simd_mem_all_widths_wf_and_sound :
    simdMemFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc2Gpr1Vec 0x2000#64 simdMemMcfg simdMemFn :=
  ⟨by decide,
   cert1Sound_both hints1 simdMemMcfg simdMemFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_simd_mem_checkArm64Insn_q128_and_d64 :
    (checkArm64Insn .traced cc2Gpr1Vec 0x2010#64 (.ldrSimd .Q128 v0r (.Offset x0r 0#64))
      (mkStepState cc2Gpr1Vec [(Arm64Loc.x1, 0), (Arm64Loc.x0, 1)]) [.load .w128 1]).isSome = true ∧
    (checkArm64Insn .traced cc2Gpr1Vec 0x2014#64 (.strSimd .D64 v0r (.Offset x1r 0#64))
      (mkStepState cc2Gpr1Vec [(Arm64Loc.v0, 0), (Arm64Loc.x1, 1)])
      [.isaRaw 0x107 [0], .store .w64 2 0]).isSome = true := by
  decide +kernel

/-! ## 3. `FmovGprVec` Bitwise GPR ↔ Vector Transfers (`0x110..0x115`, `.varTime`) -/

public def insnFmovWS  : Instr := .fmovGprVec false 0b00#2 0b00#2 0b110#3 v0r v0r
public def insnFmovXD  : Instr := .fmovGprVec true  0b01#2 0b00#2 0b110#3 v0r v0r
public def insnFmovXD1 : Instr := .fmovGprVec true  0b10#2 0b01#2 0b110#3 v0r v0r
public def insnFmovSW  : Instr := .fmovGprVec false 0b00#2 0b00#2 0b111#3 v0r v0r
public def insnFmovDX  : Instr := .fmovGprVec true  0b01#2 0b00#2 0b111#3 v0r v0r
public def insnFmovD1X : Instr := .fmovGprVec true  0b10#2 0b01#2 0b111#3 v0r v0r

public theorem test_fmov_classify_and_varTime_table :
    arm64RawClassify insnFmovWS  = some (0x110, [Arm64Loc.v0], [Arm64Loc.x0]) ∧
    arm64RawClassify insnFmovXD  = some (0x111, [Arm64Loc.v0], [Arm64Loc.x0]) ∧
    arm64RawClassify insnFmovXD1 = some (0x112, [Arm64Loc.v0], [Arm64Loc.x0]) ∧
    arm64RawClassify insnFmovSW  = some (0x113, [Arm64Loc.x0], [Arm64Loc.v0]) ∧
    arm64RawClassify insnFmovDX  = some (0x114, [Arm64Loc.x0], [Arm64Loc.v0]) ∧
    arm64RawClassify insnFmovD1X = some (0x115, [Arm64Loc.v0, Arm64Loc.x0], [Arm64Loc.v0]) ∧
    arm64RawTable 0x110 = some (.pureDet, .varTime, [.int .w64]) ∧
    arm64RawTable 0x111 = some (.pureDet, .varTime, [.int .w64]) ∧
    arm64RawTable 0x112 = some (.pureDet, .varTime, [.int .w64]) ∧
    arm64RawTable 0x113 = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable 0x114 = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable 0x115 = some (.pureDet, .varTime, [.v128]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public def fmovXDMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x3000#64 [ insnFmovXD, .ret x30r ] ] }

public def fmovXDFn : V4Fn :=
  { cc := 2, entry := 0
    blocks := [ { params := [.v128], ops := [.isaRaw 0x111 [0]], term := .ret [0] } ] }

public def fmovRtMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x3100#64 [ insnFmovDX, insnFmovXD, .ret x30r ] ] }

public def fmovRtFn : V4Fn :=
  { cc := 3, entry := 0
    blocks := [ { params := [.int .w64],
                  ops := [.isaRaw 0x114 [0], .isaRaw 0x111 [0]], term := .ret [0] } ] }

public theorem test_fmov_erased_wf_and_sound :
    fmovXDFn.wf arm64RawTable testCcTable.sigOf = true ∧
    fmovRtFn.wf arm64RawTable testCcTable.sigOf = true ∧
    Cert1Sound .erased cc1Vec1Gpr 0x3000#64 fmovXDMcfg fmovXDFn ∧
    Cert1Sound .erased cc1Gpr1Gpr 0x3100#64 fmovRtMcfg fmovRtFn :=
  ⟨by decide, by decide,
   cert1Sound_of_check .erased hints2 fmovXDMcfg fmovXDFn (by decide +kernel) (by decide +kernel) rfl rfl,
   cert1Sound_of_check .erased hints3 fmovRtMcfg fmovRtFn (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_fmov_traced_fail_closed :
    arm64V4Arch.emitLeak .traced (.rawVarTime 0x111) = AtomSep.pure False ∧
    (checkArm64Insn .traced cc1Vec1Gpr 0x3000#64 insnFmovXD
      (mkStepState cc1Vec1Gpr [(Arm64Loc.v0, 0)]) [.isaRaw 0x111 [0]]).isNone = true ∧
    checkL0L1 (arm64CheckData .traced testCcTable hints2 fmovXDMcfg) fmovXDMcfg fmovXDFn = false ∧
    checkL0L1 (arm64CheckData .traced testCcTable hints3 fmovRtMcfg) fmovRtMcfg fmovRtFn = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 4. Parameterized `Arm64RawSimd` Families (`0x200..0x7fff`) -/

/-! ### 4a. `SimdThreeSame` (`0x200..0x3ff`): `.ditSafe` (2-arg & 3-arg `BSL`) & `.leakInputs` (`UQSUB`) -/

private def insnOrr8B   : Instr := .simdThreeSame false false 0b10#2 v1r 0b00011#5 v0r v1r
private def insnCmeq8B  : Instr := .simdThreeSame false true  0b00#2 v1r 0b10001#5 v0r v3r
private def insnAdd2D   : Instr := .simdThreeSame true  false 0b11#2 v3r 0b10000#5 v0r v3r
private def insnSub2D   : Instr := .simdThreeSame true  true  0b11#2 v1r 0b10000#5 v3r v3r
private def insnUshl2D  : Instr := .simdThreeSame true  true  0b11#2 v2r 0b01000#5 v3r v3r
private def insnCmgt16B : Instr := .simdThreeSame true  false 0b00#2 v1r 0b00110#5 v3r v3r
public def insnBsl16B   : Instr := .simdThreeSame true  true  0b01#2 v2r 0b00011#5 v3r v0r
public def insnUqsub16B : Instr := .simdThreeSame true  true  0b00#2 v2r 0b00101#5 v1r v0r

public def simd3sDitMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4000#64
          [ insnOrr8B, insnCmeq8B, insnAdd2D, insnSub2D, insnUshl2D, insnCmgt16B, insnBsl16B,
            .ret x30r ] ] }

-- Entry [v0, v1, v2] => v2=0, v1=1, v0=2
public def simd3sDitFn : V4Fn :=
  { cc := 4, entry := 0
    blocks :=
      [ { params := [.v128, .v128, .v128]
          ops := [.isaRaw 0x243 [2, 1], .isaRaw 0x291 [3, 0], .isaRaw 0x370 [4, 0],
                  .isaRaw 0x3f0 [0, 2], .isaRaw 0x3e8 [0, 4], .isaRaw 0x306 [0, 4],
                  .isaRaw 0x3a3 [8, 0, 6]]
          term := .ret [0] } ] }

public theorem test_simd3s_ditSafe_wf_and_sound :
    simd3sDitFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc3Vec1Vec 0x4000#64 simd3sDitMcfg simd3sDitFn :=
  ⟨by decide,
   cert1Sound_both hints4 simd3sDitMcfg simd3sDitFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_simd3s_bsl_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg insnBsl16B s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x3a3)
    (inLocs := [Arm64Loc.v0, Arm64Loc.v3, Arm64Loc.v2]) (outLocs := [Arm64Loc.v0]) rfl hStep rfl

public def simd3sUqsubMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x4100#64 [ insnUqsub16B, .ret x30r ] ] }

public def simd3sUqsubFn : V4Fn :=
  { cc := 4, entry := 0
    blocks := [ { params := [.v128, .v128, .v128], ops := [.isaRaw 0x385 [1, 0, 2]], term := .ret [0] } ] }

public theorem test_simd3s_uqsub_leakInputs_and_sound :
    rawTiming? arm64RawTable 0x385 = some .leakInputs ∧
    simd3sUqsubFn.wf arm64RawTable testCcTable.sigOf = true ∧
    (checkArm64Insn .traced cc3Vec1Vec 0x4100#64 insnUqsub16B
      (mkStepState cc3Vec1Vec [(Arm64Loc.v2, 0), (Arm64Loc.v1, 1), (Arm64Loc.v0, 2)])
      [.isaRaw 0x385 [1, 0, 2]]).isSome = true ∧
    ∀ lm, Cert1Sound lm cc3Vec1Vec 0x4100#64 simd3sUqsubMcfg simd3sUqsubFn :=
  ⟨rfl, by decide, by decide +kernel,
   cert1Sound_both hints4 simd3sUqsubMcfg simd3sUqsubFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

/-! ### 4b. `SimdTwoRegMisc` (`0x400..0x5ff`) -/

public def insnRev64   : Instr := .simdTwoRegMisc true  false 0b00#2 0b00000#5 v0r v0r
private def insnCnt8B  : Instr := .simdTwoRegMisc false false 0b00#2 0b00101#5 v0r v0r
private def insnNot16B : Instr := .simdTwoRegMisc true  true  0b00#2 0b00101#5 v0r v2r
private def insnCmlt8B : Instr := .simdTwoRegMisc false false 0b00#2 0b01010#5 v2r v3r
private def insnCmge8B : Instr := .simdTwoRegMisc false true  0b00#2 0b01000#5 v0r v0r

public def simd2mMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4200#64
          [ insnRev64, insnCnt8B, insnNot16B, insnCmlt8B, insnCmge8B, .ret x30r ] ] }

-- Entry [v0, v1] => v1=0, v0=1
public def simd2mFn : V4Fn :=
  { cc := 5, entry := 0
    blocks :=
      [ { params := [.v128, .v128]
          ops := [.isaRaw 0x500 [1], .isaRaw 0x405 [0], .isaRaw 0x585 [0],
                  .isaRaw 0x40a [0], .isaRaw 0x488 [2]]
          term := .ret [0] } ] }

public theorem test_simd2m_wf_and_sound :
    simd2mFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc2Vec1Vec 0x4200#64 simd2mMcfg simd2mFn :=
  ⟨by decide,
   cert1Sound_both hints5 simd2mMcfg simd2mFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_simd2m_rev64_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg insnRev64 s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x500)
    (inLocs := [Arm64Loc.v0]) (outLocs := [Arm64Loc.v0]) rfl hStep rfl

/-! ### 4c. `SimdAcrossLanes` (`0x600..0x7ff`) -/

private def insnAddv8B : Instr := .simdAcrossLanes false false 0b00#2 0b11011#5 v0r v0r
public def insnUmaxv8B : Instr := .simdAcrossLanes false true  0b00#2 0b01010#5 v2r v2r

public def simdAcrossMcfg : MachCFG Instr :=
  { entry := 0, blocks := [ mkTestBlock 0x4300#64 [ insnAddv8B, insnUmaxv8B, .ret x30r ] ] }

-- Entry [v0, v1, v2] => v2=0, v1=1, v0=2
public def simdAcrossFn : V4Fn :=
  { cc := 4, entry := 0
    blocks := [ { params := [.v128, .v128, .v128],
                  ops := [.isaRaw 0x61b [2], .isaRaw 0x68a [1]], term := .ret [1] } ] }

public theorem test_simdAcross_wf_and_sound :
    simdAcrossFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc3Vec1Vec 0x4300#64 simdAcrossMcfg simdAcrossFn :=
  ⟨by decide,
   cert1Sound_both hints4 simdAcrossMcfg simdAcrossFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_simdAcross_umaxv_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg insnUmaxv8B s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x68a)
    (inLocs := [Arm64Loc.v2]) (outLocs := [Arm64Loc.v2]) rfl hStep rfl

/-! ### 4d. `SimdPermute`, `SimdExt`, `SimdAddpScalar`, & `SimdTbl` (`0x800..0x88f`) -/

private def insnUzp14S : Instr := .simdPermute true 0b10#2 v1r 0b001#3 v0r v3r
private def insnExt8   : Instr := .simdExt true v1r 8#4 v3r v1r
public def insnTbl1    : Instr := .simdTbl true v2r 0#2 false v1r v0r
private def insnAddpD  : Instr := .simdAddpScalar v0r v0r

public def simdShuffleMcfg : MachCFG Instr :=
  { entry := 0
    blocks := [ mkTestBlock 0x4400#64 [ insnUzp14S, insnExt8, insnTbl1, insnAddpD, .ret x30r ] ] }

-- Entry [v0, v1, v2] => v2=0, v1=1, v0=2
public def simdShuffleFn : V4Fn :=
  { cc := 4, entry := 0
    blocks :=
      [ { params := [.v128, .v128, .v128]
          ops := [.isaRaw 0x831 [2, 1], .isaRaw 0x858 [0, 2],
                  .isaRaw 0x888 [0, 2], .isaRaw 0x860 [0]]
          term := .ret [0] } ] }

public theorem test_simdShuffle_wf_and_sound :
    simdShuffleFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc3Vec1Vec 0x4400#64 simdShuffleMcfg simdShuffleFn :=
  ⟨by decide,
   cert1Sound_both hints4 simdShuffleMcfg simdShuffleFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_simdShuffle_tbl_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg insnTbl1 s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x888)
    (inLocs := [Arm64Loc.v1, Arm64Loc.v2]) (outLocs := [Arm64Loc.v0]) rfl hStep rfl

/-! ### 4e. `SimdInsDup` (`0x1000..0x17ff`) -/

private def insnDupGpr8B   : Instr := .simdInsDup false false 0b00001#5 0b0001#4 1#5 0#5
private def insnDupElem16B : Instr := .simdInsDup true  false 0b00001#5 0b0000#4 1#5 0#5
public def insnInsD1X1     : Instr := .simdInsDup true  false 0b11000#5 0b0011#4 1#5 0#5
private def insnUmovX0D1   : Instr := .simdInsDup true  false 0b11000#5 0b0111#4 0#5 0#5

public def simdInsDupMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4500#64
          [ insnDupGpr8B, insnDupElem16B, insnInsD1X1, insnUmovX0D1, .ret x30r ] ] }

-- Entry [x0, x1, v0, v1] => v1=0, v0=1, x1=2, x0=3
public def simdInsDupFn : V4Fn :=
  { cc := 6, entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64, .v128, .v128]
          ops := [.isaRaw 0x1011 [2], .isaRaw 0x1410 [1],
                  .isaRaw 0x1583 [0, 4], .isaRaw 0x1587 [0]]
          term := .ret [0] } ] }

public theorem test_simdInsDup_wf_and_sound :
    simdInsDupFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc2Gpr2Vec1Gpr 0x4500#64 simdInsDupMcfg simdInsDupFn :=
  ⟨by decide,
   cert1Sound_both hints6 simdInsDupMcfg simdInsDupFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_simdInsDup_ins_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg insnInsD1X1 s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x1583)
    (inLocs := [Arm64Loc.v0, Arm64Loc.x1]) (outLocs := [Arm64Loc.v0]) rfl hStep rfl

/-! ### 4f. `SimdImmShift` (`0x4000..0x7fff`): `SHL`, 2-arg `USRA`, `SHRN` vs `SHRN2` -/

private def insnShl2D3   : Instr := .simdImmShift true  false 0b1000#4 0b011#3 0b01010#5 v1r v0r
public def insnShrn8B4   : Instr := .simdImmShift false false 0b0001#4 0b100#3 0b10000#5 v0r v3r
public def insnUsra2D51  : Instr := .simdImmShift true  true  0b1001#4 0b101#3 0b00010#5 v1r v3r
public def insnShrn216B  : Instr := .simdImmShift true  false 0b0001#4 0b100#3 0b10000#5 v1r v3r
private def insnShl2DOut : Instr := .simdImmShift true  false 0b1000#4 0b011#3 0b01010#5 v3r v0r

public def simdShiftMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4600#64
          [ insnShl2D3, insnShrn8B4, insnUsra2D51, insnShrn216B, insnShl2DOut, .ret x30r ] ] }

-- Entry [v0, v1] => v1=0, v0=1
public def simdShiftFn : V4Fn :=
  { cc := 5, entry := 0
    blocks :=
      [ { params := [.v128, .v128]
          ops := [.isaRaw 0x686a [0], .isaRaw 0x4190 [0], .isaRaw 0x79a2 [0, 2],
                  .isaRaw 0x6190 [0, 3], .isaRaw 0x686a [0]]
          term := .ret [0] } ] }

public theorem test_shrn_vs_shrn2_distinct_rawId :
    arm64RawClassify insnShrn8B4  = some (0x4190, [Arm64Loc.v0], [Arm64Loc.v3]) ∧
    arm64RawClassify insnShrn216B = some (0x6190, [Arm64Loc.v3, Arm64Loc.v1], [Arm64Loc.v3]) ∧
    (0x4190 : RawId) ≠ 0x6190 ∧
    0x4000 ≤ (0x4190 : RawId) ∧
    0x4000 ≤ (0x6190 : RawId) :=
  ⟨rfl, rfl, by decide, by decide, by decide⟩

public theorem test_simdShift_wf_and_sound :
    simdShiftFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc2Vec1Vec 0x4600#64 simdShiftMcfg simdShiftFn :=
  ⟨by decide,
   cert1Sound_both hints5 simdShiftMcfg simdShiftFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_simdShift_usra_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg insnUsra2D51 s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x79a2)
    (inLocs := [Arm64Loc.v3, Arm64Loc.v1]) (outLocs := [Arm64Loc.v3]) rfl hStep rfl

/-! ### 4g. Extended NEON & ARMv8.2 SHA-2/SHA-512 Pure Islands + Vector `FNEG` Fail-Closed CT -/

private def insnOrrImm4S    : Instr := .simdImmShift true false 0#4 0#3 0b00010#5 1#5 v0r
private def insnXtn28H      : Instr := .simdTwoRegMisc true false 0b01#2 0b10010#5 v1r v0r
private def insnMla4S       : Instr := .simdThreeSame true false 0b10#2 v2r 0b10010#5 v1r v0r
private def insnUmaxp4S     : Instr := .simdThreeSame true true  0b10#2 v2r 0b10100#5 v1r v0r
private def insnSqdmulh8H   : Instr := .simdThreeSame true false 0b01#2 v2r 0b10110#5 v1r v0r
private def insnDupScalarD1 : Instr := .simdDupScalar 0b11000#5 v1r v0r
public def insnSmlal4S      : Instr := .simdThreeDiff false false 0b01#2 v2r 0b1000#4 v1r v0r
private def insnSha256su0   : Instr := .cryptoSha2Reg 0b00010#5 v1r v0r
private def insnSha256h2    : Instr := .cryptoSha3Reg 0b101#3 v2r v1r v0r
private def insnSha512su0   : Instr := .cryptoSha512Reg2 v1r v0r
public def insnSha512h      : Instr := .cryptoSha512Reg3 0b00#2 v2r v1r v0r

public def neonSha2DitMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4700#64
          [ insnOrrImm4S, insnXtn28H, insnMla4S, insnUmaxp4S, insnSqdmulh8H,
            insnDupScalarD1, insnSmlal4S, insnSha256su0, insnSha256h2,
            insnSha512su0, insnSha512h, .ret x30r ] ] }

-- Entry [v0, v1, v2] => v2=0, v1=1, v0=2
public def neonSha2DitFn : V4Fn :=
  { cc := 4, entry := 0
    blocks :=
      [ { params := [.v128, .v128, .v128]
          ops :=
            [ .isaRaw 0xa101 [2]
            , .isaRaw 0x532 [0, 2]
            , .isaRaw 0x352 [0, 3, 2]
            , .isaRaw 0x3d4 [4, 3]
            , .isaRaw 0x336 [5, 4]
            , .isaRaw 0x8b8 [6]
            , .isaRaw 0x918 [0, 7, 6]
            , .isaRaw 0x8c2 [0, 8]
            , .isaRaw 0x8e5 [0, 9, 8]
            , .isaRaw 0x8e8 [0, 10]
            , .isaRaw 0x8ec [0, 11, 10] ]
          term := .ret [0] } ] }

public theorem test_neonSha2Dit_wf_and_sound :
    neonSha2DitFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc3Vec1Vec 0x4700#64 neonSha2DitMcfg neonSha2DitFn :=
  ⟨by decide,
   cert1Sound_both hints4 neonSha2DitMcfg neonSha2DitFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

public theorem test_neonSha2_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hSha : arm64RawStep cfg insnSha512h s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x8ec)
    (inLocs := [Arm64Loc.v0, Arm64Loc.v1, Arm64Loc.v2]) (outLocs := [Arm64Loc.v0]) rfl hSha rfl

public theorem test_smlal_ditSafe_ctTrace? {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hSmlal : arm64RawStep cfg insnSmlal4S s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? (r := 0x918)
    (inLocs := [Arm64Loc.v0, Arm64Loc.v1, Arm64Loc.v2]) (outLocs := [Arm64Loc.v0]) rfl hSmlal rfl

-- Vector FP `FNEG v0.2D, v1.2D` (`SimdTwoRegMisc` opcode `0b01111`, `.varTime`):
-- lifts cleanly in `.erased` and fails closed in `.traced`.
public def insnVecFneg2D : Instr := .simdTwoRegMisc true true 0b11#2 0b01111#5 v1r v0r

public def neonVecFnegMcfg : MachCFG Instr :=
  { entry := 0
    blocks := [ mkTestBlock 0x4800#64 [ insnVecFneg2D, .ret x30r ] ] }

public def neonVecFnegFn : V4Fn :=
  { cc := 5, entry := 0
    blocks := [ { params := [.v128, .v128], ops := [.isaRaw 0x5ef [0]], term := .ret [0] } ] }

public theorem test_vecFneg_erased_sound_and_traced_fail_closed :
    neonVecFnegFn.wf arm64RawTable testCcTable.sigOf = true ∧
    arm64RawTable 0x5ef = some (.pureDet, .varTime, [.v128]) ∧
    Cert1Sound .erased cc2Vec1Vec 0x4800#64 neonVecFnegMcfg neonVecFnegFn ∧
    (checkArm64Insn .traced cc2Vec1Vec 0x4800#64 insnVecFneg2D
      (mkStepState cc2Vec1Vec [(Arm64Loc.v1, 0), (Arm64Loc.v0, 1)]) [.isaRaw 0x5ef [0]]).isNone = true ∧
    checkL0L1 (arm64CheckData .traced testCcTable hints5 neonVecFnegMcfg) neonVecFnegMcfg neonVecFnegFn = false :=
  ⟨by decide, rfl,
   cert1Sound_of_check .erased hints5 neonVecFnegMcfg neonVecFnegFn
     (by decide +kernel) (by decide +kernel) rfl rfl,
   by decide +kernel, by decide +kernel⟩

/-! ### 4h. AdvSIMD Structure Memory Ops (`LD1R`, `LD1`/`ST1` Single & Multi, `LD2`/`ST2`) -/

private def insnLd1r4SPost    : Instr := .simdLd1r true 0b10#2 x0r true 31#5 v0r
private def insnLd1SingleS2   : Instr := .simdLdSt1Single true true false 31#5 0b100#3 false 0b00#2 x0r v0r
private def insnSt1SingleS2   : Instr := .simdLdSt1Single false true false 31#5 0b100#3 false 0b00#2 x0r v0r
private def insnSt1SingleH3P  : Instr := .st1SinglePost false 31#5 0b010#3 true 0b10#2 x0r v0r

public def simdStructSingleMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4900#64
          [ insnLd1r4SPost, insnLd1SingleS2, insnSt1SingleS2, insnSt1SingleH3P, .ret x30r ] ] }

-- Entry [x0, v0, v1] => v1=0, v0=1, x0=2
public def simdStructSingleFn : V4Fn :=
  { cc := 7, entry := 0
    blocks :=
      [ { params := [.int .w64, .v128, .v128]
          ops :=
            [ -- LD1R {v0.4S}, [x0], #4
              .load .w32 2, .isaRaw 0x136 [0],
              .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [5, 0],
              -- LD1 {v0.S}[2], [x0]
              .load .w32 0, .isaRaw 0xa22 [3, 0],
              -- ST1 {v0.S}[2], [x0]
              .isaRaw 0xa62 [0], .store .w32 3 0,
              -- ST1 {v0.H}[3], [x0], #2
              .isaRaw 0xa53 [1], .store .w16 4 0,
              .pure (.const .w64 2#64) [], .pure (.bin .add .w64) [5, 0] ]
          term := .ret [0] } ] }

public theorem test_simdStructSingle_wf_and_sound :
    simdStructSingleFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc1Gpr2Vec1Gpr 0x4900#64 simdStructSingleMcfg simdStructSingleFn :=
  ⟨by decide,
   cert1Sound_both hints7 simdStructSingleMcfg simdStructSingleFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

private def insnLd1Multi2QPost : Instr := .simdLdSt1Multi true  true  0b00#2 2 x0r true  31#5 v0r
private def insnSt1Multi2D     : Instr := .simdLdSt1Multi false false 0b00#2 2 x0r false 31#5 v0r
private def insnLd2Multi8H     : Instr := .simdLdStMulti  true  true  0b01#2 2 x0r false 31#5 v0r
private def insnSt2Multi8HPost : Instr := .simdLdStMulti  false true  0b01#2 2 x0r true  31#5 v0r

public def simdStructMultiMcfg : MachCFG Instr :=
  { entry := 0
    blocks :=
      [ mkTestBlock 0x4a00#64
          [ insnLd1Multi2QPost, insnSt1Multi2D, insnLd2Multi8H, insnSt2Multi8HPost, .ret x30r ] ] }

-- Entry [x0, v0, v1] => v1=0, v0=1, x0=2
public def simdStructMultiFn : V4Fn :=
  { cc := 7, entry := 0
    blocks :=
      [ { params := [.int .w64, .v128, .v128]
          ops :=
            [ -- LD1 {v0.16B, v1.16B}, [x0], #32
              .load .w128 2,
              .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [4, 0], .load .w128 0,
              .pure (.const .w64 32#64) [], .pure (.bin .add .w64) [7, 0],
              -- ST1 {v0.8B, v1.8B}, [x0]
              .isaRaw 0x107 [5], .store .w64 1 0,
              .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0],
              .isaRaw 0x107 [5], .store .w64 1 0,
              -- LD2 {v0.8H, v1.8H}, [x0]
              .load .w128 4,
              .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [6, 0], .load .w128 0,
              .isaRaw 0xb50 [3, 0], .isaRaw 0xb51 [4, 1],
              -- ST2 {v0.8H, v1.8H}, [x0], #32
              .isaRaw 0xbd0 [1, 0], .isaRaw 0xbd1 [2, 1],
              .store .w128 12 1,
              .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [13, 0], .store .w128 0 2,
              .pure (.const .w64 32#64) [], .pure (.bin .add .w64) [15, 0] ]
          term := .ret [0] } ] }

public theorem test_simdStructMulti_wf_and_sound :
    simdStructMultiFn.wf arm64RawTable testCcTable.sigOf = true ∧
    ∀ lm, Cert1Sound lm cc1Gpr2Vec1Gpr 0x4a00#64 simdStructMultiMcfg simdStructMultiFn :=
  ⟨by decide,
   cert1Sound_both hints7 simdStructMultiMcfg simdStructMultiFn
     (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩

/-! ## 5. Frozen `vdec-arm64` `RawId` Parity Verification -/

public theorem test_vdec_arm64_rawId_parity :
    (SimdRawKey.scalarToV128 .w64).toRawId = 0x103 ∧
    (SimdRawKey.v128ToScalar .w64).toRawId = 0x107 ∧
    (SimdRawKey.simdReplicate true 0b10#2).toRawId = 0x136 ∧
    SimdRawKey.fmovXFromD.toRawId = 0x111 ∧
    SimdRawKey.fmovDFromX.toRawId = 0x114 ∧
    (SimdRawKey.threeSame true true 0b01#2 0b00011#5).toRawId = 0x3a3 ∧
    (SimdRawKey.threeSame true true 0b00#2 0b00101#5).toRawId = 0x385 ∧
    (SimdRawKey.twoRegMisc true false 0b00#2 0b00000#5).toRawId = 0x500 ∧
    (SimdRawKey.acrossLanes false false 0b00#2 0b11011#5).toRawId = 0x61b ∧
    (SimdRawKey.permute true 0b10#2 0b001#3).toRawId = 0x831 ∧
    (SimdRawKey.ext true 8#4).toRawId = 0x858 ∧
    SimdRawKey.addpScalar.toRawId = 0x860 ∧
    (SimdRawKey.tbl true 0#2 false).toRawId = 0x888 ∧
    (SimdRawKey.dupScalar 0b11000#5).toRawId = 0x8b8 ∧
    (SimdRawKey.cryptoSha2Reg 0b00010#5).toRawId = 0x8c2 ∧
    (SimdRawKey.cryptoSha3Reg 0b101#3).toRawId = 0x8e5 ∧
    SimdRawKey.cryptoSha512Reg2.toRawId = 0x8e8 ∧
    (SimdRawKey.cryptoSha512Reg3 0b00#2).toRawId = 0x8ec ∧
    (SimdRawKey.threeDiff false false 0b01#2 0b1000#4).toRawId = 0x918 ∧
    (SimdRawKey.simdLaneInsert .w32 2#4).toRawId = 0xa22 ∧
    (SimdRawKey.simdLaneExtract .w16 3#4).toRawId = 0xa53 ∧
    (SimdRawKey.simdDeinterleave true 0b01#2 0#2 0#2).toRawId = 0xb50 ∧
    (SimdRawKey.simdInterleave true 0b01#2 0#2 0#2).toRawId = 0xbd0 ∧
    (SimdRawKey.insDup true false 0b11000#5 0b0111#4).toRawId = 0x1587 ∧
    (SimdRawKey.immShift false false 0b0001#4 0b100#3 0b10000#5).toRawId = 0x4190 ∧
    (SimdRawKey.immShift true false 0b0001#4 0b100#3 0b10000#5).toRawId = 0x6190 ∧
    (SimdRawKey.immShift true true 0b1001#4 0b101#3 0b00010#5).toRawId = 0x79a2 ∧
    (SimdRawKey.modImmRmw true false 0b0001#4 0x01#8).toRawId = 0xa101 := by
  decide

end ProofLib.Arm64.Testing.V4.LiftabilityTests
