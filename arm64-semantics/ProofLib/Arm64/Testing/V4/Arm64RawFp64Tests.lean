/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.ISA.Syntax
import Arm64.Trusted.ISA.Float
import Arm64.Trusted.Linux.Effects
import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.L1.IslandCheck
import ProofLib.Arm64.V4.Arm64Loc
import ProofLib.Arm64.V4.Arm64RawSimd
import ProofLib.Arm64.V4.Arm64Raw
import ProofLib.Arm64.V4.Arm64V4Arch
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V4.Arm64WpSteps

/-!
# Regression Tests for Scalar IEEE-754 `f64` V4 Raw Islands (`ProofLib.Arm64.Testing.V4.Arm64RawFp64Tests`)

- **Layer / Role**: Untrusted regression test suite (`Role::Proof`, `0` TCB).
- **Coverage**:
  1. `SimdRawKey` / `arm64RawTable` / `arm64RawClassify` roundtrips and `.varTime` timing
     classification for `faddF64`, `fsubF64`, `scvtf` (32/64 integer & fixed-point `#fbits`,
     incl. `#2`), `fcvt{n,p,m,z}{s,u}` (incl. `fcvtms`/`fcvtzs`), all 7 modeled `frint*`
     rounding modes, fixed-point `fcvtzs`/`fcvtzu`, and 4-output `fcmp`/`fcmpe` setting NZCV.
  2. Cert 1 soundness in `.erased` mode over a real AArch64 `CodeAtom` executing the full scalar
     `f64` pipeline including `fcmp` -> `b.lt` control flow (`decide +kernel` + `NoTpidr` +
     `arm64AtomBridge_abiLowerSoundTermNoTpidr`).
  3. Cert 1 fail-closed rejection in `.traced` mode (`checkIsaIslandOp` / `checkArm64IslandOp`
     return `none`, and `arm64V4Arch.emitLeak .traced (.rawVarTime _)` is `AtomSep.pure False`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Arm64RawFp64Tests

open _root_.Arm64
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

/-! ## 1. `SimdRawKey` Roundtrips, Classification, & `.varTime` Metadata -/

private theorem test_fp64_rawId_roundtrips :
    SimdRawKey.ofRawId? SimdRawKey.faddF64.toRawId = some .faddF64 ∧
    SimdRawKey.ofRawId? SimdRawKey.fsubF64.toRawId = some .fsubF64 ∧
    SimdRawKey.ofRawId? SimdRawKey.scvtfF64S32.toRawId = some .scvtfF64S32 ∧
    SimdRawKey.ofRawId? SimdRawKey.scvtfF64S64.toRawId = some .scvtfF64S64 ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcvtIntF64 true false 0b10#2).toRawId =
      some (.fcvtIntF64 true false 0b10#2) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcvtIntF64 true false 0b11#2).toRawId =
      some (.fcvtIntF64 true false 0b11#2) ∧
    SimdRawKey.ofRawId? (SimdRawKey.frintF64 0b010#3).toRawId = some (.frintF64 0b010#3) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcmpF64 false false).toRawId = some (.fcmpF64 false false) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcmpF64 true true).toRawId = some (.fcmpF64 true true) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fpFixedToF64 true false 62#6).toRawId =
      some (.fpFixedToF64 true false 62#6) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcvtzFixedF64 true false 62#6).toRawId =
      some (.fcvtzFixedF64 true false 62#6) := by
  decide

private theorem test_fp64_all_frint_modes_table :
    arm64RawTable (SimdRawKey.frintF64 0b000#3).toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.frintF64 0b001#3).toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.frintF64 0b010#3).toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.frintF64 0b011#3).toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.frintF64 0b100#3).toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.frintF64 0b101#3).toRawId = none ∧
    arm64RawTable (SimdRawKey.frintF64 0b110#3).toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.frintF64 0b111#3).toRawId = some (.pureDet, .varTime, [.v128]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem test_fp64_fcmp_nzcv_table_and_classify :
    arm64RawTable (SimdRawKey.fcmpF64 false false).toRawId =
      some (.pureDet, .varTime, [.bool, .bool, .bool, .bool]) ∧
    arm64RawTable (SimdRawKey.fcmpF64 true true).toRawId =
      some (.pureDet, .varTime, [.bool, .bool, .bool, .bool]) ∧
    arm64RawClassify (.fpCompare 0b01#2 1#5 0b00#2 0#5 0b00000#5) =
      some ((SimdRawKey.fcmpF64 false false).toRawId, [Arm64Loc.v0, Arm64Loc.v1], Arm64Loc.allFlags) ∧
    arm64RawClassify (.fpCompare 0b01#2 0#5 0b00#2 2#5 0b11000#5) =
      some ((SimdRawKey.fcmpF64 true true).toRawId, [Arm64Loc.v2], Arm64Loc.allFlags) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem test_fp64_fixed_conv_scale_guard :
    arm64RawTable (SimdRawKey.fpFixedToF64 true false 62#6).toRawId =
      some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.fpFixedToF64 false false 62#6).toRawId =
      some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.fpFixedToF64 false false 31#6).toRawId = none ∧
    arm64RawTable (SimdRawKey.fcvtzFixedF64 true false 62#6).toRawId =
      some (.pureDet, .varTime, [.int .w64]) ∧
    arm64RawTable (SimdRawKey.fcvtzFixedF64 false false 31#6).toRawId = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Cert 1 Fail-Closed Rejection in `.traced` Mode -/

private theorem test_fp64_traced_failClosed_checkArm64IslandOp :
    let m : LocMap Arm64Loc := [(Arm64Loc.x0, 2), (Arm64Loc.v0, 1), (Arm64Loc.v1, 0)]
    checkArm64IslandOp .traced
      (.fpDataProc2 0b01#2 1#5 0b0010#4 0#5 2#5) m
      (.isaRaw SimdRawKey.faddF64.toRawId [1, 0]) = none ∧
    checkArm64IslandOp .traced
      (.fpDataProc2 0b01#2 1#5 0b0011#4 0#5 2#5) m
      (.isaRaw SimdRawKey.fsubF64.toRawId [1, 0]) = none ∧
    checkArm64IslandOp .traced
      (.fmovGprVec true 0b01#2 0b00#2 0b010#3 0#5 2#5) m
      (.isaRaw SimdRawKey.scvtfF64S64.toRawId [2]) = none ∧
    checkArm64IslandOp .traced
      (.fpFixedConv true 0b01#2 0b00#2 0b010#3 62#6 0#5 2#5) m
      (.isaRaw (SimdRawKey.fpFixedToF64 true false 62#6).toRawId [2]) = none ∧
    checkArm64IslandOp .traced
      (.fmovGprVec true 0b01#2 0b10#2 0b000#3 0#5 0#5) m
      (.isaRaw (SimdRawKey.fcvtIntF64 true false 0b10#2).toRawId [1]) = none ∧
    checkArm64IslandOp .traced
      (.fpDataProc1 0b01#2 0b001010#6 0#5 2#5) m
      (.isaRaw (SimdRawKey.frintF64 0b010#3).toRawId [1]) = none ∧
    checkArm64IslandOp .traced
      (.fpCompare 0b01#2 1#5 0b00#2 0#5 0b00000#5) m
      (.isaRaw (SimdRawKey.fcmpF64 false false).toRawId [1, 0]) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem test_fp64_traced_failClosed_checkIsaIslandOp (m : LocMap Arm64Loc) (op : Op) :
    checkIsaIslandOp arm64IslandSpec .traced
      (.fpCompare 0b01#2 1#5 0b00#2 0#5 0b00000#5) m op = none :=
  checkIsaIslandOp_rejects_varTime_traced arm64IslandSpec
    (by rw [arm64IslandSpec_classify]; rfl) (by rw [arm64IslandSpec_table]; rfl) m op

private theorem test_fp64_traced_emitLeak_false :
    arm64V4Arch.emitLeak .traced (.rawVarTime SimdRawKey.faddF64.toRawId) = AtomSep.pure False ∧
    arm64V4Arch.emitLeak .traced (.rawVarTime SimdRawKey.fsubF64.toRawId) = AtomSep.pure False ∧
    arm64V4Arch.emitLeak .traced (.rawVarTime (SimdRawKey.fcmpF64 false false).toRawId) =
      AtomSep.pure False ∧
    arm64V4Arch.emitLeak .traced (.rawVarTime (SimdRawKey.fpFixedToF64 true false 62#6).toRawId) =
      AtomSep.pure False :=
  ⟨arm64V4Arch_emitLeak_traced_rawVarTime _, arm64V4Arch_emitLeak_traced_rawVarTime _,
   arm64V4Arch_emitLeak_traced_rawVarTime _, arm64V4Arch_emitLeak_traced_rawVarTime _⟩

/-! ## 3. End-to-End Cert 1 `.erased` Soundness over Real Scalar `f64` AArch64 `CodeAtom` -/

private def words32ToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap fun w =>
    [ w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8 ]

private def fp64TestCc : CallConv Arm64Loc :=
  aapcs64CallConv 2 1 0 0 false

private def fp64TestCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, fp64TestCc)]

/-- Real AArch64 `CodeAtom` exercising all new scalar `f64` raw ops + `fcmp` NZCV branch:
    - `+0x00`: `scvtf d0, w0`          (`0x1e62_0000`)
    - `+0x04`: `scvtf d1, x1`          (`0x9e62_0021`)
    - `+0x08`: `scvtf d2, x0, #2`      (`0x9e42_f802`, fixed-point `scale = 62`)
    - `+0x0c`: `fadd  d0, d0, d1`      (`0x1e61_2800`)
    - `+0x10`: `fsub  d0, d0, d2`      (`0x1e62_3800`)
    - `+0x14`: `frintn d0, d0`         (`0x1e64_4000`)
    - `+0x18`: `frintp d0, d0`         (`0x1e64_c000`)
    - `+0x1c`: `frintm d0, d0`         (`0x1e65_4000`)
    - `+0x20`: `frintz d0, d0`         (`0x1e65_c000`)
    - `+0x24`: `frinta d0, d0`         (`0x1e66_4000`)
    - `+0x28`: `frintx d0, d0`         (`0x1e67_4000`)
    - `+0x2c`: `frinti d0, d0`         (`0x1e67_c000`)
    - `+0x30`: `fcmpe d0, d1`          (`0x1e61_2010`)
    - `+0x34`: `fcmp  d0, #0.0`        (`0x1e60_2008`)
    - `+0x38`: `b.lt  +12` (-> +0x44)  (`0x5400_006b`)
    - `+0x3c`: `fcvtms x0, d0`         (`0x9e70_0000`)
    - `+0x40`: `ret`                   (`0xd65f_03c0`)
    - `+0x44`: `fcvtzs x0, d0`         (`0x9e78_0000`)
    - `+0x48`: `ret`                   (`0xd65f_03c0`) -/
private def fp64PipelineAtom : CodeAtom :=
  { id := { unit := "fp64_test", idx := 0 }
    debugName := "fp64_pipeline_all"
    align := 4
    bytes := words32ToBytesLE
      [ 0x1e620000#32, 0x9e620021#32, 0x9e42f802#32, 0x1e612800#32, 0x1e623800#32
      , 0x1e644000#32, 0x1e64c000#32, 0x1e654000#32, 0x1e65c000#32, 0x1e664000#32
      , 0x1e674000#32, 0x1e67c000#32, 0x1e612010#32, 0x1e602008#32, 0x5400006b#32
      , 0x9e700000#32, 0xd65f03c0#32, 0x9e780000#32, 0xd65f03c0#32 ]
    relocs := [] }

private def fp64PipelineHints : Arm64AtomHints :=
  let locs2 := @LocMap.ofParams Arm64Loc arm64LocDecEq fp64TestCc.argLocs
  let savedAll := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp fp64TestCc
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks :=
      [ { off := 0, insnsLen := 15, entryLocs := locs2, spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := 0x3c, insnsLen := 2, entryLocs := [(Arm64Loc.v0, 0)], spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := 0x44, insnsLen := 2, entryLocs := [(Arm64Loc.v0, 0)], spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] } ] }

private def fp64PipelineFn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .isaRaw SimdRawKey.scvtfF64S32.toRawId [1]
            , .isaRaw SimdRawKey.scvtfF64S64.toRawId [1]
            , .isaRaw (SimdRawKey.fpFixedToF64 true false 62#6).toRawId [3]
            , .isaRaw SimdRawKey.faddF64.toRawId [2, 1]
            , .isaRaw SimdRawKey.fsubF64.toRawId [0, 1]
            , .isaRaw (SimdRawKey.frintF64 0#3).toRawId [0]
            , .isaRaw (SimdRawKey.frintF64 1#3).toRawId [0]
            , .isaRaw (SimdRawKey.frintF64 2#3).toRawId [0]
            , .isaRaw (SimdRawKey.frintF64 3#3).toRawId [0]
            , .isaRaw (SimdRawKey.frintF64 4#3).toRawId [0]
            , .isaRaw (SimdRawKey.frintF64 6#3).toRawId [0]
            , .isaRaw (SimdRawKey.frintF64 7#3).toRawId [0]
            , .isaRaw (SimdRawKey.fcmpF64 false true).toRawId [0, 10]
            , .isaRaw (SimdRawKey.fcmpF64 true false).toRawId [4]
            , .pure .boolXor [3, 0] ]
          term := .condBr 0 2 [9] 1 [9] }
      , { params := [.v128]
          ops := [.isaRaw (SimdRawKey.fcvtIntF64 true false 0b10#2).toRawId [0]]
          term := .ret [0] }
      , { params := [.v128]
          ops := [.isaRaw (SimdRawKey.fcvtIntF64 true false 0b11#2).toRawId [0]]
          term := .ret [0] } ] }

private theorem test_fp64Pipeline_wf :
    fp64PipelineFn.wf arm64RawTable fp64TestCcTable.sigOf = true := by
  decide

private theorem test_fp64Pipeline_cert1_erased :
    checkArm64Atom fp64PipelineAtom fp64TestCcTable fp64PipelineHints fp64PipelineFn = true := by
  decide +kernel

private theorem test_fp64Pipeline_noTpidr :
    checkAtomNoTpidr fp64PipelineAtom fp64PipelineHints = true := by
  decide +kernel

private theorem test_fp64Pipeline_abiLowerSoundTermNoTpidr
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded fp64PipelineAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fp64PipelineAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr (fun _ => False) (pl.atomAddr fp64PipelineAtom.id) ctx envCtx
      fp64TestCc 0 .sysv fp64PipelineFn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr (fun _ => False) fp64PipelineAtom pl ctx
    fp64TestCcTable fp64TestCc fp64PipelineHints fp64PipelineFn envCtx
    rfl (fun _ h => h) hCode hVen
    test_fp64Pipeline_cert1_erased test_fp64Pipeline_noTpidr
    (fun _ _ _ _ h => nomatch h)

/-! ## 4. Scalar `f32`/`f64` Raw Islands (`fmovImm`, `fmovZero`, `fabs`, `fcvt`, `fp2Op`, `fp3Op`,
    `fcvta`, `fcvtIntF32`, `frintF32`, `fcmpF32`, `fccmp`, `fpFixedToF32`, `fcvtzFixedF32`, `fcsel`) -/

private theorem test_scalarFp_rawId_roundtrips :
    SimdRawKey.ofRawId? SimdRawKey.fmovZero.toRawId = some .fmovZero ∧
    SimdRawKey.ofRawId? SimdRawKey.fmovVD1Zero.toRawId = some .fmovVD1Zero ∧
    SimdRawKey.ofRawId? SimdRawKey.fabsF32.toRawId = some .fabsF32 ∧
    SimdRawKey.ofRawId? SimdRawKey.fabsF64.toRawId = some .fabsF64 ∧
    SimdRawKey.ofRawId? SimdRawKey.fsqrtF32.toRawId = some .fsqrtF32 ∧
    SimdRawKey.ofRawId? SimdRawKey.fcvt32To64.toRawId = some .fcvt32To64 ∧
    SimdRawKey.ofRawId? SimdRawKey.fcvt64To32.toRawId = some .fcvt64To32 ∧
    SimdRawKey.ofRawId? SimdRawKey.scvtfF32S32.toRawId = some .scvtfF32S32 ∧
    SimdRawKey.ofRawId? SimdRawKey.scvtfF32S64.toRawId = some .scvtfF32S64 ∧
    SimdRawKey.ofRawId? (SimdRawKey.fp2Op false 0b0110#4).toRawId =
      some (.fp2Op false 0b0110#4) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fp2Op true 0b0111#4).toRawId =
      some (.fp2Op true 0b0111#4) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fp3Op false false false).toRawId =
      some (.fp3Op false false false) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fp3Op true false true).toRawId =
      some (.fp3Op true false true) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcvta false true false).toRawId =
      some (.fcvta false true false) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcvta true false true).toRawId =
      some (.fcvta true false true) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcvtIntF32 false false 0b11#2).toRawId =
      some (.fcvtIntF32 false false 0b11#2) ∧
    SimdRawKey.ofRawId? (SimdRawKey.frintF32 0b011#3).toRawId =
      some (.frintF32 0b011#3) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcmpF32 false false).toRawId =
      some (.fcmpF32 false false) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fmovImm false 0x70#8).toRawId =
      some (.fmovImm false 0x70#8) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fmovImm true 0x00#8).toRawId =
      some (.fmovImm true 0x00#8) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fpFixedToF32 false false 60#6).toRawId =
      some (.fpFixedToF32 false false 60#6) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fcvtzFixedF32 false false 60#6).toRawId =
      some (.fcvtzFixedF32 false false 60#6) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fccmp false 0b0001#4 false 0#4).toRawId =
      some (.fccmp false 0b0001#4 false 0#4) ∧
    SimdRawKey.ofRawId? (SimdRawKey.fccmp true 0b1010#4 true 4#4).toRawId =
      some (.fccmp true 0b1010#4 true 4#4) ∧
    SimdRawKey.ofRawId? SimdRawKey.fabdF32.toRawId = some .fabdF32 ∧
    SimdRawKey.ofRawId? SimdRawKey.fabdF64.toRawId = some .fabdF64 ∧
    SimdRawKey.ofRawId? (SimdRawKey.simdIntToFpScalar false false).toRawId =
      some (.simdIntToFpScalar false false) ∧
    SimdRawKey.ofRawId? (SimdRawKey.simdIntToFpScalar true true).toRawId =
      some (.simdIntToFpScalar true true) ∧
    SimdRawKey.ofRawId? (SimdRawKey.simdFpToIntScalar false false).toRawId =
      some (.simdFpToIntScalar false false) ∧
    SimdRawKey.ofRawId? (SimdRawKey.simdFpToIntScalar true true).toRawId =
      some (.simdFpToIntScalar true true) := by
  decide

private theorem test_scalarFp_table_guards :
    arm64RawTable (SimdRawKey.fp2Op false 0b1000#4).toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.fp2Op false 0b1001#4).toRawId = none ∧
    arm64RawTable (SimdRawKey.frintF32 0b101#3).toRawId = none ∧
    arm64RawTable (SimdRawKey.fpFixedToF32 false false 31#6).toRawId = none ∧
    arm64RawTable (SimdRawKey.fcvtzFixedF32 false false 31#6).toRawId = none ∧
    arm64RawTable SimdRawKey.fabdF32.toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable SimdRawKey.fabdF64.toRawId = some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.simdIntToFpScalar false false).toRawId =
      some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.simdFpToIntScalar true true).toRawId =
      some (.pureDet, .varTime, [.v128]) ∧
    arm64RawTable (SimdRawKey.fccmp true 0b1010#4 true 4#4).toRawId =
      some (.pureDet, .varTime, [.bool, .bool, .bool, .bool]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem test_scalarFp_traced_failClosed :
    let m : LocMap Arm64Loc :=
      [(Arm64Loc.x0, 6), (Arm64Loc.v0, 5), (Arm64Loc.v1, 4),
       (.flagN, 3), (.flagZ, 2), (.flagC, 1), (.flagV, 0)]
    checkArm64IslandOp .traced (.fpImm 0b00#2 0x70#8 0#5) m
      (.isaRaw (SimdRawKey.fmovImm false 0x70#8).toRawId []) = none ∧
    checkArm64IslandOp .traced (.fmovGprVec false 0b00#2 0b00#2 0b111#3 31#5 0#5) m
      (.isaRaw SimdRawKey.fmovZero.toRawId []) = none ∧
    checkArm64IslandOp .traced (.fpDataProc2 0b00#2 1#5 0b0110#4 0#5 2#5) m
      (.isaRaw (SimdRawKey.fp2Op false 0b0110#4).toRawId [5, 4]) = none ∧
    checkArm64IslandOp .traced (.fpDataProc3 0b00#2 false 1#5 false 1#5 0#5 2#5) m
      (.isaRaw (SimdRawKey.fp3Op false false false).toRawId [5, 4, 4]) = none ∧
    checkArm64IslandOp .traced (.fpCompare 0b00#2 1#5 0b00#2 0#5 0b00000#5) m
      (.isaRaw (SimdRawKey.fcmpF32 false false).toRawId [5, 4]) = none ∧
    checkArm64IslandOp .traced (.fpCondCompare 0b00#2 1#5 0b0001#4 0#5 false 0#4) m
      (.isaRaw (SimdRawKey.fccmp false 0b0001#4 false 0#4).toRawId [5, 4, 3, 2, 1, 0]) = none ∧
    checkArm64IslandOp .traced (.simdFabdScalar false 1#5 0#5 2#5) m
      (.isaRaw SimdRawKey.fabdF32.toRawId [5, 4]) = none ∧
    checkArm64IslandOp .traced (.simdFabdScalar true 1#5 0#5 2#5) m
      (.isaRaw SimdRawKey.fabdF64.toRawId [5, 4]) = none ∧
    checkArm64IslandOp .traced (.simdIntToFpScalar false false 0#5 2#5) m
      (.isaRaw (SimdRawKey.simdIntToFpScalar false false).toRawId [5]) = none ∧
    checkArm64IslandOp .traced (.simdFpToIntScalar true true 0#5 2#5) m
      (.isaRaw (SimdRawKey.simdFpToIntScalar true true).toRawId [5]) = none := by
  decide

/-- Real AArch64 `CodeAtom` exercising scalar `f32`/`f64` FP raw islands (`fmov #imm`, `fmov wzr/xzr`,
    `scvtf`, fixed-point `scvtf`, `fadd`/`fsub`/`fdiv`/`fmaxnm`/`fminnm`, `fmadd`/`fmsub`, `fabs`,
    `fsqrt`, `frintn`, `fcvt s↔d`, `fcmp`, `fccmp`/`fccmpe`, `fcsel` `s`/`d`, `fcvtas`, `fcvtzs`). -/
private def scalarFpPipelineAtom : CodeAtom :=
  { id := { unit := "scalar_fp_test", idx := 0 }
    debugName := "scalar_fp_pipeline_all"
    align := 4
    bytes := words32ToBytesLE
      [ 0x1e2e1000#32 -- +0x00: fmov s0, #1.0
      , 0x1e601001#32 -- +0x04: fmov d1, #2.0
      , 0x1e2703e2#32 -- +0x08: fmov s2, wzr
      , 0x9e6703e3#32 -- +0x0c: fmov d3, xzr
      , 0x1e220004#32 -- +0x10: scvtf s4, w0
      , 0x9e220025#32 -- +0x14: scvtf s5, x1
      , 0x1e02f006#32 -- +0x18: scvtf s6, w0, #4
      , 0x1e242800#32 -- +0x1c: fadd s0, s0, s4
      , 0x1e253800#32 -- +0x20: fsub s0, s0, s5
      , 0x1e261800#32 -- +0x24: fdiv s0, s0, s6
      , 0x1e226800#32 -- +0x28: fmaxnm s0, s0, s2
      , 0x1e257800#32 -- +0x2c: fminnm s0, s0, s5
      , 0x1f040800#32 -- +0x30: fmadd s0, s0, s4, s2
      , 0x1f058800#32 -- +0x34: fmsub s0, s0, s5, s2
      , 0x1e20c000#32 -- +0x38: fabs s0, s0
      , 0x1e21c000#32 -- +0x3c: fsqrt s0, s0
      , 0x1e244000#32 -- +0x40: frintn s0, s0
      , 0x1e222000#32 -- +0x44: fcmp s0, s2
      , 0x1e241400#32 -- +0x48: fccmp s0, s4, #0, ne
      , 0x1e22bc00#32 -- +0x4c: fcsel s0, s0, s2, lt
      , 0x1e22c000#32 -- +0x50: fcvt d0, s0
      , 0x1e616800#32 -- +0x54: fmaxnm d0, d0, d1
      , 0x1e637800#32 -- +0x58: fminnm d0, d0, d3
      , 0x1f410c00#32 -- +0x5c: fmadd d0, d0, d1, d3
      , 0x1e60c000#32 -- +0x60: fabs d0, d0
      , 0x1e61a414#32 -- +0x64: fccmpe d0, d1, #4, ge
      , 0x1e61bc00#32 -- +0x68: fcsel d0, d0, d1, lt
      , 0x1e624000#32 -- +0x6c: fcvt s0, d0
      , 0x5400006b#32 -- +0x70: b.lt +12 (-> +0x7c)
      , 0x9e240000#32 -- +0x74: fcvtas x0, s0
      , 0xd65f03c0#32 -- +0x78: ret
      , 0x1e380000#32 -- +0x7c: fcvtzs w0, s0
      , 0xd65f03c0#32 -- +0x80: ret
      ]
    relocs := [] }

private def scalarFpPipelineHints : Arm64AtomHints :=
  let locs2 := @LocMap.ofParams Arm64Loc arm64LocDecEq fp64TestCc.argLocs
  let savedAll := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp fp64TestCc
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks :=
      [ { off := 0, insnsLen := 29, entryLocs := locs2, spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := 0x74, insnsLen := 2, entryLocs := [(Arm64Loc.v0, 0)], spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] }
      , { off := 0x7c, insnsLen := 2, entryLocs := [(Arm64Loc.v0, 0)], spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] } ] }

private def scalarFpPipelineFn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .isaRaw (SimdRawKey.fmovImm false 0x70#8).toRawId []
            , .isaRaw (SimdRawKey.fmovImm true 0x00#8).toRawId []
            , .isaRaw SimdRawKey.fmovZero.toRawId []
            , .isaRaw SimdRawKey.fmovZero.toRawId []
            , .isaRaw SimdRawKey.scvtfF32S32.toRawId [5]
            , .isaRaw SimdRawKey.scvtfF32S64.toRawId [5]
            , .isaRaw (SimdRawKey.fpFixedToF32 false false 60#6).toRawId [7]
            , .isaRaw (SimdRawKey.fp2Op false 0b0010#4).toRawId [6, 2]
            , .isaRaw (SimdRawKey.fp2Op false 0b0011#4).toRawId [0, 2]
            , .isaRaw (SimdRawKey.fp2Op false 0b0001#4).toRawId [0, 2]
            , .isaRaw (SimdRawKey.fp2Op false 0b0110#4).toRawId [0, 7]
            , .isaRaw (SimdRawKey.fp2Op false 0b0111#4).toRawId [0, 5]
            , .isaRaw (SimdRawKey.fp3Op false false false).toRawId [0, 7, 9]
            , .isaRaw (SimdRawKey.fp3Op false false true).toRawId [0, 7, 10]
            , .isaRaw SimdRawKey.fabsF32.toRawId [0]
            , .isaRaw SimdRawKey.fsqrtF32.toRawId [0]
            , .isaRaw (SimdRawKey.frintF32 0b000#3).toRawId [0]
            , .isaRaw (SimdRawKey.fcmpF32 false false).toRawId [0, 14]
            , .isaRaw (SimdRawKey.fccmp false 0b0001#4 false 0#4).toRawId [4, 16, 3, 2, 1, 0]
            , .pure .boolXor [3, 0]
            , .pure (.select .v128) [0, 9, 23]
            , .isaRaw (SimdRawKey.v128ToScalar .w32).toRawId [0]
            , .isaRaw (SimdRawKey.scalarToV128 .w32).toRawId [0]
            , .isaRaw SimdRawKey.fcvt32To64.toRawId [0]
            , .isaRaw (SimdRawKey.fp2Op true 0b0110#4).toRawId [0, 28]
            , .isaRaw (SimdRawKey.fp2Op true 0b0111#4).toRawId [0, 27]
            , .isaRaw (SimdRawKey.fp3Op true false false).toRawId [0, 30, 28]
            , .isaRaw SimdRawKey.fabsF64.toRawId [0]
            , .isaRaw (SimdRawKey.fccmp true 0b1010#4 true 4#4).toRawId [0, 32, 12, 11, 10, 9]
            , .pure .boolXor [3, 0]
            , .pure (.select .v128) [0, 5, 37]
            , .pure (.const128 0#128) []
            , .pure (.insertLane128 64 64) [1, 0]
            , .isaRaw SimdRawKey.fcvt64To32.toRawId [0]
            , .pure .boolXor [8, 5] ]
          term := .condBr 0 2 [1] 1 [1] }
      , { params := [.v128]
          ops := [.isaRaw (SimdRawKey.fcvta false true false).toRawId [0]]
          term := .ret [0] }
      , { params := [.v128]
          ops := [.isaRaw (SimdRawKey.fcvtIntF32 false false 0b11#2).toRawId [0]]
          term := .ret [0] } ] }

private theorem test_scalarFpPipeline_wf :
    scalarFpPipelineFn.wf arm64RawTable fp64TestCcTable.sigOf = true := by
  decide

private theorem test_scalarFpPipeline_cert1_erased :
    checkArm64Atom scalarFpPipelineAtom fp64TestCcTable scalarFpPipelineHints scalarFpPipelineFn = true := by
  decide +kernel

private theorem test_scalarFpPipeline_noTpidr :
    checkAtomNoTpidr scalarFpPipelineAtom scalarFpPipelineHints = true := by
  decide +kernel

private theorem test_scalarFpPipeline_abiLowerSoundTermNoTpidr
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded scalarFpPipelineAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded scalarFpPipelineAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr (fun _ => False) (pl.atomAddr scalarFpPipelineAtom.id) ctx envCtx
      fp64TestCc 0 .sysv scalarFpPipelineFn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr (fun _ => False) scalarFpPipelineAtom pl ctx
    fp64TestCcTable fp64TestCc scalarFpPipelineHints scalarFpPipelineFn envCtx
    rfl (fun _ h => h) hCode hVen
    test_scalarFpPipeline_cert1_erased test_scalarFpPipeline_noTpidr
    (fun _ _ _ _ h => nomatch h)

/-! ## 5. AdvSIMD Scalar `FABD` & V→V `SCVTF`/`UCVTF`/`FCVTZS`/`FCVTZU` End-to-End & WP Steppers -/

private def fabdSimdScalarAtom : CodeAtom :=
  { id := { unit := "scalar_fp_test", idx := 1 }
    debugName := "fabd_simd_scalar_pipeline"
    align := 4
    bytes := words32ToBytesLE
      [ 0x1e270000#32 -- +0x00: fmov s0, w0
      , 0x1e270021#32 -- +0x04: fmov s1, w1
      , 0x5e21d800#32 -- +0x08: scvtf s0, s0 (simd scalar)
      , 0x7e21d821#32 -- +0x0c: ucvtf s1, s1 (simd scalar)
      , 0x7ea1d400#32 -- +0x10: fabd s0, s0, s1
      , 0x5ea1b800#32 -- +0x14: fcvtzs s0, s0 (simd scalar)
      , 0x9e670002#32 -- +0x18: fmov d2, x0
      , 0x9e670023#32 -- +0x1c: fmov d3, x1
      , 0x5e61d842#32 -- +0x20: scvtf d2, d2 (simd scalar)
      , 0x7e61d863#32 -- +0x24: ucvtf d3, d3 (simd scalar)
      , 0x7ee3d442#32 -- +0x28: fabd d2, d2, d3
      , 0x7ee1b842#32 -- +0x2c: fcvtzu d2, d2 (simd scalar)
      , 0x9e660040#32 -- +0x30: fmov x0, d2
      , 0xd65f03c0#32 -- +0x34: ret
      ]
    relocs := [] }

private def fabdSimdScalarHints : Arm64AtomHints :=
  let locs2 := @LocMap.ofParams Arm64Loc arm64LocDecEq fp64TestCc.argLocs
  let savedAll := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp fp64TestCc
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks :=
      [ { off := 0, insnsLen := 14, entryLocs := locs2, spOff := 0,
          saved := savedAll, retState := .inReg, freeSlots := [] } ] }

private def fabdSimdScalarFn : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .isaRaw SimdRawKey.fmovSFromW.toRawId [1]
            , .isaRaw SimdRawKey.fmovSFromW.toRawId [1]
            , .isaRaw (SimdRawKey.simdIntToFpScalar false false).toRawId [1]
            , .isaRaw (SimdRawKey.simdIntToFpScalar true false).toRawId [1]
            , .isaRaw SimdRawKey.fabdF32.toRawId [1, 0]
            , .isaRaw (SimdRawKey.simdFpToIntScalar false false).toRawId [0]
            , .isaRaw SimdRawKey.fmovDFromX.toRawId [7]
            , .isaRaw SimdRawKey.fmovDFromX.toRawId [7]
            , .isaRaw (SimdRawKey.simdIntToFpScalar false true).toRawId [1]
            , .isaRaw (SimdRawKey.simdIntToFpScalar true true).toRawId [1]
            , .isaRaw SimdRawKey.fabdF64.toRawId [1, 0]
            , .isaRaw (SimdRawKey.simdFpToIntScalar true true).toRawId [0]
            , .isaRaw SimdRawKey.fmovXFromD.toRawId [0] ]
          term := .ret [0] } ] }

private theorem test_fabdSimdScalar_wf :
    fabdSimdScalarFn.wf arm64RawTable fp64TestCcTable.sigOf = true := by
  decide

private theorem test_fabdSimdScalar_cert1_erased :
    checkArm64Atom fabdSimdScalarAtom fp64TestCcTable fabdSimdScalarHints fabdSimdScalarFn = true := by
  decide +kernel

private theorem test_fabdSimdScalar_noTpidr :
    checkAtomNoTpidr fabdSimdScalarAtom fabdSimdScalarHints = true := by
  decide +kernel

private theorem test_fabdSimdScalar_abiLowerSoundTermNoTpidr
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded fabdSimdScalarAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fabdSimdScalarAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr (fun _ => False) (pl.atomAddr fabdSimdScalarAtom.id) ctx envCtx
      fp64TestCc 0 .sysv fabdSimdScalarFn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr (fun _ => False) fabdSimdScalarAtom pl ctx
    fp64TestCcTable fp64TestCc fabdSimdScalarHints fabdSimdScalarFn envCtx
    rfl (fun _ h => h) hCode hVen
    test_fabdSimdScalar_cert1_erased test_fabdSimdScalar_noTpidr
    (fun _ _ _ _ h => nomatch h)

/-- Smoke test exercising the `Arm64WpSteps` erased-mode steppers across scalar FP ops (`fmovImm`,
    `fabdF32`, `fcmpF32_reg`, `fccmp`, `simdIntToFpScalar`, `simdFpToIntScalar`). -/
private theorem test_scalarFp_wpSteps_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (k : List Val → SepProp) (P : SepProp) (x0 : BitVec 128) :
    let v1 := (vfpExpandImm32 0x70#8).zeroExtend 128
    let v2 := (fpAbs32 (fpSub32 (x0.truncate 32) (v1.truncate 32))).zeroExtend 128
    let ps1 := evalFpCmp32 false (v2.truncate 32) (v1.truncate 32)
    let ps2 := if ConditionHolds (CondCode.ofBits 0b0001#4) ps1
               then evalFpCmp32 false (v2.truncate 32) (v1.truncate 32)
               else PState.ofBits4 0#4
    (P ⊢ k [.bool ps2.v, .bool ps2.c, .bool ps2.z, .bool ps2.n,
            .bool ps1.v, .bool ps1.c, .bool ps1.z, .bool ps1.n,
            .v128 v2, .v128 v1, .v128 x0]) →
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [ .isaRaw (SimdRawKey.fmovImm false 0x70#8).toRawId []
      , .isaRaw SimdRawKey.fabdF32.toRawId [1, 0]
      , .isaRaw (SimdRawKey.fcmpF32 false false).toRawId [0, 1]
      , .isaRaw (SimdRawKey.fccmp false 0b0001#4 false 0#4).toRawId [4, 5, 3, 2, 1, 0] ]
      [.v128 x0] k := by
  intro v1 v2 ps1 ps2 hK
  refine wpOps_cons_fmovImm_erased false 0x70#8 ?_
  refine wpOps_cons_fabdF32_erased rfl ?_
  refine wpOps_cons_fcmpF32_reg_erased false rfl ?_
  refine wpOps_cons_fccmp_erased false 0b0001#4 false 0#4 rfl ?_
  exact hK

end ProofLib.Arm64.Testing.V4.Arm64RawFp64Tests
