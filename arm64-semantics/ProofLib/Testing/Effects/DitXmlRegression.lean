/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.Effects

/-!
# Offline ARM A64 XML `FEAT_DIT` Classification Regressions

Self-contained kernel-checked regression vectors derived from the official ARM A-Profile A64 XML
specification (`ISA_A64_xml_A_profile-2026-06`, `<operationalnotes>` citing `ARMARM_BEICCDDAB3`)
for offline verification of `Arm64.decode`, `Arm64.isDitCovered`, `Arm64.instEffectsBase`, and
`Arm64.instEffects`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.DitXmlRegression

open Arm64

def pureState (dit : Bool) : State :=
  { regs := { regs := fun _ => 0x20000#64 }
    vregs := { regs := fun _ => 0x0123456789abcdef_fedcba9876543210#128 }
    sp := 0x20000#64
    pc := 0x10000#64
    pstate := { n := true, z := false, c := true, v := false }
    mem := Mem.empty
    tpidrEl0 := 0x30000#64
    fpsr := 0#32
    dit := dit
    exclFails := []
    status := .Running
    os := {} }

def isVarTimeWord (w : BitVec 32) : Bool :=
  match Arm64.decode w with
  | none => false
  | some inst =>
    let s := pureState true
    !isDitCovered inst && (instEffectsBase s s inst).any fun | .varTime => true | _ => false

def isDivOpWord (w : BitVec 32) : Bool :=
  match Arm64.decode w with
  | none => false
  | some inst =>
    let s := pureState true
    !isDitCovered inst && (instEffectsBase s s inst).any fun | .divOp .. => true | _ => false

def isDitSafeWord (w : BitVec 32) : Bool :=
  match Arm64.decode w with
  | none => false
  | some inst =>
    let s := pureState true
    isDitCovered inst &&
      !((instEffectsBase s s inst).any fun | .varTime | .divOp .. => true | _ => false)

def isNonDitWord (w : BitVec 32) : Bool :=
  match Arm64.decode w with
  | none => false
  | some inst =>
    let s := pureState true
    !isDitCovered inst &&
      !((instEffectsBase s s inst).any fun | .varTime | .divOp .. => true | _ => false)

def isNonDitEmitsDataWord (w : BitVec 32) : Bool :=
  match Arm64.decode w with
  | none => false
  | some inst =>
    let s := pureState true
    !isDitCovered inst &&
      ((instEffects s s inst).any fun | .nonDit _ => true | _ => false)

/-- Representative XML `FEAT_DIT`-covered 32-bit words (`ARMARM_BEICCDDAB3`) across GP ALU,
    CRC32/CRC32C, loads/stores, ordered/exclusive/LSE atomics, crypto, and AdvSIMD integer ops. -/
def ditSafeVectors : List (BitVec 32) := [
  0x9100a820#32, -- ADD X0, X1, #42 (`ADD_addsub_imm`)
  0x1ac04022#32, -- CRC32B W2, W1, W0 (`CRC32`)
  0x9ac05c22#32, -- CRC32CX W2, W1, X0 (`CRC32C`)
  0xf9400020#32, -- LDR X0, [X1] (`LDR_imm_gen`)
  0xf8200022#32, -- LDADD X0, X2, [X1] (`LDADD`)
  0xb8bfc022#32, -- LDAPR W2, [X1] (`LDAPR`)
  0x4e284820#32, -- AESE V0.16B, V1.16B (`AESE`)
  0x5e280820#32, -- SHA1H S0, S1 (`SHA1H`)
  0xce800420#32, -- XAR V0.2D, V1.2D, V2.2D, #1 (`XAR`)
  0x0e228420#32, -- ADD V0.8B, V1.8B, V2.8B (`ADD_advsimd`)
  0x0e220420#32, -- SHADD V0.8B, V1.8B, V2.8B (`SHADD_advsimd`)
  0x0e62b420#32, -- SQDMULH V0.4H, V1.4H, V2.4H (`SQDMULH_advsimd_vec`)
  0x2e62b420#32, -- SQRDMULH V0.4H, V1.4H, V2.4H (`SQRDMULH_advsimd_vec`)
  0x2f42d020#32, -- SQRDMLAH V0.4H, V1.4H, V2.H[0] (`SQRDMLAH_advsimd_elt`)
  0x4f82e020#32  -- SDOT V0.4S, V1.16B, V2.4B[0] (`SDOT_advsimd_elt`)
]

/-- Representative XML non-DIT (non-FP, non-div) 32-bit words covering `CAS*`/`CASP`/`SWP*`,
    literal loads, `PRFM`, `MRS`/`MSR`, `DC ZVA`, all 6 bitwise `FMOV (general)` encodings, and all
    AdvSIMD saturating / rounding-halving / reciprocal-estimate ops. -/
def nonDitVectors : List (BitVec 32) := [
  0x88a07c43#32, -- CAS (`CAS`)
  0x08a07c43#32, -- CASB (`CASB`)
  0x48a07c43#32, -- CASH (`CASH`)
  0x08207c00#32, -- CASP (`CASP`)
  0xb8208022#32, -- SWP (`SWP`)
  0x38208022#32, -- SWPB (`SWPB`)
  0x78208022#32, -- SWPH (`SWPH`)
  0x18000020#32, -- LDR literal (`LDR_lit_gen`)
  0x98000020#32, -- LDRSW literal (`LDRSW_lit`)
  0x1c000020#32, -- LDR SIMD literal (`LDR_lit_fpsimd`)
  0xf9800401#32, -- PRFM immediate (`PRFM_imm`)
  0xd8000020#32, -- PRFM literal (`PRFM_lit`)
  0xf8a16840#32, -- PRFM register (`PRFM_reg`)
  0xd53b42a0#32, -- MRS X0, DIT (`MRS`)
  0xd53b42bf#32, -- MRS XZR, DIT (`MRS` with `Rt = XZR`)
  0xd51b42a0#32, -- MSR DIT, X0 (`MSR_reg`)
  0xd50b7420#32, -- DC ZVA, X0 (`DC_SYS`)
  0x1e260020#32, -- FMOV W0, S1 (`FMOV_float_gen`)
  0x1e270020#32, -- FMOV S0, W1 (`FMOV_float_gen`)
  0x9e660020#32, -- FMOV X0, D1 (`FMOV_float_gen`)
  0x9e670020#32, -- FMOV D0, X1 (`FMOV_float_gen`)
  0x9eae0020#32, -- FMOV X0, V1.D[1] (`FMOV_float_gen`)
  0x9eaf0020#32, -- FMOV V0.D[1], X1 (`FMOV_float_gen`)
  0x0e200c22#32, -- SQADD (`SQADD_advsimd`)
  0x2e200c22#32, -- UQADD (`UQADD_advsimd`)
  0x0e202c22#32, -- SQSUB (`SQSUB_advsimd`)
  0x2e202c22#32, -- UQSUB (`UQSUB_advsimd`)
  0x0e201422#32, -- SRHADD (`SRHADD_advsimd`)
  0x2e201422#32, -- URHADD (`URHADD_advsimd`)
  0x0e204c22#32, -- SQSHL reg (`SQSHL_advsimd_reg`)
  0x2e204c22#32, -- UQSHL reg (`UQSHL_advsimd_reg`)
  0x0e205c22#32, -- SQRSHL (`SQRSHL_advsimd`)
  0x2e205c22#32, -- UQRSHL (`UQRSHL_advsimd`)
  0x0f097401#32, -- SQSHL imm (`SQSHL_advsimd_imm`)
  0x2f097401#32, -- UQSHL imm (`UQSHL_advsimd_imm`)
  0x2f096401#32, -- SQSHLU (`SQSHLU_advsimd`)
  0x0f099401#32, -- SQSHRN (`SQSHRN_advsimd`)
  0x0f099c01#32, -- SQRSHRN (`SQRSHRN_advsimd`)
  0x2f099401#32, -- UQSHRN (`UQSHRN_advsimd`)
  0x2f099c01#32, -- UQRSHRN (`UQRSHRN_advsimd`)
  0x2f098401#32, -- SQSHRUN (`SQSHRUN_advsimd`)
  0x2f098c01#32, -- SQRSHRUN (`SQRSHRUN_advsimd`)
  0x0e203801#32, -- SUQADD (`SUQADD_advsimd`)
  0x2e203801#32, -- USQADD (`USQADD_advsimd`)
  0x0e207801#32, -- SQABS (`SQABS_advsimd`)
  0x2e207801#32, -- SQNEG (`SQNEG_advsimd`)
  0x0e214801#32, -- SQXTN (`SQXTN_advsimd`)
  0x2e214801#32, -- UQXTN (`UQXTN_advsimd`)
  0x2e212801#32, -- SQXTUN (`SQXTUN_advsimd`)
  0x7f53f085#32, -- SQRDMLSH elem (`SQRDMLSH_advsimd_elt`)
  0x5f533085#32, -- SQDMLAL elem (`SQDMLAL_advsimd_elt`)
  0x5f537085#32, -- SQDMLSL elem (`SQDMLSL_advsimd_elt`)
  0x4f53b085#32, -- SQDMULL elem (`SQDMULL_advsimd_elt`)
  0x5e639085#32, -- SQDMLAL scalar (`SQDMLAL_advsimd_vec`)
  0x5e63b085#32, -- SQDMLSL scalar (`SQDMLSL_advsimd_vec`)
  0x5e63d085#32, -- SQDMULL scalar (`SQDMULL_advsimd_vec`)
  0x0ea1c801#32, -- URECPE (`URECPE_advsimd`)
  0x2ea1c801#32  -- URSQRTE (`URSQRTE_advsimd`)
]

/-- Register-only non-DIT vectors (including `PRFM (reg)`, `MRS XZR, DIT`, and all 6 bitwise
    `FMOV`) emit a non-empty `.nonDit` event even when `PSTATE.DIT = 1`. -/
def nonDitRegOnlyVectors : List (BitVec 32) :=
  nonDitVectors.drop 12

/-- Representative `.varTime` fail-closed 32-bit words (scalar/vector FP, conservative `FCSEL`,
    FP conversions, unmodeled sysregs, read-only `MSR DCZID_EL0`, non-zero `MSR FPCR`, `UDF`,
    `BRK`, non-zero `SVC`, and trapping unallocated AdvSIMD sub-opcodes). -/
def varTimeVectors : List (BitVec 32) := [
  0x1e200c22#32, -- FCSEL S2, S1, S0, EQ (conservative `.varTime`)
  0x1e222820#32, -- FADD S0, S1, S2
  0x1e220020#32, -- SCVTF S0, W1 (`fmovGprVec` conversion)
  0x1ee24020#32, -- FCVT S0, H1 (`FCVT_float` H->S)
  0x0f00f420#32, -- FMOV V0.2S, #imm8 (`FMOV_advsimd`)
  0x0ea0f820#32, -- FABS V0.2S, V1.2S (`FABS_advsimd`)
  0x2ea0f820#32, -- FNEG V0.2S, V1.2S (`FNEG_advsimd`)
  0xd5380000#32, -- MRS X0, unmodeled sysreg
  0xd51b00e0#32, -- MSR DCZID_EL0, X0 (read-only sysreg write)
  0xd51b4400#32, -- MSR FPCR, X0 with non-zero X0 (traps)
  0x00000001#32, -- UDF #1
  0xd4200020#32, -- BRK #1
  0xd4000021#32, -- SVC #1 (unmodeled non-zero SVC)
  0x0e000400#32, -- simdInsDup imm5[3:0]=0 (UNDEFINED)
  0x0f400420#32, -- simdImmShift SSHR q=0, immh=8 (UNDEFINED)
  0x0ee03422#32, -- simdThreeSame CMGT q=0, size=3 (UNDEFINED)
  0x0e020820#32, -- simdPermute opcode=000 (UNDEFINED)
  0x0ee08801#32, -- simdTwoRegMisc CMGT #0 q=0, size=3 (UNDEFINED)
  0x0eb03801#32, -- simdAcrossLanes SADDLV q=0, size=2 (UNDEFINED)
  0x2e024020#32, -- simdExt q=0, imm4=8 (UNDEFINED)
  0x4eff9fff#32, -- MUL size=11 (unallocated)
  0x4ef1bbff#32  -- ADDV size=11 (unallocated)
]

/-- Integer division (`UDIV`/`SDIV`, 32-bit and 64-bit) emits `.divOp` and is non-DIT. -/
def divOpVectors : List (BitVec 32) := [
  0x1ac20820#32, -- UDIV W0, W1, W2
  0x1ac20c20#32, -- SDIV W0, W1, W2
  0x9ac20820#32, -- UDIV X0, X1, X2
  0x9ac20c20#32  -- SDIV X0, X1, X2
]

theorem ditSafeVectors_ok : ditSafeVectors.all isDitSafeWord = true := by decide

theorem nonDitVectors_ok : nonDitVectors.all isNonDitWord = true := by decide

theorem nonDitRegOnlyVectors_emit : nonDitRegOnlyVectors.all isNonDitEmitsDataWord = true := by
  decide

theorem varTimeVectors_ok : varTimeVectors.all isVarTimeWord = true := by decide

theorem divOpVectors_ok : divOpVectors.all isDivOpWord = true := by decide

/-- `FEAT_RPRFM` `RPRFM (register)` (`Rt[4:3] = 11`) returns `none` from `Arm64.decode` instead of
    decoding as `PRFM (register)`. -/
theorem rprfm_reg_decode_none : Arm64.decode 0xf8a0483a#32 = none := by decide

end ProofLib.Testing.Effects.DitXmlRegression

end
