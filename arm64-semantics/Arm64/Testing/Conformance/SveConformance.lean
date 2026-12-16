/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA
public import Arm64.Testing.Harness.Encode

/-!
# Kernel-Checked ARMv9 SVE / SVE2 Conformance

`decide +kernel` conformance theorems over `Arm64.decode`, `Arm64.SveState`, and
`Arm64.execInstPure` covering:
- Concrete `clang -march=armv9-a+sve2` decode coverage across all 70 SVE/SVE2 mnemonics and
  operand forms (plus FP and scatter stores) with exact decoded AST assertions.
- Rejection (`decode w = none`) of architecturally reserved/unallocated encodings.
- Multi-VL architectural state (`VL ∈ {128, 256, 512}`) and `V`/`Z` register aliasing, including
  upper-bit zeroing of `Z[d][VL-1:128]` on 128-bit NEON/FP writes and linear `VL` scaling of
  `RDVL`/`ADDVL`/`ADDPL`/`CNT*`/`INC*`.
- End-to-end execution semantics (`execInstPure`) at both `VL = 128` (`vlLen = 0#4`) and
  `VL = 256` (`vlLen = 1#4`) across Groups A–F.
-/

@[expose] public section

namespace Testing

open Arm64

abbrev SveTestState := CpuState Unit Unit

def mkSve (vlLen : BitVec 4) : SveTestState :=
  { sve := SveState.ofVlLen vlLen, os := () }

def packZ (w : Nat) (lanes : List (BitVec w)) : BitVec 2048 :=
  let rec go (e : Nat) : List (BitVec w) → BitVec 2048
    | [] => 0#2048
    | v :: vs => Sve.setZElem (go (e + 1) vs) e w v
  go 0 lanes

def zLanes (s : SveTestState) (idx : BitVec 5) (w n : Nat) : List (BitVec w) :=
  let z := s.readZReg idx
  let rec go (e rem : Nat) : List (BitVec w) :=
    match rem with
    | 0 => []
    | k + 1 => Sve.getZElem z e w :: go (e + 1) k
  go 0 n

def mkRwMem (base : BitVec 64) (len : Nat) (fn : Nat → BitVec 8) : Mem Unit :=
  Mem.ofFn
    (fun a =>
      let off := (a - base).toNat
      if off < len then fn off else 0#8)
    (fun a => if (a - base).toNat < len then some Perm.rw else none)

def isException (s : SveTestState) : Bool :=
  match s.status with
  | .Exception _ => true
  | _ => false

/-! ## Section 1: Concrete `clang -march=armv9-a+sve2` Decode Coverage (Groups A–F) -/

/-- Group A decode conformance: `RDVL`, `ADDVL`, `ADDPL`, `CNTB/H/W/D`, `INCB/H/W/D`,
    `PTRUE`/`PTRUES` (all operand patterns), `WHILELT`/`WHILELO`/`WHILEGT`, `NOT`, `PTEST`,
    `SETFFR`, `WRFFR`, `RDFFR`. -/
theorem sve_decode_groupA_conformance :
    -- RDVL, ADDVL, ADDPL
    decode 0x04bf5060#32 = some (.sve (.rdvl 0#5 3#6)) ∧
    decode 0x043f5060#32 = some (.sve (.addvl 0#5 31#5 3#6)) ∧
    decode 0x043f57df#32 = some (.sve (.addvl 31#5 31#5 0x3e#6)) ∧
    decode 0x047f5081#32 = some (.sve (.addpl 1#5 31#5 4#6)) ∧
    -- CNTB/H/W/D, INCB/H/W/D
    decode 0x0420e3e1#32 = some (.sve (.cntElem .B8  1#5 31#5 0#4)) ∧
    decode 0x0460e3e0#32 = some (.sve (.cntElem .H16 0#5 31#5 0#4)) ∧
    decode 0x04a0e3e3#32 = some (.sve (.cntElem .S32 3#5 31#5 0#4)) ∧
    decode 0x04e0e3e2#32 = some (.sve (.cntElem .D64 2#5 31#5 0#4)) ∧
    decode 0x0430e3e2#32 = some (.sve (.incDecScalar .B8  .wrap false false 2#5 31#5 0#4)) ∧
    decode 0x0470e3e1#32 = some (.sve (.incDecScalar .H16 .wrap false false 1#5 31#5 0#4)) ∧
    decode 0x04b0e3e0#32 = some (.sve (.incDecScalar .S32 .wrap false false 0#5 31#5 0#4)) ∧
    decode 0x04f0e3e3#32 = some (.sve (.incDecScalar .D64 .wrap false false 3#5 31#5 0#4)) ∧
    -- PTRUE / PTRUES (vl8, vl4, all, vl2, vl16)
    decode 0x2558e100#32 = some (.sve (.ptrue .H16 false 8#5 0#4)) ∧
    decode 0x2558e081#32 = some (.sve (.ptrue .H16 false 4#5 1#4)) ∧
    decode 0x2598e082#32 = some (.sve (.ptrue .S32 false 4#5 2#4)) ∧
    decode 0x2558e3e3#32 = some (.sve (.ptrue .H16 false 31#5 3#4)) ∧
    decode 0x2598e044#32 = some (.sve (.ptrue .S32 false 2#5 4#4)) ∧
    decode 0x2518e125#32 = some (.sve (.ptrue .B8  false 9#5 5#4)) ∧
    decode 0x2599e046#32 = some (.sve (.ptrue .S32 true  2#5 6#4)) ∧
    -- WHILELT / WHILELO / WHILEGT
    decode 0x25a21420#32 = some (.sve (.whileCmp .S32 .lt true  1#5 2#5 0#4)) ∧
    decode 0x256317e1#32 = some (.sve (.whileCmp .H16 .lt true  31#5 3#5 1#4)) ∧
    decode 0x25650482#32 = some (.sve (.whileCmp .H16 .lt false 4#5 5#5 2#4)) ∧
    decode 0x25611fe0#32 = some (.sve (.whileCmp .H16 .lo true  31#5 1#5 0#4)) ∧
    decode 0x25a710d3#32 = some (.sve (.whileCmp .S32 .gt true  6#5 7#5 3#4)) ∧
    -- NOT (EOR pred), PTEST, SETFFR, WRFFR, RDFFR
    decode 0x25014640#32 = some (.sve (.predLogic .eor false true 1#4 2#4 1#4 0#4)) ∧
    decode 0x2550c020#32 = some (.sve (.ptest 0#4 1#4)) ∧
    decode 0x252c9000#32 = some (.sve .setffr) ∧
    decode 0x25289040#32 = some (.sve (.wrffr 2#4)) ∧
    decode 0x2519f003#32 = some (.sve (.rdffr none false 3#4)) ∧
    decode 0x2518f003#32 = some (.sve (.rdffr (some 0#4) false 3#4)) := by
  decide +kernel

/-- Group B load decode conformance: `LDR` (Z & P), `LD1B/SB/H/SH/W`, `LD1RSH`, `LDFF1W`,
    and gather loads (`[r, z.s, uxtw/sxtw]`, `[z.d, #imm]`). -/
theorem sve_decode_groupB_loads_conformance :
    -- LDR (Z & P)
    decode 0x85804c20#32 = some (.sve (.ldrZ 0#5 1#5 3#9)) ∧
    decode 0x858043e2#32 = some (.sve (.ldrZ 2#5 31#5 0#9)) ∧
    decode 0x85800883#32 = some (.sve (.ldrP 3#4 4#5 2#9)) ∧
    -- LD1B (all 6 forms)
    decode 0xa4224020#32 = some (.sve (.ld1Reg .normal .H16 .B8 false 0#3 1#5 2#5 0#5)) ∧
    decode 0xa420a441#32 = some (.sve (.ld1Imm .normal .H16 .B8 false 1#3 2#5 1#5 0#4)) ∧
    decode 0xa4444862#32 = some (.sve (.ld1Reg .normal .S32 .B8 false 2#3 3#5 4#5 2#5)) ∧
    decode 0x84054c83#32 = some (.sve (.ld1GatherScalarVec false .B8 false false false false false 3#3 4#5 5#5 3#5)) ∧
    decode 0xa442b0a4#32 = some (.sve (.ld1Imm .normal .S32 .B8 false 4#3 5#5 4#5 2#4)) ∧
    decode 0x844754c5#32 = some (.sve (.ld1GatherScalarVec false .B8 false false false true  false 5#3 6#5 7#5 5#5)) ∧
    -- LD1SB (all 5 forms)
    decode 0xa5a24020#32 = some (.sve (.ld1Reg .normal .S32 .B8 true 0#3 1#5 2#5 0#5)) ∧
    decode 0x84030441#32 = some (.sve (.ld1GatherScalarVec false .B8 true false false false false 1#3 2#5 3#5 1#5)) ∧
    decode 0xa5a0a862#32 = some (.sve (.ld1Imm .normal .S32 .B8 true 2#3 3#5 2#5 0#4)) ∧
    decode 0xa5c54c83#32 = some (.sve (.ld1Reg .normal .H16 .B8 true 3#3 4#5 5#5 3#5)) ∧
    decode 0xa5c0b0a4#32 = some (.sve (.ld1Imm .normal .H16 .B8 true 4#3 5#5 4#5 0#4)) ∧
    -- LD1H (all 6 forms including vector-base gather)
    decode 0xa4a24020#32 = some (.sve (.ld1Reg .normal .H16 .H16 false 0#3 1#5 2#5 0#5)) ∧
    decode 0xa4a0a441#32 = some (.sve (.ld1Imm .normal .H16 .H16 false 1#3 2#5 1#5 0#4)) ∧
    decode 0xc4a0c883#32 = some (.sve (.ld1GatherVecImm true .H16 false false 2#3 4#5 3#5 0#5)) ∧
    decode 0xa4c74cc5#32 = some (.sve (.ld1Reg .normal .S32 .H16 false 3#3 6#5 7#5 5#5)) ∧
    decode 0xa4c0b106#32 = some (.sve (.ld1Imm .normal .S32 .H16 false 4#3 8#5 6#5 0#4)) ∧
    decode 0xc4a3d507#32 = some (.sve (.ld1GatherVecImm true .H16 false false 5#3 8#5 7#5 3#5)) ∧
    -- LD1SH, LD1W, LD1RSH, LDFF1W
    decode 0xa5224020#32 = some (.sve (.ld1Reg .normal .S32 .H16 true 0#3 1#5 2#5 0#5)) ∧
    decode 0xa540a020#32 = some (.sve (.ld1Imm .normal .S32 .S32 false 0#3 1#5 0#5 0#4)) ∧
    decode 0xa5444462#32 = some (.sve (.ld1Reg .normal .S32 .S32 false 1#3 3#5 4#5 2#5)) ∧
    decode 0x8542a020#32 = some (.sve (.ld1r .S32 .H16 true 0#3 1#5 0#5 2#6)) ∧
    decode 0xa5426020#32 = some (.sve (.ld1Reg .firstFault .S32 .S32 false 0#3 1#5 2#5 0#5)) := by
  decide +kernel

/-- Group B store & multi-structure decode conformance: `STR` (Z & P), `ST1B/H/W`,
    scatter `ST1W` (`[r, z.s, uxtw #2]`, `[z.s, #imm]`), and `LD2H`/`LD2W`/`ST2W`/`ST3H`/`ST4H`. -/
theorem sve_decode_groupB_stores_struct_conformance :
    -- STR (Z & P)
    decode 0xe5bf5820#32 = some (.sve (.strZ 0#5 1#5 0x1fe#9)) ∧
    decode 0xe58043e2#32 = some (.sve (.strZ 2#5 31#5 0#9)) ∧
    decode 0xe5800483#32 = some (.sve (.strP 3#4 4#5 1#9)) ∧
    -- ST1B (all 4 forms), ST1H (all 5 forms), ST1W (2 contiguous + 2 scatter)
    decode 0xe4424020#32 = some (.sve (.st1Reg false .S32 .B8  0#3 1#5 2#5 0#5)) ∧
    decode 0xe4234441#32 = some (.sve (.st1Reg false .H16 .B8  1#3 2#5 3#5 1#5)) ∧
    decode 0xe441e862#32 = some (.sve (.st1Imm false .S32 .B8  2#3 3#5 2#5 1#4)) ∧
    decode 0xe420ec83#32 = some (.sve (.st1Imm false .H16 .B8  3#3 4#5 3#5 0#4)) ∧
    decode 0xe4c24020#32 = some (.sve (.st1Reg false .S32 .H16 0#3 1#5 2#5 0#5)) ∧
    decode 0xe4a0e441#32 = some (.sve (.st1Imm false .H16 .H16 1#3 2#5 1#5 0#4)) ∧
    decode 0xe4c0e862#32 = some (.sve (.st1Imm false .S32 .H16 2#3 3#5 2#5 0#4)) ∧
    decode 0xe4a54c83#32 = some (.sve (.st1Reg false .H16 .H16 3#3 4#5 5#5 3#5)) ∧
    decode 0xe4cff0a4#32 = some (.sve (.st1Imm false .S32 .H16 4#3 5#5 4#5 0xf#4)) ∧
    decode 0xe540e020#32 = some (.sve (.st1Imm false .S32 .S32 0#3 1#5 0#5 0#4)) ∧
    decode 0xe5444462#32 = some (.sve (.st1Reg false .S32 .S32 1#3 3#5 4#5 2#5)) ∧
    decode 0xe5648462#32 = some (.sve (.st1ScatterScalarVec false .S32 true false false 1#3 3#5 4#5 2#5)) ∧
    decode 0xe562a482#32 = some (.sve (.st1ScatterVecImm false .S32 1#3 4#5 2#5 2#5)) ∧
    -- Interleaved multi-structure LD2H, LD2W, ST2W, ST3H, ST4H
    decode 0xa4a2c020#32 = some (.sve (.ldNReg 2 .H16 0#3 1#5 2#5 0#5)) ∧
    decode 0xa520e020#32 = some (.sve (.ldNImm 2 .S32 0#3 1#5 0#5 0#4)) ∧
    decode 0xe530e020#32 = some (.sve (.stNImm 2 .S32 0#3 1#5 0#5 0#4)) ∧
    decode 0xe4d0e020#32 = some (.sve (.stNImm 3 .H16 0#3 1#5 0#5 0#4)) ∧
    decode 0xe4f0e020#32 = some (.sve (.stNImm 4 .H16 0#3 1#5 0#5 0#4)) := by
  decide +kernel

/-- Group C arithmetic decode conformance: `ADD`, `SUB`, `MUL`, `MLA`, `MAD`, `SDOT`. -/
theorem sve_decode_groupC_arith_conformance :
    -- ADD (5 forms), SUB (4 forms)
    decode 0x04620020#32 = some (.sve (.intBinUnpred .H16 .add 1#5 2#5 0#5)) ∧
    decode 0x04a50083#32 = some (.sve (.intBinUnpred .S32 .add 4#5 5#5 3#5)) ∧
    decode 0x25e0c206#32 = some (.sve (.intBinImm .D64 .add 6#5 0x10#8 false)) ∧
    decode 0x04400907#32 = some (.sve (.intBinPred .H16 .add 2#3 8#5 7#5)) ∧
    decode 0x25a0c0a9#32 = some (.sve (.intBinImm .S32 .add 9#5 5#8 false)) ∧
    decode 0x04620420#32 = some (.sve (.intBinUnpred .H16 .sub 1#5 2#5 0#5)) ∧
    decode 0x04a50483#32 = some (.sve (.intBinUnpred .S32 .sub 4#5 5#5 3#5)) ∧
    decode 0x2561c0e6#32 = some (.sve (.intBinImm .H16 .sub 6#5 7#8 false)) ∧
    decode 0x25a1c187#32 = some (.sve (.intBinImm .S32 .sub 7#5 12#8 false)) ∧
    -- MUL (4 forms), MLA (5 forms), MAD (2 forms), SDOT (3 forms)
    decode 0x44a2f820#32 = some (.sve (.sve2Indexed .S32 .mul 1#5 2#5 0#5 0)) ∧
    decode 0x2570dfa3#32 = some (.sve (.intBinImm .H16 .mul 3#5 0xfd#8 false)) ∧
    decode 0x04a660a4#32 = some (.sve (.sve2MulUnpred .S32 .mul 5#5 6#5 4#5)) ∧
    decode 0x44abf907#32 = some (.sve (.sve2Indexed .S32 .mul 8#5 3#5 7#5 1)) ∧
    decode 0x44a20820#32 = some (.sve (.sve2Indexed .S32 .mla 1#5 2#5 0#5 0)) ∧
    decode 0x44ad0883#32 = some (.sve (.sve2Indexed .S32 .mla 4#5 5#5 3#5 1)) ∧
    decode 0x44b108e6#32 = some (.sve (.sve2Indexed .S32 .mla 7#5 1#5 6#5 2)) ∧
    decode 0x44bf0928#32 = some (.sve (.sve2Indexed .S32 .mla 9#5 7#5 8#5 3)) ∧
    decode 0x048c456a#32 = some (.sve (.intMlaPred .S32 .mla 1#3 11#5 12#5 10#5)) ∧
    decode 0x0441c040#32 = some (.sve (.intMlaPred .H16 .mad 0#3 2#5 1#5 0#5)) ∧
    decode 0x0484c4a3#32 = some (.sve (.intMlaPred .S32 .mad 1#3 5#5 4#5 3#5)) ∧
    decode 0x44e20020#32 = some (.sve (.intDotIdx true false 1#5 2#5 0#5 0)) ∧
    decode 0x44f50083#32 = some (.sve (.intDotIdx true false 4#5 5#5 3#5 1)) ∧
    decode 0x44c800e6#32 = some (.sve (.intDotVec true false 7#5 8#5 6#5)) := by
  decide +kernel

/-- Group C min/max/unary/bitwise/shift decode conformance: `SMAX`, `SMIN`, `UMIN`, `SABD`,
    `URHADD`, `ABS`, `NEG`, `AND`, `ORR`, `LSL`, `LSR`, `ASR`, `SRSHR`, `SSRA`. -/
theorem sve_decode_groupC_minmax_shift_conformance :
    -- SMAX, SMIN, UMIN, SABD, URHADD, ABS, NEG
    decode 0x04480020#32 = some (.sve (.intBinPred .H16 .smax 0#3 1#5 0#5)) ∧
    decode 0x25a8dec2#32 = some (.sve (.intBinImm .S32 .smax 2#5 0xf6#8 false)) ∧
    decode 0x04880483#32 = some (.sve (.intBinPred .S32 .smax 1#3 4#5 3#5)) ∧
    decode 0x2568c285#32 = some (.sve (.intBinImm .H16 .smax 5#5 20#8 false)) ∧
    decode 0x044a0020#32 = some (.sve (.intBinPred .H16 .smin 0#3 1#5 0#5)) ∧
    decode 0x048a0462#32 = some (.sve (.intBinPred .S32 .smin 1#3 3#5 2#5)) ∧
    decode 0x25aacc84#32 = some (.sve (.intBinImm .S32 .smin 4#5 100#8 false)) ∧
    decode 0x25abc1e0#32 = some (.sve (.intBinImm .S32 .umin 0#5 15#8 false)) ∧
    decode 0x044c0020#32 = some (.sve (.intBinPred .H16 .sabd 0#3 1#5 0#5)) ∧
    decode 0x44958020#32 = some (.sve (.intBinPred .S32 .urhadd 0#3 1#5 0#5)) ∧
    decode 0x0496a020#32 = some (.sve (.intUnaryPred .S32 .abs false 0#3 1#5 0#5)) ∧
    decode 0x0457a020#32 = some (.sve (.intUnaryPred .H16 .neg false 0#3 1#5 0#5)) ∧
    decode 0x0497a462#32 = some (.sve (.intUnaryPred .S32 .neg false 1#3 3#5 2#5)) ∧
    -- AND, ORR, LSL, LSR, ASR, SRSHR, SSRA
    decode 0x058000e0#32 = some (.sve (.bitBinImm .and 0#5 0x0007#13 0x000000ff000000ff#64)) ∧
    decode 0x058004e1#32 = some (.sve (.bitBinImm .and 1#5 0x0027#13 0x00ff00ff00ff00ff#64)) ∧
    decode 0x04623020#32 = some (.sve (.bitBinUnpred .orr 1#5 2#5 0#5)) ∧
    decode 0x05020063#32 = some (.sve (.bitBinImm .orr 3#5 0x1003#13 0x000000000000000f#64)) ∧
    decode 0x04659c20#32 = some (.sve (.shiftImmUnpred .S32 .lsl 1#5 0#5 5)) ∧
    decode 0x04339c62#32 = some (.sve (.shiftImmUnpred .H16 .lsl 3#5 2#5 3)) ∧
    decode 0x047d9420#32 = some (.sve (.shiftImmUnpred .S32 .lsr 1#5 0#5 3)) ∧
    decode 0x04518062#32 = some (.sve (.shiftVecPred .H16 .lsr 0#3 3#5 2#5)) ∧
    decode 0x04908020#32 = some (.sve (.shiftVecPred .S32 .asr 0#3 1#5 0#5)) ∧
    decode 0x047c9062#32 = some (.sve (.shiftImmUnpred .S32 .asr 3#5 2#5 4)) ∧
    decode 0x044c8360#32 = some (.sve (.shiftImmPred .S32 .srshr 0#3 0#5 5)) ∧
    decode 0x455de020#32 = some (.sve (.sraImm .S32 .ssra 1#5 0#5 3)) := by
  decide +kernel

/-- Group D decode conformance: `MOV` (all 6 forms), `MOVPRFX` (unpred & pred), `SEL`, `INDEX`,
    `UZP1`/`UZP2`, `TRN1`/`TRN2`, `TBL`, `CMPGT`, `CMPLT`, `CMPNE`. -/
theorem sve_decode_groupD_conformance :
    -- MOV (6 forms)
    decode 0x05a03820#32 = some (.sve (.dupGpr .S32 1#5 0#5)) ∧
    decode 0x2578c541#32 = some (.sve (.dupImm .H16 1#5 42#8 false)) ∧
    decode 0x05603862#32 = some (.sve (.dupGpr .H16 3#5 2#5)) ∧
    decode 0x046530a4#32 = some (.sve (.bitBinUnpred .orr 5#5 5#5 4#5)) ∧
    decode 0x05501f66#32 = some (.sve (.cpyImm .H16 true 0#4 6#5 0xfb#8 false)) ∧
    decode 0x0567c507#32 = some (.sve (.selVec .H16 1#4 8#5 7#5 7#5)) ∧
    -- MOVPRFX, SEL, INDEX
    decode 0x0420bc20#32 = some (.sve (.movprfxUnpred 1#5 0#5)) ∧
    decode 0x04902062#32 = some (.sve (.movprfxPred .S32 true 0#3 3#5 2#5)) ∧
    decode 0x0563c440#32 = some (.sve (.selVec .H16 1#4 2#5 3#5 0#5)) ∧
    decode 0x05a6c8a4#32 = some (.sve (.selVec .S32 2#4 5#5 6#5 4#5)) ∧
    decode 0x04e24020#32 = some (.sve (.index .D64 false false 1#5 2#5 0#5)) ∧
    decode 0x04a443a1#32 = some (.sve (.index .S32 false false 0x1d#5 4#5 1#5)) ∧
    -- UZP1/2, TRN1/2, TBL
    decode 0x05626820#32 = some (.sve (.permuteVec .H16 .uzp1 1#5 2#5 0#5)) ∧
    decode 0x05626c20#32 = some (.sve (.permuteVec .H16 .uzp2 1#5 2#5 0#5)) ∧
    decode 0x05a27020#32 = some (.sve (.permuteVec .S32 .trn1 1#5 2#5 0#5)) ∧
    decode 0x05e57083#32 = some (.sve (.permuteVec .D64 .trn1 4#5 5#5 3#5)) ∧
    decode 0x05a27420#32 = some (.sve (.permuteVec .S32 .trn2 1#5 2#5 0#5)) ∧
    decode 0x05e57483#32 = some (.sve (.permuteVec .D64 .trn2 4#5 5#5 3#5)) ∧
    decode 0x05223020#32 = some (.sve (.tbl1 .B8 1#5 2#5 0#5)) ∧
    -- CMPGT, CMPLT, CMPNE
    decode 0x24438450#32 = some (.sve (.intCmpVec .H16 .gt 1#3 2#5 3#5 0#4)) ∧
    decode 0x259d2440#32 = some (.sve (.intCmpImm .S32 .lt 1#3 2#5 0x7d#7 0#4)) ∧
    decode 0x25478450#32 = some (.sve (.intCmpImm .H16 .ne 1#3 2#5 7#7 0#4)) := by
  decide +kernel

/-- Group E decode conformance: SVE2 `SMLALB`/`SMLALT` (indices 0..5 + vec), `SMULLB`/`SMULLT`
    (vec + idx4), `SADDWB`/`SADDWT`, `SABA`, `SQRSHRNB`/`SQRSHRNT`, `SQXTNB`/`SQXTNT`, `SQXTUNB`,
    `BSL`, `EOR3`, `BCAX`. -/
theorem sve_decode_groupE_conformance :
    -- SMLALB (indices 0..5 + vec)
    decode 0x44a28020#32 = some (.sve (.sve2Indexed .S32 .smlalb 1#5 2#5 0#5 0)) ∧
    decode 0x44a28820#32 = some (.sve (.sve2Indexed .S32 .smlalb 1#5 2#5 0#5 1)) ∧
    decode 0x44aa8020#32 = some (.sve (.sve2Indexed .S32 .smlalb 1#5 2#5 0#5 2)) ∧
    decode 0x44aa8820#32 = some (.sve (.sve2Indexed .S32 .smlalb 1#5 2#5 0#5 3)) ∧
    decode 0x44b28020#32 = some (.sve (.sve2Indexed .S32 .smlalb 1#5 2#5 0#5 4)) ∧
    decode 0x44b58883#32 = some (.sve (.sve2Indexed .S32 .smlalb 4#5 5#5 3#5 5)) ∧
    decode 0x448840e6#32 = some (.sve (.sve2WideMla .S32 .smlalb 7#5 8#5 6#5)) ∧
    -- SMLALT (indices 0..5 + vec)
    decode 0x44a28420#32 = some (.sve (.sve2Indexed .S32 .smlalt 1#5 2#5 0#5 0)) ∧
    decode 0x44a28c20#32 = some (.sve (.sve2Indexed .S32 .smlalt 1#5 2#5 0#5 1)) ∧
    decode 0x44aa8420#32 = some (.sve (.sve2Indexed .S32 .smlalt 1#5 2#5 0#5 2)) ∧
    decode 0x44aa8c20#32 = some (.sve (.sve2Indexed .S32 .smlalt 1#5 2#5 0#5 3)) ∧
    decode 0x44b28420#32 = some (.sve (.sve2Indexed .S32 .smlalt 1#5 2#5 0#5 4)) ∧
    decode 0x44b58c83#32 = some (.sve (.sve2Indexed .S32 .smlalt 4#5 5#5 3#5 5)) ∧
    decode 0x448844e6#32 = some (.sve (.sve2WideMla .S32 .smlalt 7#5 8#5 6#5)) ∧
    -- SMULLB / SMULLT, SADDWB / SADDWT, SABA
    decode 0x45827020#32 = some (.sve (.sve2WideBin .S32 .smullb 1#5 2#5 0#5)) ∧
    decode 0x44b5c083#32 = some (.sve (.sve2Indexed .S32 .smullb 4#5 5#5 3#5 4)) ∧
    decode 0x45827420#32 = some (.sve (.sve2WideBin .S32 .smullt 1#5 2#5 0#5)) ∧
    decode 0x44b5c483#32 = some (.sve (.sve2Indexed .S32 .smullt 4#5 5#5 3#5 4)) ∧
    decode 0x45824020#32 = some (.sve (.sve2WideBin .S32 .saddwb 1#5 2#5 0#5)) ∧
    decode 0x45824420#32 = some (.sve (.sve2WideBin .S32 .saddwt 1#5 2#5 0#5)) ∧
    decode 0x4542f820#32 = some (.sve (.sve2WideMla .H16 .saba 1#5 2#5 0#5)) ∧
    -- SQRSHRNB/T, SQXTNB/T, SQXTUNB, BSL, EOR3, BCAX
    decode 0x453a2820#32 = some (.sve (.sve2ShiftNarrow .H16 .sqrshrnb 1#5 0#5 6)) ∧
    decode 0x453a2c20#32 = some (.sve (.sve2ShiftNarrow .H16 .sqrshrnt 1#5 0#5 6)) ∧
    decode 0x45304020#32 = some (.sve (.sve2ExtractNarrow .S32 .sqxtnb 1#5 0#5)) ∧
    decode 0x45304420#32 = some (.sve (.sve2ExtractNarrow .S32 .sqxtnt 1#5 0#5)) ∧
    decode 0x45285020#32 = some (.sve (.sve2ExtractNarrow .H16 .sqxtunb 1#5 0#5)) ∧
    decode 0x04213c40#32 = some (.sve (.sve2BitTernary .bsl  2#5 1#5 0#5)) ∧
    decode 0x04213840#32 = some (.sve (.sve2BitTernary .eor3 2#5 1#5 0#5)) ∧
    decode 0x04613840#32 = some (.sve (.sve2BitTernary .bcax 2#5 1#5 0#5)) := by
  decide +kernel

/-- Group F decode conformance: SVE floating-point `FADD`, `FMUL`, `FMLA`, `FMAD`, `FMIN`, `FMAX`,
    `FCVT` (`S→D` & `D→S`), `SCVTF`, `FCVTZS`, `FCMEQ`, and `FADDV`. -/
theorem sve_decode_groupF_conformance :
    decode 0x65820020#32 = some (.sve (.fpBinUnpred .S32 .fadd 1#5 2#5 0#5)) ∧
    decode 0x65820820#32 = some (.sve (.fpBinUnpred .S32 .fmul 1#5 2#5 0#5)) ∧
    decode 0x65a20020#32 = some (.sve (.fpMlaPred .S32 .fmla 0#3 1#5 2#5 0#5)) ∧
    decode 0x65a28020#32 = some (.sve (.fpMlaPred .S32 .fmad 0#3 2#5 1#5 0#5)) ∧
    decode 0x65878020#32 = some (.sve (.fpBinPred .S32 .fmin 0#3 1#5 0#5)) ∧
    decode 0x65868020#32 = some (.sve (.fpBinPred .S32 .fmax 0#3 1#5 0#5)) ∧
    decode 0x65cba020#32 = some (.sve (.fpUnaryPred .D64 (.fcvt .S32 .D64) 0#3 1#5 0#5)) ∧
    decode 0x65caa020#32 = some (.sve (.fpUnaryPred .D64 (.fcvt .D64 .S32) 0#3 1#5 0#5)) ∧
    decode 0x6594a020#32 = some (.sve (.fpUnaryPred .S32 (.intToFp false .S32 .S32) 0#3 1#5 0#5)) ∧
    decode 0x659ca020#32 = some (.sve (.fpUnaryPred .S32 (.fpToInt false .S32 .S32) 0#3 1#5 0#5)) ∧
    decode 0x65836440#32 = some (.sve (.fpCmpVec .S32 .eq 1#3 2#5 3#5 0#4)) ∧
    decode 0x65802020#32 = some (.sve (.fpReduce .S32 .faddv 0#3 1#5 0#5)) := by
  decide +kernel

/-! ## Section 2: Reserved / Unallocated Encoding Rejection -/

/-- Architecturally reserved / unallocated SVE and SVE2 encodings must decode to `none`:
    invalid `size == 00` FP and widening/mul-long, `tsize == 0` shifts and narrowings, `Rm == 31`
    scalar+scalar `LD1`/`ST1`/`LD2`/`ST2`, `msz == B8 && scaled` gather/scatter, invalid `ST1H`
    with `size == 00`, non-zero `size` on unpredicated `MOVPRFX`, and invalid `AND` bitmask. -/
theorem sve_decode_reserved_rejection_conformance :
    -- Invalid size == 00 FP
    decode 0x65020020#32 = none ∧
    decode 0x65220020#32 = none ∧
    decode 0x65036440#32 = none ∧
    decode 0x65002020#32 = none ∧
    -- Invalid size == 00 widening / mul-long / extract-narrow
    decode 0x45027020#32 = none ∧
    decode 0x440840e6#32 = none ∧
    decode 0x45024020#32 = none ∧
    decode 0x45204020#32 = none ∧
    -- Invalid tsize == 0 shifts / shift-narrow
    decode 0x04259c20#32 = none ∧
    decode 0x040c8060#32 = none ∧
    decode 0x45222820#32 = none ∧
    -- Invalid Rm == 31 scalar+scalar LD1 / ST1 / LD2 / ST2
    decode 0xa55f4462#32 = none ∧
    decode 0xe55f4462#32 = none ∧
    decode 0xa4bfc020#32 = none ∧
    decode 0xe53f6020#32 = none ∧
    -- Invalid msz == B8 && scaled gather (zt = z16) / scatter
    decode 0x84254c90#32 = none ∧
    decode 0xe4248462#32 = none ∧
    -- Invalid ST1H size == 00 (msz = H16 > es = B8), MOVPRFX size != 00, bad bitmask imm13
    decode 0xe480e441#32 = none ∧
    decode 0x0460bc20#32 = none ∧
    decode 0x058007e0#32 = none := by
  decide +kernel

/-! ## Section 3: Multi-VL Architectural State & `V`/`Z` Aliasing Conformance -/

def checkVlScaling (vl : BitVec 4) : List (BitVec 64) :=
  let s0 := { (mkSve vl).writeReg64 (.gpr 10#5) 100#64 with sp := 0x1000#64 }
  [ (execInstPure (.sve (.rdvl 0#5 3#6)) s0).readReg64 (.gpr 0#5),
    (execInstPure (.sve (.addvl 0#5 31#5 2#6)) s0).readReg64 (.gpr 0#5),
    (execInstPure (.sve (.addpl 0#5 31#5 3#6)) s0).readReg64 (.gpr 0#5),
    (execInstPure (.sve (.cntElem .B8  0#5 31#5 0#4)) s0).readReg64 (.gpr 0#5),
    (execInstPure (.sve (.cntElem .H16 0#5 31#5 0#4)) s0).readReg64 (.gpr 0#5),
    (execInstPure (.sve (.cntElem .S32 0#5 31#5 0#4)) s0).readReg64 (.gpr 0#5),
    (execInstPure (.sve (.cntElem .D64 0#5 31#5 0#4)) s0).readReg64 (.gpr 0#5),
    (execInstPure (.sve (.incDecScalar .B8  .wrap false false 10#5 31#5 0#4)) s0).readReg64 (.gpr 10#5),
    (execInstPure (.sve (.incDecScalar .H16 .wrap false false 10#5 31#5 0#4)) s0).readReg64 (.gpr 10#5),
    (execInstPure (.sve (.incDecScalar .S32 .wrap false false 10#5 31#5 0#4)) s0).readReg64 (.gpr 10#5),
    (execInstPure (.sve (.incDecScalar .D64 .wrap false false 10#5 31#5 0#4)) s0).readReg64 (.gpr 10#5) ]

/-- Architectural `V`/`Z` aliasing and linear `VL` scaling across `VL = 128` (`vlLen = 0#4`),
    `VL = 256` (`vlLen = 1#4`), and `VL = 512` (`vlLen = 3#4`):
    - `Z[d][127:0]` shares exact storage with `V[d]`.
    - `writeVReg128` and scalar/NEON `execInstPure` writes zero `Z[d][VL-1:128]` at `VL = 256`
      and `VL = 512`.
    - `RDVL`, `ADDVL`, `ADDPL`, `CNTB/H/W/D`, and `INCB/H/W/D` scale linearly with `VL`. -/
theorem sve_multivl_aliasing_conformance :
    let zVal512 : BitVec 2048 :=
      packZ 64 [0x0123456789abcdef#64, 0xfedcba9876543210#64,
                0x1111222233334444#64, 0x5555666677778888#64,
                0x9999aaaabbbbcccc#64, 0xddddeeeeffff0001#64,
                0x2468ace013579bdf#64, 0xdeadbeefcafebabe#64]
    let s128 := (mkSve 0#4).writeZReg 2#5 zVal512
    let s256 := (mkSve 1#4).writeZReg 2#5 zVal512
    let s512 := (mkSve 3#4).writeZReg 2#5 zVal512
    let vLow : BitVec 128 := 0xfedcba9876543210_0123456789abcdef#128
    -- NEON/FP writeVReg128 zeros Z[2][VL-1:128]
    let s256V := s256.writeVReg128 2#5 0x00000000_00000000_aaaaaaaa_bbbbbbbb#128
    let s512V := s512.writeVReg128 2#5 0x00000000_00000000_cccccccc_dddddddd#128
    -- Real scalar FP FCVT S2, H2 via execInstPure also zeros Z[2][255:128]
    let s256Fp := execInstPure (.fpDataProc1 0b11#2 0b000100#6 2#5 2#5)
      ((mkSve 1#4).writeZReg 2#5 (packZ 64 [0x0000000000003c00#64, 0#64, 0xffffffffffffffff#64, 0xdeadbeefcafebabe#64]))
    -- V/Z sharing and active-VL masking
    s128.readVReg128 2#5 = vLow ∧ (s128.readZReg 2#5 >>> 128) = 0#2048 ∧
    s256.readVReg128 2#5 = vLow ∧
    zLanes s256 2#5 64 4 = [0x0123456789abcdef#64, 0xfedcba9876543210#64,
                            0x1111222233334444#64, 0x5555666677778888#64] ∧
    (s256.readZReg 2#5 >>> 256) = 0#2048 ∧
    s512.readVReg128 2#5 = vLow ∧
    Sve.getZElem (s512.readZReg 2#5) 7 64 = 0xdeadbeefcafebabe#64 ∧
    (s512.readZReg 2#5 >>> 512) = 0#2048 ∧
    -- Upper-bit zeroing on writeVReg128 & FP execInstPure
    s256V.readVReg128 2#5 = 0x00000000_00000000_aaaaaaaa_bbbbbbbb#128 ∧
    (s256V.readZReg 2#5 >>> 128) = 0#2048 ∧
    s512V.readVReg128 2#5 = 0x00000000_00000000_cccccccc_dddddddd#128 ∧
    (s512V.readZReg 2#5 >>> 128) = 0#2048 ∧
    s256Fp.readVReg128 2#5 = 0x00000000_00000000_00000000_3f800000#128 ∧
    (s256Fp.readZReg 2#5 >>> 128) = 0#2048 ∧
    -- Linear scaling at VL=128 (16B), VL=256 (32B), VL=512 (64B)
    checkVlScaling 0#4 = [48#64,  0x1020#64, 0x1006#64, 16#64, 8#64,  4#64,  2#64, 116#64, 108#64, 104#64, 102#64] ∧
    checkVlScaling 1#4 = [96#64,  0x1040#64, 0x100c#64, 32#64, 16#64, 8#64,  4#64, 132#64, 116#64, 108#64, 104#64] ∧
    checkVlScaling 3#4 = [192#64, 0x1080#64, 0x1018#64, 64#64, 32#64, 16#64, 8#64, 164#64, 132#64, 116#64, 108#64] := by
  decide +kernel

/-! ## Section 4: Group A Execution Conformance (`VL = 128` & `VL = 256`) -/

def runGroupA (vl : BitVec 4) : List (BitVec 256) × List AsmCore.PState :=
  let s0 := mkSve vl
  let pVl2  := (execInstPure (.sve (.ptrue .S32 false 2#5  0#4)) s0).readPReg 0#4
  let pVl4  := (execInstPure (.sve (.ptrue .S32 false 4#5  0#4)) s0).readPReg 0#4
  let pVl8  := (execInstPure (.sve (.ptrue .H16 false 8#5  0#4)) s0).readPReg 0#4
  let pVl16 := (execInstPure (.sve (.ptrue .B8  false 9#5  0#4)) s0).readPReg 0#4
  let pAll  := (execInstPure (.sve (.ptrue .H16 false 31#5 0#4)) s0).readPReg 0#4
  -- PTRUES sets PSTATE via PredTest(result, result, esize):
  -- vl2 is non-empty at both VL=128 & VL=256 (N=1, Z=0, C=0, V=0);
  -- vl8 is empty at VL=128 (4 lanes < 8 -> N=0, Z=1, C=1, V=0) and full at VL=256 (N=1, Z=0, C=0, V=0).
  let sPtrues2 := execInstPure (.sve (.ptrue .S32 true 2#5 0#4)) s0
  let sPtrues8 := execInstPure (.sve (.ptrue .S32 true 8#5 0#4)) s0
  -- WHILELT p0.s, x1 (=0), x2 (=6): activates 4 lanes at VL=128, 6 lanes at VL=256
  let sWlt := execInstPure (.sve (.whileCmp .S32 .lt true 1#5 2#5 0#4))
    ((s0.writeReg64 (.gpr 1#5) 0#64).writeReg64 (.gpr 2#5) 6#64)
  -- WHILELO p0.h, x1 (=0), x2 (=3): activates 3 lanes (0,1,2)
  let sWlo := execInstPure (.sve (.whileCmp .H16 .lo true 1#5 2#5 0#4))
    ((s0.writeReg64 (.gpr 1#5) 0#64).writeReg64 (.gpr 2#5) 3#64)
  -- WHILEGT p0.s, x1 (=2), x2 (=0): descending from top lane (lanes 3,2 at VL=128; lanes 7,6 at VL=256)
  let sWgt := execInstPure (.sve (.whileCmp .S32 .gt true 1#5 2#5 0#4))
    ((s0.writeReg64 (.gpr 1#5) 2#64).writeReg64 (.gpr 2#5) 0#64)
  -- PTEST with first=false, last=true -> N=false, Z=false, C=false, V=false
  let sPt := execInstPure (.sve (.ptest 0#4 1#4))
    ((s0.writePReg 0#4 0x0005#256).writePReg 1#4 0x0004#256)
  -- NOT p0.b, p1/z, p2.b
  let sNot := execInstPure (.sve (.predLogic .eor false true 1#4 2#4 1#4 0#4))
    ((s0.writePReg 1#4 0x00ff00ff#256).writePReg 2#4 0x00f0000f#256)
  -- SETFFR -> RDFFR (unpred) -> WRFFR -> RDFFR (pred)
  let sFfr1 := execInstPure (.sve .setffr) s0
  let sFfr2 := execInstPure (.sve (.rdffr none false 3#4)) sFfr1
  let sFfr3 := execInstPure (.sve (.wrffr 2#4)) (sFfr2.writePReg 2#4 0x12345678#256)
  let sFfr4 := execInstPure (.sve (.rdffr (some 0#4) false 4#4)) (sFfr3.writePReg 0#4 0x0f0f0f0f#256)
  ( [pVl2, pVl4, pVl8, pVl16, pAll,
     sPtrues2.readPReg 0#4, sPtrues8.readPReg 0#4, sWlt.readPReg 0#4, sWlo.readPReg 0#4, sWgt.readPReg 0#4,
     sNot.readPReg 0#4, sFfr2.readPReg 3#4, sFfr3.readFfr, sFfr4.readPReg 4#4],
    [sPtrues2.pstate, sPtrues8.pstate, sWlt.pstate, sWlo.pstate, sWgt.pstate, sPt.pstate] )

/-- Group A execution semantics at both `VL = 128` and `VL = 256`: `PTRUE`/`PTRUES`
    (`vl2`/`vl4`/`vl8`/`vl16`/`all`), `WHILELT`/`WHILELO`/`WHILEGT` + NZCV flags, `PTEST`,
    `NOT` (`EOR` pred), and `SETFFR`/`WRFFR`/`RDFFR`. -/
theorem sve_exec_groupA_conformance :
    runGroupA 0#4 = (
      [0x0011#256, 0x1111#256, 0x5555#256, 0xffff#256, 0x5555#256,
       0x0011#256, 0x0000#256, 0x1111#256, 0x0015#256, 0x1100#256,
       0x00f0#256, 0xffff#256, 0x5678#256, 0x0608#256],
      [{ n := true,  z := false, c := false, v := false },
       { n := false, z := true,  c := true,  v := false },
       { n := true,  z := false, c := false, v := false },
       { n := true,  z := false, c := true,  v := false },
       { n := false, z := false, c := false, v := false },
       { n := false, z := false, c := false, v := false }] ) ∧
    runGroupA 1#4 = (
      [0x00000011#256, 0x00001111#256, 0x00005555#256, 0x0000ffff#256, 0x55555555#256,
       0x00000011#256, 0x11111111#256, 0x00111111#256, 0x00000015#256, 0x11000000#256,
       0x000f00f0#256, 0xffffffff#256, 0x12345678#256, 0x02040608#256],
      [{ n := true,  z := false, c := false, v := false },
       { n := true,  z := false, c := false, v := false },
       { n := true,  z := false, c := true,  v := false },
       { n := true,  z := false, c := true,  v := false },
       { n := false, z := false, c := false, v := false },
       { n := false, z := false, c := false, v := false }] ) := by
  decide +kernel

/-! ## Section 5: Group B Memory Execution Conformance (`VL = 128` & `VL = 256`) -/

def runGroupBContig (vl : BitVec 4) :
    List Bool × List (List (BitVec 32)) × List (BitVec 32) :=
  let base : BitVec 64 := 0x10000#64
  let initMem := mkRwMem base 128 fun off => BitVec.ofNat 8 (0x80 + off)
  let s0 := ((mkSve vl).setMem initMem).writeReg64 (.gpr 1#5) base
  -- STR Z + LDR Z round-trip at offset +1*VL
  let zPat := packZ 64 [0x1122334455667788#64, 0x99aabbccddeeff00#64,
                        0x0102030405060708#64, 0xf1f2f3f4f5f6f7f8#64]
  let sStrZ := execInstPure (.sve (.strZ 0#5 1#5 1#9)) (s0.writeZReg 0#5 zPat)
  let sLdrZ := execInstPure (.sve (.ldrZ 2#5 1#5 1#9)) sStrZ
  -- STR P + LDR P round-trip at offset +2*PL
  let sStrP := execInstPure (.sve (.strP 3#4 1#5 2#9)) (s0.writePReg 3#4 0xa55a3c96#256)
  let sLdrP := execInstPure (.sve (.ldrP 4#4 1#5 2#9)) sStrP
  -- All-true S32/H16 predicates
  let pAllS := (execInstPure (.sve (.ptrue .S32 false 31#5 0#4)) s0).readPReg 0#4
  let pAllH := (execInstPure (.sve (.ptrue .H16 false 31#5 0#4)) s0).readPReg 0#4
  let sPredS := s0.writePReg 0#4 pAllS
  let sPredH := s0.writePReg 0#4 pAllH
  -- LD1B/LD1SB/LD1H/LD1SH/LD1W/LD1RSH
  let sLd1b   := execInstPure (.sve (.ld1Imm .normal .S32 .B8  false 0#3 1#5 5#5 0#4)) sPredS
  let sLd1sb  := execInstPure (.sve (.ld1Imm .normal .S32 .B8  true  0#3 1#5 5#5 0#4)) sPredS
  let sLd1h   := execInstPure (.sve (.ld1Imm .normal .H16 .H16 false 0#3 1#5 5#5 0#4)) sPredH
  let sLd1sh  := execInstPure (.sve (.ld1Imm .normal .S32 .H16 true  0#3 1#5 5#5 0#4)) sPredS
  let sLd1w   := execInstPure (.sve (.ld1Imm .normal .S32 .S32 false 0#3 1#5 5#5 0#4)) sPredS
  let sLd1rsh := execInstPure (.sve (.ld1r .S32 .H16 true 0#3 1#5 5#5 1#6)) sPredS
  -- ST1B / ST1H / ST1W
  let sSt1b := execInstPure (.sve (.st1Imm false .S32 .B8 0#3 1#5 6#5 0#4))
    (sPredS.writeZReg 6#5 (packZ 32 [0x11#32, 0x22#32, 0x33#32, 0x44#32, 0x55#32, 0x66#32, 0x77#32, 0x88#32]))
  let sSt1h := execInstPure (.sve (.st1Imm false .S32 .H16 0#3 1#5 6#5 0#4))
    (sPredS.writeZReg 6#5 (packZ 32 [0x1234#32, 0x5678#32, 0x9abc#32, 0xdef0#32,
                                     0x1111#32, 0x2222#32, 0x3333#32, 0x4444#32]))
  let sSt1w := execInstPure (.sve (.st1Imm false .S32 .S32 0#3 1#5 6#5 0#4))
    (sPredS.writeZReg 6#5 (packZ 32 [0x01020304#32, 0x05060708#32, 0x090a0b0c#32, 0x0d0e0f10#32,
                                     0x11121314#32, 0x15161718#32, 0x191a1b1c#32, 0x1d1e1f20#32]))
  ( [sLdrZ.readZReg 2#5 == (s0.writeZReg 0#5 zPat).readZReg 0#5,
     sLdrP.readPReg 4#4 == sStrP.readPReg 3#4],
    [zLanes sLd1b   5#5 32 8,
     zLanes sLd1sb  5#5 32 8,
     zLanes sLd1sh  5#5 32 8,
     zLanes sLd1w   5#5 32 8,
     zLanes sLd1rsh 5#5 32 8],
    [(Sve.getZElem (sLd1h.readZReg 5#5) 0 16).zeroExtend 32,
     (Sve.getZElem (sLd1h.readZReg 5#5) 8 16).zeroExtend 32,
     (sSt1b.mem.read8 (base + 3#64)).zeroExtend 32,
     (sSt1b.mem.read8 (base + 7#64)).zeroExtend 32,
     (sSt1h.mem.read16 (base + 6#64)).zeroExtend 32,
     (sSt1h.mem.read16 (base + 14#64)).zeroExtend 32,
     sSt1w.mem.read32 (base + 12#64),
     sSt1w.mem.read32 (base + 28#64)] )

/-- Group B contiguous memory execution at `VL = 128` and `VL = 256`: `LDR`/`STR` (Z & P),
    `LD1B`/`LD1H`/`LD1W`/`LD1SB`/`LD1SH`, `LD1RSH`, and `ST1B`/`ST1H`/`ST1W`. -/
theorem sve_exec_groupB_contiguous_conformance :
    runGroupBContig 0#4 = (
      [true, true],
      [ [0x80#32, 0x81#32, 0x82#32, 0x83#32, 0#32, 0#32, 0#32, 0#32],
        [0xffffff80#32, 0xffffff81#32, 0xffffff82#32, 0xffffff83#32, 0#32, 0#32, 0#32, 0#32],
        [0xffff8180#32, 0xffff8382#32, 0xffff8584#32, 0xffff8786#32, 0#32, 0#32, 0#32, 0#32],
        [0x83828180#32, 0x87868584#32, 0x8b8a8988#32, 0x8f8e8d8c#32, 0#32, 0#32, 0#32, 0#32],
        [0xffff8382#32, 0xffff8382#32, 0xffff8382#32, 0xffff8382#32, 0#32, 0#32, 0#32, 0#32] ],
      [0x8180#32, 0#32, 0x44#32, 0x87#32, 0xdef0#32, 0x8f8e#32, 0x0d0e0f10#32, 0x9f9e9d9c#32] ) ∧
    runGroupBContig 1#4 = (
      [true, true],
      [ [0x80#32, 0x81#32, 0x82#32, 0x83#32, 0x84#32, 0x85#32, 0x86#32, 0x87#32],
        [0xffffff80#32, 0xffffff81#32, 0xffffff82#32, 0xffffff83#32,
         0xffffff84#32, 0xffffff85#32, 0xffffff86#32, 0xffffff87#32],
        [0xffff8180#32, 0xffff8382#32, 0xffff8584#32, 0xffff8786#32,
         0xffff8988#32, 0xffff8b8a#32, 0xffff8d8c#32, 0xffff8f8e#32],
        [0x83828180#32, 0x87868584#32, 0x8b8a8988#32, 0x8f8e8d8c#32,
         0x93929190#32, 0x97969594#32, 0x9b9a9998#32, 0x9f9e9d9c#32],
        [0xffff8382#32, 0xffff8382#32, 0xffff8382#32, 0xffff8382#32,
         0xffff8382#32, 0xffff8382#32, 0xffff8382#32, 0xffff8382#32] ],
      [0x8180#32, 0x9190#32, 0x44#32, 0x88#32, 0xdef0#32, 0x4444#32, 0x0d0e0f10#32, 0x1d1e1f20#32] ) := by
  decide +kernel

def runGroupBStruct (vl : BitVec 4) :
    List (BitVec 32) × List (BitVec 64) × List Bool :=
  let base : BitVec 64 := 0x20000#64
  let memFull := mkRwMem base 256 fun off => BitVec.ofNat 8 (off + 1)
  let memShort := mkRwMem base 8 fun off => BitVec.ofNat 8 (0x10 + off)
  let s0 := ((mkSve vl).setMem memFull).writeReg64 (.gpr 1#5) base
  let pAllH := (execInstPure (.sve (.ptrue .H16 false 31#5 0#4)) s0).readPReg 0#4
  let pAllS := (execInstPure (.sve (.ptrue .S32 false 31#5 0#4)) s0).readPReg 0#4
  let pAllD := (execInstPure (.sve (.ptrue .D64 false 31#5 0#4)) s0).readPReg 0#4
  -- LD2H & LD2W
  let sLd2h := execInstPure (.sve (.ldNImm 2 .H16 0#3 1#5 0#5 0#4)) (s0.writePReg 0#4 pAllH)
  let sLd2w := execInstPure (.sve (.ldNImm 2 .S32 0#3 1#5 0#5 0#4)) (s0.writePReg 0#4 pAllS)
  -- ST2W, ST3H, ST4H
  let sSt2w := execInstPure (.sve (.stNImm 2 .S32 0#3 1#5 0#5 0#4))
    (((s0.writePReg 0#4 pAllS)
      |>.writeZReg 0#5 (packZ 32 [0x11#32, 0x22#32, 0x33#32, 0x44#32, 0x55#32, 0x66#32, 0x77#32, 0x88#32]))
      |>.writeZReg 1#5 (packZ 32 [0xa1#32, 0xa2#32, 0xa3#32, 0xa4#32, 0xa5#32, 0xa6#32, 0xa7#32, 0xa8#32]))
  let sSt3h := execInstPure (.sve (.stNImm 3 .H16 0#3 1#5 0#5 0#4))
    ((((s0.writePReg 0#4 pAllH)
      |>.writeZReg 0#5 (packZ 16 [1#16, 2#16, 3#16, 4#16, 5#16, 6#16, 7#16, 8#16, 9#16]))
      |>.writeZReg 1#5 (packZ 16 [11#16, 12#16, 13#16, 14#16, 15#16, 16#16, 17#16, 18#16, 19#16]))
      |>.writeZReg 2#5 (packZ 16 [21#16, 22#16, 23#16, 24#16, 25#16, 26#16, 27#16, 28#16, 29#16]))
  let sSt4h := execInstPure (.sve (.stNImm 4 .H16 0#3 1#5 0#5 0#4))
    (((((s0.writePReg 0#4 pAllH)
      |>.writeZReg 0#5 (packZ 16 [101#16, 102#16]))
      |>.writeZReg 1#5 (packZ 16 [201#16, 202#16]))
      |>.writeZReg 2#5 (packZ 16 [301#16, 302#16]))
      |>.writeZReg 3#5 (packZ 16 [401#16, 402#16]))
  -- LDFF1W/LDNF1W and first-fault gathers fail closed with "unmodeled nondeterministic SVE load"
  let sFfBase := execInstPure (.sve .setffr) (((mkSve vl).setMem memShort).writeReg64 (.gpr 1#5) base |>.writePReg 0#4 pAllS)
  let sLdffImm := execInstPure (.sve (.ld1Imm .firstFault .S32 .S32 false 0#3 1#5 4#5 0#4)) sFfBase
  let sLdffReg := execInstPure (.sve (.ld1Reg .firstFault .S32 .S32 false 0#3 1#5 31#5 4#5)) sFfBase
  let sLdnfImm := execInstPure (.sve (.ld1Imm .nonFault .S32 .S32 false 0#3 1#5 4#5 0#4)) sFfBase
  let sGathFfSV := execInstPure (.sve (.ld1GatherScalarVec false .B8 false true false false false 0#3 1#5 5#5 6#5)) s0
  let sGathFfVI := execInstPure (.sve (.ld1GatherVecImm true .H16 false true 0#3 5#5 6#5 2#5)) s0
  -- Gather LD1B {z.s}, p/z, [x1, z5.s, uxtw] and [x1+16, z5.s, sxtw]
  let sGathUxtw := execInstPure (.sve (.ld1GatherScalarVec false .B8 false false false false false 0#3 1#5 5#5 6#5))
    ((s0.writePReg 0#4 pAllS).writeZReg 5#5 (packZ 32 [0#32, 3#32, 10#32, 20#32, 30#32, 40#32, 50#32, 60#32]))
  let sGathSxtw := execInstPure (.sve (.ld1GatherScalarVec false .B8 false false false true false 0#3 1#5 5#5 6#5))
    (((s0.writeReg64 (.gpr 1#5) (base + 16#64)).writePReg 0#4 pAllS)
      |>.writeZReg 5#5 (packZ 32 [0xffffffff#32, 0xfffffffc#32, 2#32, 4#32, 0xfffffff0#32, 1#32, 3#32, 5#32]))
  -- Gather LD1H {z.d}, p/z, [z5.d, #4] (imm5 = 2 -> offset 2*2 = 4)
  let sGathH := execInstPure (.sve (.ld1GatherVecImm true .H16 false false 0#3 5#5 6#5 2#5))
    ((s0.writePReg 0#4 pAllD).writeZReg 5#5 (packZ 64 [base, base + 10#64, base + 20#64, base + 30#64]))
  -- Scatter ST1W {z6.s}, p, [x1, z5.s, uxtw #2]
  let sScat := execInstPure (.sve (.st1ScatterScalarVec false .S32 true false false 0#3 1#5 5#5 6#5))
    (((s0.writePReg 0#4 pAllS)
      |>.writeZReg 5#5 (packZ 32 [0#32, 2#32, 5#32, 7#32, 9#32, 11#32, 13#32, 15#32]))
      |>.writeZReg 6#5 (packZ 32 [0x101#32, 0x202#32, 0x303#32, 0x404#32, 0x505#32, 0x606#32, 0x707#32, 0x808#32]))
  ( [ (Sve.getZElem (sLd2h.readZReg 0#5) 0 16).zeroExtend 32,
      (Sve.getZElem (sLd2h.readZReg 1#5) 0 16).zeroExtend 32,
      Sve.getZElem (sLd2w.readZReg 0#5) 0 32,
      Sve.getZElem (sLd2w.readZReg 1#5) 0 32,
      Sve.getZElem (sLd2w.readZReg 0#5) 4 32,
      Sve.getZElem (sLd2w.readZReg 1#5) 4 32,
      sSt2w.mem.read32 base,
      sSt2w.mem.read32 (base + 4#64),
      sSt2w.mem.read32 (base + 32#64),
      (sSt3h.mem.read16 base).zeroExtend 32,
      (sSt3h.mem.read16 (base + 2#64)).zeroExtend 32,
      (sSt3h.mem.read16 (base + 4#64)).zeroExtend 32,
      (sSt3h.mem.read16 (base + 48#64)).zeroExtend 32,
      (sSt4h.mem.read16 base).zeroExtend 32,
      (sSt4h.mem.read16 (base + 6#64)).zeroExtend 32,
      Sve.getZElem (sGathUxtw.readZReg 6#5) 2 32,
      Sve.getZElem (sGathUxtw.readZReg 6#5) 4 32,
      Sve.getZElem (sGathSxtw.readZReg 6#5) 0 32,
      Sve.getZElem (sGathSxtw.readZReg 6#5) 4 32,
      sScat.mem.read32 base,
      sScat.mem.read32 (base + 28#64),
      sScat.mem.read32 (base + 60#64) ],
    zLanes sGathH 6#5 64 4,
    [ sLdffImm.status == .Exception "unmodeled nondeterministic SVE load",
      sLdffReg.status == .Exception "unmodeled nondeterministic SVE load",
      sLdnfImm.status == .Exception "unmodeled nondeterministic SVE load",
      sGathFfSV.status == .Exception "unmodeled nondeterministic SVE load",
      sGathFfVI.status == .Exception "unmodeled nondeterministic SVE load" ] )

/-- Group B structured, fail-closed first-fault/non-fault, gather, and scatter memory execution at
    `VL = 128` and `VL = 256`: `LD2H`/`LD2W`/`ST2W`/`ST3H`/`ST4H`, fail-closed `LDFF1`/`LDNF1` and
    first-fault gathers, gather `LD1B [r, z.s, uxtw/sxtw]` & `LD1H [z.d, #imm]`, and scatter
    `ST1W [r, z.s, uxtw #2]`. -/
theorem sve_exec_groupB_struct_gather_scatter_conformance :
    runGroupBStruct 0#4 = (
      [0x0201#32, 0x0403#32, 0x04030201#32, 0x08070605#32, 0#32, 0#32,
       0x11#32, 0xa1#32, 0x24232221#32,
       1#32, 11#32, 21#32, 0x3231#32, 101#32, 401#32,
       11#32, 0#32, 16#32, 0#32,
       0x101#32, 0x404#32, 0x403f3e3d#32],
      [0x0605#64, 0x100f#64, 0#64, 0#64],
      [true, true, true, true, true] ) ∧
    runGroupBStruct 1#4 = (
      [0x0201#32, 0x0403#32, 0x04030201#32, 0x08070605#32, 0x24232221#32, 0x28272625#32,
       0x11#32, 0xa1#32, 0x55#32,
       1#32, 11#32, 21#32, 9#32, 101#32, 401#32,
       11#32, 31#32, 16#32, 1#32,
       0x101#32, 0x404#32, 0x808#32],
      [0x0605#64, 0x100f#64, 0x1a19#64, 0x2423#64],
      [true, true, true, true, true] ) := by
  decide +kernel

/-! ## Section 6: Groups C–E Execution Conformance (`VL = 128` & `VL = 256`) -/

def runGroupCAlu (vl : BitVec 4) : List (BitVec 32) × List (BitVec 64) :=
  let zA := packZ 32 [10#32, 0xfffffffc#32, 20#32, 0xfffffffe#32, 30#32, 0xfffffff6#32, 40#32, 5#32]
  let zB := packZ 32 [3#32,  7#32,          5#32,  0xfffffffd#32, 2#32,  4#32,          9#32,  6#32]
  let zC := packZ 32 [100#32, 200#32, 300#32, 400#32, 500#32, 600#32, 700#32, 800#32]
  let zH1 := packZ 16 [1#16, 2#16, 3#16, 4#16, 5#16, 0xffff#16, 2#16, 1#16,
                       2#16, 2#16, 2#16, 2#16, 1#16, 0#16, 0#16, 0#16]
  let zH2 := packZ 16 [2#16, 3#16, 4#16, 5#16, 10#16, 20#16, 30#16, 40#16,
                       3#16, 3#16, 3#16, 3#16, 7#16, 8#16, 9#16, 10#16]
  let s0 := (((mkSve vl).writeZReg 1#5 zA).writeZReg 2#5 zB).writeZReg 0#5 zC
  let pAlt : BitVec 256 := 0x01010101#256 -- lanes 0,2,4,6 active for S32
  let sP := s0.writePReg 0#4 pAlt
  let sAdd  := execInstPure (.sve (.intBinUnpred .S32 .add 1#5 2#5 3#5)) s0
  let sSub  := execInstPure (.sve (.intBinUnpred .S32 .sub 1#5 2#5 3#5)) s0
  let sMul  := execInstPure (.sve (.sve2MulUnpred .S32 .mul 1#5 2#5 3#5)) s0
  let sMlaP := execInstPure (.sve (.intMlaPred .S32 .mla 0#3 1#5 2#5 0#5)) sP
  let sMlaI := execInstPure (.sve (.sve2Indexed .S32 .mla 1#5 2#5 0#5 1)) s0
  let sMad  := execInstPure (.sve (.intMlaPred .S32 .mad 0#3 2#5 1#5 0#5)) sP
  let sDot0 := (((mkSve vl).writeZReg 0#5 (packZ 64 [10#64, 20#64, 30#64, 40#64]))
    |>.writeZReg 1#5 zH1).writeZReg 2#5 zH2
  let sDotV := execInstPure (.sve (.intDotVec true false 1#5 2#5 0#5)) sDot0
  let sDotI := execInstPure (.sve (.intDotIdx true false 1#5 2#5 0#5 1)) sDot0
  let sSmax := execInstPure (.sve (.intBinPred .S32 .smax 0#3 2#5 1#5)) sP
  let sSmin := execInstPure (.sve (.intBinPred .S32 .smin 0#3 2#5 1#5)) sP
  let sUmin := execInstPure (.sve (.intBinImm .S32 .umin 1#5 15#8 false)) s0
  let sSabd := execInstPure (.sve (.intBinPred .S32 .sabd 0#3 2#5 1#5)) sP
  let sUrh  := execInstPure (.sve (.intBinPred .S32 .urhadd 0#3 2#5 1#5)) sP
  let sAbs  := execInstPure (.sve (.intUnaryPred .S32 .abs false 0#3 1#5 0#5)) (s0.writePReg 0#4 0x11111111#256)
  let sNeg  := execInstPure (.sve (.intUnaryPred .S32 .neg false 0#3 1#5 0#5)) (s0.writePReg 0#4 0x11111111#256)
  ( [ Sve.getZElem (sAdd.readZReg 3#5) 0 32,  Sve.getZElem (sAdd.readZReg 3#5) 4 32,
      Sve.getZElem (sSub.readZReg 3#5) 0 32,  Sve.getZElem (sSub.readZReg 3#5) 4 32,
      Sve.getZElem (sMul.readZReg 3#5) 0 32,  Sve.getZElem (sMul.readZReg 3#5) 4 32,
      Sve.getZElem (sMlaP.readZReg 0#5) 0 32, Sve.getZElem (sMlaP.readZReg 0#5) 1 32, Sve.getZElem (sMlaP.readZReg 0#5) 4 32,
      Sve.getZElem (sMlaI.readZReg 0#5) 0 32, Sve.getZElem (sMlaI.readZReg 0#5) 4 32,
      Sve.getZElem (sMad.readZReg 0#5) 0 32,  Sve.getZElem (sMad.readZReg 0#5) 1 32,  Sve.getZElem (sMad.readZReg 0#5) 4 32,
      Sve.getZElem (sSmax.readZReg 1#5) 0 32, Sve.getZElem (sSmin.readZReg 1#5) 0 32,
      Sve.getZElem (sUmin.readZReg 1#5) 0 32, Sve.getZElem (sUmin.readZReg 1#5) 4 32,
      Sve.getZElem (sSabd.readZReg 1#5) 0 32, Sve.getZElem (sUrh.readZReg 1#5) 0 32,
      Sve.getZElem (sAbs.readZReg 0#5) 1 32,  Sve.getZElem (sAbs.readZReg 0#5) 5 32,
      Sve.getZElem (sNeg.readZReg 0#5) 0 32,  Sve.getZElem (sNeg.readZReg 0#5) 4 32 ],
    zLanes sDotV 0#5 64 4 ++ zLanes sDotI 0#5 64 4 )

/-- Group C integer ALU execution at `VL = 128` and `VL = 256`: `ADD`, `SUB`, `MUL`, `MLA`
    (predicated & indexed), `MAD`, `SDOT` (vector & indexed), `SMAX`, `SMIN`, `UMIN`, `SABD`,
    `URHADD`, `ABS`, `NEG`. -/
theorem sve_exec_groupC_alu_conformance :
    runGroupCAlu 0#4 = (
      [13#32, 0#32, 7#32, 0#32, 30#32, 0#32,
       130#32, 200#32, 0#32, 170#32, 0#32, 1003#32, 200#32, 0#32,
       10#32, 3#32, 10#32, 0#32, 7#32, 7#32, 4#32, 0#32, 0xfffffff6#32, 0#32],
      [50#64, 150#64, 0#64, 0#64, 310#64, 150#64, 0#64, 0#64] ) ∧
    runGroupCAlu 1#4 = (
      [13#32, 32#32, 7#32, 28#32, 30#32, 60#32,
       130#32, 200#32, 560#32, 170#32, 620#32, 1003#32, 200#32, 15002#32,
       10#32, 3#32, 10#32, 15#32, 7#32, 7#32, 4#32, 10#32, 0xfffffff6#32, 0xffffffe2#32],
      [50#64, 150#64, 54#64, 47#64, 310#64, 150#64, 98#64, 47#64] ) := by
  decide +kernel

def runGroupCShiftBit (vl : BitVec 4) : List (BitVec 32) × List (BitVec 64) :=
  let zSrc := packZ 32 [7#32, 0xfffffff9#32, 16#32, 0xfffffffa#32, 9#32, 0xfffffffb#32, 32#32, 100#32]
  let zAcc := packZ 32 [10#32, 20#32, 30#32, 40#32, 50#32, 60#32, 70#32, 80#32]
  let zD := packZ 64 [0xf0f0f0f0_00ff00ff#64, 0x12345678_9abcdef0#64,
                      0xaaaa5555_11112222#64, 0x0f0f0f0f_f0f0f0f0#64]
  let zM := packZ 64 [0x0f0f0f0f_ff00ff00#64, 0x11111111_22222222#64,
                      0x5555aaaa_33334444#64, 0xffffffff_00000000#64]
  let zK := packZ 64 [0xffff0000_ffff0000#64, 0x00ff00ff_00ff00ff#64,
                      0xf0f0f0f0_f0f0f0f0#64, 0x0000ffff_ffff0000#64]
  let s0 := ((mkSve vl).writeZReg 1#5 zSrc).writeZReg 0#5 zAcc |>.writePReg 0#4 0x11111111#256
  let sLsl   := execInstPure (.sve (.shiftImmUnpred .S32 .lsl 1#5 2#5 2)) s0
  let sLsr   := execInstPure (.sve (.shiftImmUnpred .S32 .lsr 1#5 2#5 2)) s0
  let sAsr   := execInstPure (.sve (.shiftImmUnpred .S32 .asr 1#5 2#5 2)) s0
  let sSrshr := execInstPure (.sve (.shiftImmPred .S32 .srshr 0#3 1#5 2)) s0
  let sSsra  := execInstPure (.sve (.sraImm .S32 .ssra 1#5 0#5 2)) s0
  let sT0 := (((mkSve vl).writeZReg 0#5 zD).writeZReg 1#5 zM).writeZReg 2#5 zK
  let sBsl  := execInstPure (.sve (.sve2BitTernary .bsl  2#5 1#5 0#5)) sT0
  let sEor3 := execInstPure (.sve (.sve2BitTernary .eor3 2#5 1#5 0#5)) sT0
  let sBcax := execInstPure (.sve (.sve2BitTernary .bcax 2#5 1#5 0#5)) sT0
  ( [ Sve.getZElem (sLsl.readZReg 2#5) 0 32,   Sve.getZElem (sLsl.readZReg 2#5) 4 32,
      Sve.getZElem (sLsr.readZReg 2#5) 1 32,   Sve.getZElem (sAsr.readZReg 2#5) 1 32,
      Sve.getZElem (sSrshr.readZReg 1#5) 0 32, Sve.getZElem (sSrshr.readZReg 1#5) 1 32,
      Sve.getZElem (sSrshr.readZReg 1#5) 3 32, Sve.getZElem (sSrshr.readZReg 1#5) 4 32,
      Sve.getZElem (sSsra.readZReg 0#5) 0 32,  Sve.getZElem (sSsra.readZReg 0#5) 1 32,
      Sve.getZElem (sSsra.readZReg 0#5) 4 32 ],
    [ Sve.getZElem (sBsl.readZReg 0#5) 0 64,   Sve.getZElem (sBsl.readZReg 0#5) 2 64,
      Sve.getZElem (sEor3.readZReg 0#5) 0 64,  Sve.getZElem (sEor3.readZReg 0#5) 2 64,
      Sve.getZElem (sBcax.readZReg 0#5) 0 64,  Sve.getZElem (sBcax.readZReg 0#5) 2 64 ] )

/-- Group C/E shift & bitwise ternary execution at `VL = 128` and `VL = 256`: `LSL`, `LSR`, `ASR`,
    `SRSHR`, `SSRA`, `BSL`, `EOR3`, `BCAX`. -/
theorem sve_exec_groupC_shift_bit_conformance :
    runGroupCShiftBit 0#4 = (
      [28#32, 0#32, 0x3ffffffe#32, 0xfffffffe#32,
       2#32, 0xfffffffe#32, 0xffffffff#32, 0#32,
       11#32, 18#32, 0#32],
      [0xf0f00f0f_00ffff00#64, 0#64,
       0x0000ffff_0000ffff#64, 0#64,
       0xf0f0ffff_00ffffff#64, 0#64] ) ∧
    runGroupCShiftBit 1#4 = (
      [28#32, 36#32, 0x3ffffffe#32, 0xfffffffe#32,
       2#32, 0xfffffffe#32, 0xffffffff#32, 2#32,
       11#32, 18#32, 52#32],
      [0xf0f00f0f_00ffff00#64, 0xa5a55a5a_13132424#64,
       0x0000ffff_0000ffff#64, 0x0f0f0f0f_d2d29696#64,
       0xf0f0ffff_00ffffff#64, 0xafaf5f5f_12122626#64] ) := by
  decide +kernel

def runGroupD (vl : BitVec 4) :
    List (BitVec 8) × List (List (BitVec 32)) × List (BitVec 256) × AsmCore.PState :=
  let z1 := packZ 32 [10#32, 20#32, 30#32, 40#32, 50#32, 60#32, 70#32, 80#32]
  let z2 := packZ 32 [11#32, 21#32, 31#32, 41#32, 51#32, 61#32, 71#32, 81#32]
  let zTblSrc := packZ 8 (List.range 32 |>.map fun i => BitVec.ofNat 8 (0xa0 + i))
  let zTblIdx := packZ 8 [0#8, 15#8, 16#8, 31#8, 200#8]
  let s0 := ((mkSve vl).writeZReg 1#5 z1).writeZReg 2#5 z2
  let sTbl  := execInstPure (.sve (.tbl1 .B8 1#5 2#5 0#5))
    (((mkSve vl).writeZReg 1#5 zTblSrc).writeZReg 2#5 zTblIdx)
  let sUzp1 := execInstPure (.sve (.permuteVec .S32 .uzp1 1#5 2#5 0#5)) s0
  let sUzp2 := execInstPure (.sve (.permuteVec .S32 .uzp2 1#5 2#5 0#5)) s0
  let sTrn1 := execInstPure (.sve (.permuteVec .S32 .trn1 1#5 2#5 0#5)) s0
  let sTrn2 := execInstPure (.sve (.permuteVec .S32 .trn2 1#5 2#5 0#5)) s0
  let sSel  := execInstPure (.sve (.selVec .S32 0#4 1#5 2#5 0#5)) (s0.writePReg 0#4 0x01010101#256)
  let sMpU  := execInstPure (.sve (.movprfxUnpred 1#5 0#5)) s0
  let sMpP  := execInstPure (.sve (.movprfxPred .S32 true 0#3 1#5 0#5)) (s0.writePReg 0#4 0x01010101#256)
  let sIdx  := execInstPure (.sve (.index .S32 false false 0x1d#5 4#5 0#5)) (mkSve vl)
  let pAllS := (execInstPure (.sve (.ptrue .S32 false 31#5 1#4)) (mkSve vl)).readPReg 1#4
  let sCmp0 := (((mkSve vl).writePReg 1#4 pAllS)
    |>.writeZReg 2#5 (packZ 32 [0xfffffffb#32, 5#32, 0xfffffffd#32, 10#32, 0xfffffffe#32, 7#32, 0#32, 7#32]))
    |>.writeZReg 3#5 (packZ 32 [0#32, 4#32, 0#32, 10#32, 0xfffffffd#32, 8#32, 0#32, 6#32])
  let sCmpGt := execInstPure (.sve (.intCmpVec .S32 .gt 1#3 2#5 3#5 0#4)) sCmp0
  let sCmpLt := execInstPure (.sve (.intCmpImm .S32 .lt 1#3 2#5 0x7d#7 0#4)) sCmp0
  let sCmpNe := execInstPure (.sve (.intCmpImm .S32 .ne 1#3 2#5 7#7 0#4)) sCmp0
  ( zLanes sTbl 0#5 8 5,
    [ zLanes sUzp1 0#5 32 4, zLanes sUzp2 0#5 32 4,
      zLanes sTrn1 0#5 32 4, zLanes sTrn2 0#5 32 4,
      zLanes sSel 0#5 32 5,
      Sve.getZElem (sMpU.readZReg 0#5) 4 32 :: zLanes sMpP 0#5 32 5,
      zLanes sIdx 0#5 32 5 ],
    [sCmpGt.readPReg 0#4, sCmpLt.readPReg 0#4, sCmpNe.readPReg 0#4],
    sCmpGt.pstate )

/-- Group D permute, select, move, index, and compare execution at `VL = 128` and `VL = 256`:
    `TBL`, `UZP1`/`UZP2`, `TRN1`/`TRN2`, `SEL`, `MOVPRFX` (unpred & pred), `INDEX`, `CMPGT`,
    `CMPLT`, `CMPNE`. -/
theorem sve_exec_groupD_perm_cmp_conformance :
    runGroupD 0#4 = (
      [0xa0#8, 0xaf#8, 0#8, 0#8, 0#8],
      [ [10#32, 30#32, 11#32, 31#32], [20#32, 40#32, 21#32, 41#32],
        [10#32, 11#32, 30#32, 31#32], [20#32, 21#32, 40#32, 41#32],
        [10#32, 21#32, 30#32, 41#32, 0#32],
        [0#32, 10#32, 0#32, 30#32, 0#32, 0#32],
        [0xfffffffd#32, 1#32, 5#32, 9#32, 0#32] ],
      [0x0010#256, 0x0001#256, 0x1111#256],
      { n := false, z := false, c := true, v := false } ) ∧
    runGroupD 1#4 = (
      [0xa0#8, 0xaf#8, 0xb0#8, 0xbf#8, 0#8],
      [ [10#32, 30#32, 50#32, 70#32], [20#32, 40#32, 60#32, 80#32],
        [10#32, 11#32, 30#32, 31#32], [20#32, 21#32, 40#32, 41#32],
        [10#32, 21#32, 30#32, 41#32, 50#32],
        [50#32, 10#32, 0#32, 30#32, 0#32, 50#32],
        [0xfffffffd#32, 1#32, 5#32, 9#32, 13#32] ],
      [0x10010010#256, 0x00000001#256, 0x01011111#256],
      { n := false, z := false, c := false, v := false } ) := by
  decide +kernel

def runGroupE (vl : BitVec 4) : List (BitVec 32) × List (BitVec 16) × List (BitVec 8) :=
  let zH1 := packZ 16 [2#16, 3#16, 0xfffc#16, 5#16, 6#16, 7#16, 8#16, 9#16,
                       10#16, 11#16, 12#16, 13#16, 14#16, 15#16, 16#16, 17#16]
  let zH2 := packZ 16 [10#16, 20#16, 30#16, 40#16, 50#16, 60#16, 70#16, 80#16,
                       100#16, 200#16, 300#16, 400#16, 500#16, 600#16, 700#16, 800#16]
  let zS0 := packZ 32 [100#32, 200#32, 300#32, 400#32, 500#32, 600#32, 700#32, 800#32]
  let zNarrowS := packZ 32 [0x00010000#32, 0xffff0000#32, 0x00000188#32, 0xffffff88#32,
                            0x00000080#32, 0x00007fff#32, 0x00020000#32, 0xfffd0000#32]
  let zNarrowH := packZ 16 [0xfffe#16, 100#16, 300#16, 50#16, 0#16, 255#16, 500#16, 0x8000#16,
                            12#16, 34#16, 260#16, 0xffff#16, 1#16, 2#16, 3#16, 4#16]
  let s0 := (((mkSve vl).writeZReg 0#5 zS0).writeZReg 1#5 zH1).writeZReg 2#5 zH2
  let sMullB  := execInstPure (.sve (.sve2WideBin .S32 .smullb 1#5 2#5 3#5)) s0
  let sMullT  := execInstPure (.sve (.sve2WideBin .S32 .smullt 1#5 2#5 3#5)) s0
  let sMlalBV := execInstPure (.sve (.sve2WideMla .S32 .smlalb 1#5 2#5 0#5)) s0
  let sMlalTV := execInstPure (.sve (.sve2WideMla .S32 .smlalt 1#5 2#5 0#5)) s0
  let sMlalBI := execInstPure (.sve (.sve2Indexed .S32 .smlalb 1#5 2#5 0#5 1)) s0
  let sMlalTI := execInstPure (.sve (.sve2Indexed .S32 .smlalt 1#5 2#5 0#5 1)) s0
  let sAddwB  := execInstPure (.sve (.sve2WideBin .S32 .saddwb 0#5 1#5 3#5)) s0
  let sAddwT  := execInstPure (.sve (.sve2WideBin .S32 .saddwt 0#5 1#5 3#5)) s0
  let sSaba   := execInstPure (.sve (.sve2WideMla .H16 .saba 1#5 2#5 3#5))
    (s0.writeZReg 3#5 (packZ 16 [100#16, 200#16, 300#16, 400#16, 0#16, 0#16, 0#16, 0#16, 10#16]))
  let sSr0 := (mkSve vl).writeZReg 1#5 zNarrowS
  let sSr1 := execInstPure (.sve (.sve2ShiftNarrow .H16 .sqrshrnb 1#5 0#5 4)) sSr0
  let sSr2 := execInstPure (.sve (.sve2ShiftNarrow .H16 .sqrshrnt 1#5 0#5 4)) sSr1
  let sXt1 := execInstPure (.sve (.sve2ExtractNarrow .S32 .sqxtnb 1#5 0#5)) sSr0
  let sXt2 := execInstPure (.sve (.sve2ExtractNarrow .S32 .sqxtnt 1#5 0#5)) sXt1
  let sXtu := execInstPure (.sve (.sve2ExtractNarrow .H16 .sqxtunb 1#5 0#5))
    ((mkSve vl).writeZReg 1#5 zNarrowH)
  ( [ Sve.getZElem (sMullB.readZReg 3#5) 0 32,  Sve.getZElem (sMullB.readZReg 3#5) 4 32,
      Sve.getZElem (sMullT.readZReg 3#5) 0 32,  Sve.getZElem (sMullT.readZReg 3#5) 4 32,
      Sve.getZElem (sMlalBV.readZReg 0#5) 1 32, Sve.getZElem (sMlalTV.readZReg 0#5) 1 32,
      Sve.getZElem (sMlalBI.readZReg 0#5) 0 32, Sve.getZElem (sMlalBI.readZReg 0#5) 4 32,
      Sve.getZElem (sMlalTI.readZReg 0#5) 0 32, Sve.getZElem (sMlalTI.readZReg 0#5) 4 32,
      Sve.getZElem (sAddwB.readZReg 3#5) 1 32,  Sve.getZElem (sAddwT.readZReg 3#5) 1 32 ],
    [ Sve.getZElem (sSaba.readZReg 3#5) 0 16,   Sve.getZElem (sSaba.readZReg 3#5) 8 16 ] ++
      zLanes sSr1 0#5 16 4 ++ zLanes sSr2 0#5 16 4 ++ [Sve.getZElem (sSr2.readZReg 0#5) 8 16] ++
      zLanes sXt2 0#5 16 4 ++ [Sve.getZElem (sXt2.readZReg 0#5) 8 16],
    zLanes sXtu 0#5 8 6 ++ [Sve.getZElem (sXtu.readZReg 0#5) 16 8] )

/-- Group E SVE2 widening, narrowing, saturating, and DSP execution at `VL = 128` and `VL = 256`:
    `SMLALB`/`SMLALT` (vec & indexed), `SMULLB`/`SMULLT`, `SQRSHRNB`/`SQRSHRNT`,
    `SQXTNB`/`SQXTNT`, `SQXTUNB`, `SADDWB`/`SADDWT`, and `SABA`. -/
theorem sve_exec_groupE_sve2_wide_narrow_conformance :
    runGroupE 0#4 = (
      [20#32, 0#32, 60#32, 0#32, 80#32, 400#32, 140#32, 0#32, 160#32, 0#32, 196#32, 205#32],
      [108#16, 0#16,
       0x1000#16, 0#16, 0xf000#16, 0#16,
       0x1000#16, 0x1000#16, 0xf000#16, 0xf000#16, 0#16,
       0x7fff#16, 0x7fff#16, 0x8000#16, 0x8000#16, 0#16],
      [0#8, 0#8, 100#8, 0#8, 255#8, 0#8, 0#8] ) ∧
    runGroupE 1#4 = (
      [20#32, 1000#32, 60#32, 2200#32, 80#32, 400#32, 140#32, 2500#32, 160#32, 2700#32, 196#32, 205#32],
      [108#16, 100#16,
       0x1000#16, 0#16, 0xf000#16, 0#16,
       0x1000#16, 0x1000#16, 0xf000#16, 0xf000#16, 8#16,
       0x7fff#16, 0x7fff#16, 0x8000#16, 0x8000#16, 0x0080#16],
      [0#8, 0#8, 100#8, 0#8, 255#8, 0#8, 12#8] ) := by
  decide +kernel

/-! ## Section 7: Group F Floating-Point Execution Conformance (`VL = 128` & `VL = 256`) -/

def runGroupF (vl : BitVec 4) : List (BitVec 32) × List (BitVec 64) × BitVec 256 × List Bool :=
  -- IEEE-754 binary32 constants: 1.0=3f800000, 2.0=40000000, 3.0=40400000, 4.0=40800000,
  -- 5.0=40a00000, -2.5=c0200000, 1.5=3fc00000, 0.5=3f000000
  let zF1 := packZ 32 [0x3f800000#32, 0x40000000#32, 0x40400000#32, 0xc0200000#32,
                       0x3fc00000#32, 0x40800000#32, 0x3f000000#32, 0x40a00000#32]
  let zF2 := packZ 32 [0x40000000#32, 0x40000000#32, 0x3f800000#32, 0x40000000#32,
                       0x3fc00000#32, 0x40000000#32, 0x3f000000#32, 0x3f800000#32]
  let zF3 := packZ 32 [0x40400000#32, 0x3f800000#32, 0x40000000#32, 0x40800000#32,
                       0x40000000#32, 0x3f800000#32, 0x40000000#32, 0x40000000#32]
  let sentinelPState : AsmCore.PState := { n := true, z := false, c := true, v := true }
  let pAllS := (execInstPure (.sve (.ptrue .S32 false 31#5 0#4)) (mkSve vl)).readPReg 0#4
  let pAllD := (execInstPure (.sve (.ptrue .D64 false 31#5 0#4)) (mkSve vl)).readPReg 0#4
  let s0 := ((((mkSve vl).writePReg 0#4 pAllS).writeZReg 1#5 zF1).writeZReg 2#5 zF2).writeZReg 0#5 zF3
  let sFadd := execInstPure (.sve (.fpBinUnpred .S32 .fadd 1#5 2#5 3#5)) s0
  let sFmul := execInstPure (.sve (.fpBinUnpred .S32 .fmul 1#5 2#5 3#5)) s0
  let sFmla := execInstPure (.sve (.fpMlaPred .S32 .fmla 0#3 1#5 2#5 0#5)) s0
  let sFmad := execInstPure (.sve (.fpMlaPred .S32 .fmad 0#3 2#5 1#5 0#5)) s0
  let sFmin := execInstPure (.sve (.fpBinPred .S32 .fmin 0#3 2#5 1#5)) s0
  let sFmax := execInstPure (.sve (.fpBinPred .S32 .fmax 0#3 2#5 1#5)) s0
  let sCvt0 := ((mkSve vl).writePReg 0#4 pAllD).writeZReg 1#5
    (packZ 64 [0x00000000_3fc00000#64, 0x00000000_c0200000#64,
               0x00000000_40400000#64, 0x00000000_3f000000#64])
  let sCvtDS := execInstPure (.sve (.fpUnaryPred .D64 (.fcvt .S32 .D64) 0#3 1#5 2#5)) sCvt0
  let sCvtSD := execInstPure (.sve (.fpUnaryPred .D64 (.fcvt .D64 .S32) 0#3 2#5 3#5)) sCvtDS
  let sScvtf := execInstPure (.sve (.fpUnaryPred .S32 (.intToFp false .S32 .S32) 0#3 1#5 2#5))
    (((mkSve vl).writePReg 0#4 pAllS).writeZReg 1#5
      (packZ 32 [3#32, 0xfffffffe#32, 0#32, 7#32, 0xfffffffc#32, 10#32, 1#32, 2#32]))
  let sFcvtzs := execInstPure (.sve (.fpUnaryPred .S32 (.fpToInt false .S32 .S32) 0#3 1#5 2#5)) s0
  let sCmpIn := { s0 with pstate := sentinelPState }
  let sFcmeq := execInstPure (.sve (.fpCmpVec .S32 .eq 0#3 1#5 2#5 2#4)) sCmpIn
  let sFaddv := execInstPure (.sve (.fpReduce .S32 .faddv 0#3 1#5 0#5)) s0
  ( [ Sve.getZElem (sFadd.readZReg 3#5) 0 32,   Sve.getZElem (sFadd.readZReg 3#5) 4 32,
      Sve.getZElem (sFmul.readZReg 3#5) 0 32,   Sve.getZElem (sFmul.readZReg 3#5) 4 32,
      Sve.getZElem (sFmla.readZReg 0#5) 0 32,   Sve.getZElem (sFmla.readZReg 0#5) 4 32,
      Sve.getZElem (sFmad.readZReg 0#5) 0 32,   Sve.getZElem (sFmad.readZReg 0#5) 1 32, Sve.getZElem (sFmad.readZReg 0#5) 4 32,
      Sve.getZElem (sFmin.readZReg 1#5) 0 32,   Sve.getZElem (sFmax.readZReg 1#5) 0 32,
      Sve.getZElem (sScvtf.readZReg 2#5) 0 32,  Sve.getZElem (sScvtf.readZReg 2#5) 1 32, Sve.getZElem (sScvtf.readZReg 2#5) 4 32,
      Sve.getZElem (sFcvtzs.readZReg 2#5) 3 32, Sve.getZElem (sFcvtzs.readZReg 2#5) 4 32,
      sFaddv.readVReg32 0#5 ],
    [ Sve.getZElem (sCvtDS.readZReg 2#5) 0 64,  Sve.getZElem (sCvtDS.readZReg 2#5) 2 64,
      Sve.getZElem (sCvtSD.readZReg 3#5) 0 64,  Sve.getZElem (sCvtSD.readZReg 3#5) 2 64 ],
    sFcmeq.readPReg 2#4,
    [sFcmeq.pstate == sentinelPState, (sFaddv.readZReg 0#5 >>> 32) == 0#2048] )

/-- Group F floating-point execution at `VL = 128` and `VL = 256`: `FADD`, `FMUL`, `FMLA`, `FMAD`,
    `FMIN`, `FMAX`, `FCVT` (`S→D` & `D→S`), `SCVTF`, `FCVTZS`, `FCMEQ` (explicitly verifying
    `PSTATE` is unchanged), and `FADDV` (verifying scalar write + upper `Z` zeroing). -/
theorem sve_exec_groupF_fp_conformance :
    runGroupF 0#4 = (
      [0x40400000#32, 0#32, 0x40000000#32, 0#32, 0x40a00000#32, 0#32,
       0x40a00000#32, 0x40800000#32, 0#32, 0x3f800000#32, 0x40000000#32,
       0x40400000#32, 0xc0000000#32, 0#32, 0xfffffffe#32, 0#32, 0x40600000#32],
      [0x3ff8000000000000#64, 0#64, 0x00000000_3fc00000#64, 0#64],
      0x0010#256,
      [true, true] ) ∧
    runGroupF 1#4 = (
      [0x40400000#32, 0x40400000#32, 0x40000000#32, 0x40100000#32, 0x40a00000#32, 0x40880000#32,
       0x40a00000#32, 0x40800000#32, 0x40900000#32, 0x3f800000#32, 0x40000000#32,
       0x40400000#32, 0xc0000000#32, 0xc0800000#32, 0xfffffffe#32, 1#32, 0x41680000#32],
      [0x3ff8000000000000#64, 0x4008000000000000#64, 0x00000000_3fc00000#64, 0x00000000_40400000#64],
      0x01010010#256,
      [true, true] ) := by
  decide +kernel

/-- Exact decode + encode round-trip conformance for all additional SVE/SVE2 mnemonics (`BRK*`
    predicate break/propagate family, `ADR`, `SQADD`, `UQSUB`, `SQRDMULH`, `USRA`, `SRHADD`,
    `USQADD`, `UMULH`, `SUBR`, `LD1RH`/`LD1RW`/`LD1RD`, `LD2B`, `UUNPK*`/`SUNPK*`, `EXT`, `ZIP1`,
    `EOR` imm, `TBL`, `CMPHI`/`CMPEQ`/`CMPHS`, `ORV`, `SADDV`, `CNTP`, `BIC` pred, `CLASTB` SIMD,
    `LASTA`, `LSLR`/`LSRR`, `EOR3`, `BSL`, and 64-bit `LD1B` gather), plus reserved `BRKAS`/`BRKBS`
    merging-bit rejection (`M = 1`). -/
def sveDelta101Words : List (BitVec 32) :=
  [ 0x04a2a420#32, 0x04a2a820#32, 0x04a2ac20#32, 0x0422a820#32, -- ADR
    0x25034450#32, 0x056b8440#32, 0x25858440#32, 0x259f8440#32, -- BIC(p), CLASTB(v), CMPEQ(imm)
    0x24030450#32, 0x24430450#32, 0x24430440#32, 0x25608440#32, -- CMPHI, CMPHS, CNTP
    0x25208440#32, 0x054004e0#32, 0x05400780#32, 0x05201020#32, -- CNTP(b), EOR(imm), EXT
    0x0560a440#32, 0x85c0e440#32, 0x85c2e440#32, 0x84c0a440#32, -- LASTA, LD1RD, LD1RH
    0x84c3a440#32, 0x8540c440#32, 0x8543c440#32, 0xa424c860#32, -- LD1RH(imm), LD1RW, LD2B
    0x04578440#32, 0x04558440#32, 0x04582440#32, 0x04402440#32, -- LSLR, LSRR, ORV, SADDV
    0x04621020#32, 0x04627420#32, 0x4422f420#32, 0x443af420#32, -- SQADD, SQRDMULH(vec/idx)
    0x44548440#32, 0x2563c0e0#32, 0x05713820#32, 0x05703820#32, -- SRHADD, SUBR, SUNPKHI/LO
    0x05b03820#32, 0x05223020#32, 0x04626c20#32, 0x04621c20#32, -- SUNPKLO, TBL, UMULH, UQSUB
    0x2567c180#32, 0x04221c20#32, 0x441d8440#32, 0x455ce420#32, -- UQSUB(imm/b), USQADD, USRA
    0x05733820#32, 0x05b33820#32, 0x05723820#32, 0x05b23820#32, -- UUNPKHI/LO
    0x05626020#32, 0x25904440#32, 0x25904450#32, 0x25d04440#32, -- ZIP1, BRKB(/z,/m), BRKBS
    0x25104440#32, 0x2503c440#32, 0x2503c450#32, 0x25184440#32, -- BRKA, BRKPA, BRKPB, BRKN
    0x04213c40#32, 0x04213840#32, 0xc443c440#32, 0xc425c460#32, -- BSL, EOR3, LD1B gather(.d)
    0x85800820#32, 0xe5800820#32, 0x04e24020#32 ]               -- LDR/STR P, INDEX

theorem sve_decode_encode_delta_101_conformance :
    sveDelta101Words.all (fun w =>
      match decode w with
      | some inst => encode inst == some w
      | none => false) = true ∧
    -- BRKAS / BRKBS with M=1 (merging) are unallocated per ARM A64 XML
    decode 0x25504450#32 = none ∧
    decode 0x25d04450#32 = none := by
  decide +kernel

/-- `DUP <Zd>.<T>, <R><n|SP>` and `CPY <Zd>.<T>, <Pg>/M, <R><n|SP>` read `SP` (not `XZR`) when
    `Rn = 31`, while `INDEX` scalar operands keep `XZR`-at-31. -/
theorem sve_exec_dup_cpy_sp_conformance :
    let s0 := ((mkSve 0#4).writeReg64 .sp 0x7ff0#64).writePReg 0#4 0x0001#256
    let sDup := execInstPure (.sve (.dupGpr .D64 31#5 1#5)) s0
    let sCpy := execInstPure (.sve (.cpyGpr .S32 0#3 31#5 2#5)) s0
    let sIdx := execInstPure (.sve (.index .D64 true false 31#5 1#5 3#5)) s0
    zLanes sDup 1#5 64 2 = [0x7ff0#64, 0x7ff0#64] ∧
    zLanes sCpy 2#5 32 2 = [0x7ff0#32, 0#32] ∧
    zLanes sIdx 3#5 64 2 = [0#64, 1#64] := by
  decide +kernel

end Testing
