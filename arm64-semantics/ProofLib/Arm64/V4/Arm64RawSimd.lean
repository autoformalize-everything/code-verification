/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import Arm64.Trusted.ISA.Eval
public import Arm64.Trusted.Linux.State
public import Arm64.Trusted.Linux.Effects
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.BV.EvalPure
public import ProofLib.Effects.Theory

/-!
# Parameterized Pure AArch64 SIMD & `FMOV` Raw Islands (`ProofLib.Arm64.V4.Arm64RawSimd`)

- **Layer / Role**: `ProofLib` untrusted V4 AArch64 backend (`0 TCB`).
- **Purpose**: Extends `ProofLib.Arm64.V4.Arm64Raw` with parameterized pure AArch64 SIMD and
  bitwise `FMOV` island families at disjoint `RawId ≥ 0x100` matching
  `tools/vdec/vdec-arm64/src/raw_islands.rs` bit-for-bit:
  1. `0x100..0x107`: scalar integer ↔ `v128` bitcasts (table/rel only, used by SIMD memory rules);
  2. `0x110..0x117`: bitwise `FMOV` GPR ↔ vector (`0x110..0x115`, GPR `< 31`) and
     Vec ↔ Vec `FMOV s, s` / `FMOV d, d` (`0x116..0x117`) transfers (`.varTime`);
     `0x118`: AAPCS64 low-64-bit `d8..d15` call-preservation relation (table/rel only,
     `.pureUndef`, `.ditSafe`);
  3. `0x200..0x3ff`: `SimdThreeSame` (bitwise, `UQSUB`, compares, shifts, min/max, add/sub, mul/pmul, `ADDP`);
  4. `0x400..0x5ff`: `SimdTwoRegMisc` (`REV64`/`REV32`/`REV16`, `CNT.8B`, `NOT`/`MVN`, zero-compares, `ABS`/`NEG`);
  5. `0x600..0x7ff`: `SimdAcrossLanes` (`SADDLV`/`UADDLV`, `SMAXV`/`UMAXV`, `SMINV`/`UMINV`, `ADDV`);
  6. `0x800..0x83f`: `SimdPermute` (`UZP1`/`TRN1`/`ZIP1`/`UZP2`/`TRN2`/`ZIP2`);
  7. `0x840..0x85f`: `SimdExt` (`EXT`);
  8. `0x860`: `SimdAddpScalar` (`ADDP Dd, Vn.2D`);
  9. `0x880..0x88f`: `SimdTbl` (`TBL`/`TBX`);
  10. `0x1000..0x17ff`: `SimdInsDup` (`DUP`, `INS`, `UMOV`, `SMOV`, GPR `< 31`);
  11. `0x4000..0x7fff`: `SimdImmShift` (`immh ≠ 0` non-saturating `.ditSafe` integer shifts).
-/

set_option autoImplicit false

open _root_.Arm64
open ProofLib.V4

namespace ProofLib.Arm64.V4

/-! ## 1. Structured Key & Bijective `RawId ≥ 0x100` Encoding -/

/-- Boolean to `0`/`1` `Nat` conversion for bit-packed `RawId` arithmetic. -/
@[expose, reducible] public def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- Compact `0..3` index for scalar integer width `W` in bit-packed `RawId` arithmetic. -/
@[expose, reducible] public def wToNat : W → Nat
  | .w8  => 0
  | .w16 => 1
  | .w32 => 2
  | .w64 => 3

/-- Inverse of `wToNat` on `0..3`. -/
@[expose, reducible] public def wOfNat : Nat → W
  | 0 => .w8
  | 1 => .w16
  | 2 => .w32
  | _ => .w64

/-- Map AArch64 2-bit element size (`0=B8, 1=H16, 2=S32, 3=D64`) to core scalar width `W`. -/
@[expose, reducible] public def simdSizeToW (size : BitVec 2) : W :=
  wOfNat size.toNat

/-- Structured identifier for parameterized AArch64 SIMD & `FMOV` raw islands (`RawId ≥ 0x100`). -/
public inductive SimdRawKey where
  | scalarToV128 (w : W)
  | v128ToScalar (w : W)
  | simdReplicate (q : Bool) (size : BitVec 2)
  | fmovWFromS
  | fmovXFromD
  | fmovXFromVD1
  | fmovSFromW
  | fmovDFromX
  | fmovVD1FromX
  | fmovSFromS
  | fmovDFromD
  | preserveLow64
  | fnegF64
  | fmovF32
  | fmovF64
  | ucvtfF32U32
  | ucvtfF32U64
  | ucvtfF64U32
  | ucvtfF64U64
  | fmulF32
  | fmulF64
  | fnegF32
  | faddF64
  | fsubF64
  | scvtfF64S32
  | scvtfF64S64
  | fmovZero
  | fmovVD1Zero
  | fabsF32
  | fabsF64
  | fsqrtF32
  | fcvt32To64
  | fcvt64To32
  | scvtfF32S32
  | scvtfF32S64
  | fcvtIntF64 (sf unsigned : Bool) (rmode : BitVec 2)
  | frintF64 (opc3 : BitVec 3)
  | fcmpF64 (withZero signalNaN : Bool)
  | fp2Op (isF64 : Bool) (opcode : BitVec 4)
  | fp3Op (isF64 o1 o0 : Bool)
  | fcvta (isF64 sf unsigned : Bool)
  | fcvtIntF32 (sf unsigned : Bool) (rmode : BitVec 2)
  | frintF32 (opc3 : BitVec 3)
  | fcmpF32 (withZero signalNaN : Bool)
  | fabdF32
  | fabdF64
  | simdIntToFpScalar (unsigned is64 : Bool)
  | simdFpToIntScalar (unsigned is64 : Bool)
  | fpFixedToF64 (sf unsigned : Bool) (scale : BitVec 6)
  | fcvtzFixedF64 (sf unsigned : Bool) (scale : BitVec 6)
  | fmovImm (isF64 : Bool) (imm8 : BitVec 8)
  | fpFixedToF32 (sf unsigned : Bool) (scale : BitVec 6)
  | fcvtzFixedF32 (sf unsigned : Bool) (scale : BitVec 6)
  | fccmp (isF64 : Bool) (cond : BitVec 4) (signalNaN : Bool) (nzcv : BitVec 4)
  | threeSame (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
  | twoRegMisc (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
  | acrossLanes (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
  | permute (q : Bool) (size : BitVec 2) (opcode : BitVec 3)
  | ext (q : Bool) (imm4 : BitVec 4)
  | addpScalar
  | tbl (q : Bool) (len : BitVec 2) (isTbx : Bool)
  | dupScalar (imm5 : BitVec 5)
  | cryptoSha2Reg (opcode : BitVec 5)
  | cryptoSha3Reg (opcode : BitVec 3)
  | cryptoSha512Reg2
  | cryptoSha512Reg3 (opcode : BitVec 2)
  | threeDiff (q u : Bool) (size : BitVec 2) (opcode : BitVec 4)
  | simdLaneInsert (w : W) (idx : BitVec 4)
  | simdLaneExtract (w : W) (idx : BitVec 4)
  | simdDeinterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (regIdx : BitVec 2)
  | simdInterleave (q : Bool) (size : BitVec 2) (selemSub2 : BitVec 2) (chunkIdx : BitVec 2)
  | insDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
  | immShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opcode : BitVec 5)
  | modImmRmw (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8)
  deriving Repr

@[expose] public section
deriving instance DecidableEq for SimdRawKey
end

namespace SimdRawKey

/-- Encode a `SimdRawKey` to its frozen numeric `RawId ≥ 0x100`. -/
@[expose] public def toRawId : SimdRawKey → RawId
  | .scalarToV128 .w8  => 0x100
  | .scalarToV128 .w16 => 0x101
  | .scalarToV128 .w32 => 0x102
  | .scalarToV128 .w64 => 0x103
  | .v128ToScalar .w8  => 0x104
  | .v128ToScalar .w16 => 0x105
  | .v128ToScalar .w32 => 0x106
  | .v128ToScalar .w64 => 0x107
  | .simdReplicate q size =>
      0x130 + boolToNat q * 4 + size.toNat
  | .fmovWFromS        => 0x110
  | .fmovXFromD        => 0x111
  | .fmovXFromVD1      => 0x112
  | .fmovSFromW        => 0x113
  | .fmovDFromX        => 0x114
  | .fmovVD1FromX      => 0x115
  | .fmovSFromS        => 0x116
  | .fmovDFromD        => 0x117
  | .preserveLow64     => 0x118
  | .fnegF64           => 0x119
  | .fmovF32           => 0x11a
  | .fmovF64           => 0x11b
  | .ucvtfF32U32       => 0x11c
  | .ucvtfF32U64       => 0x11d
  | .ucvtfF64U32       => 0x11e
  | .ucvtfF64U64       => 0x11f
  | .fmulF32           => 0x120
  | .fmulF64           => 0x121
  | .fnegF32           => 0x122
  | .faddF64           => 0x123
  | .fsubF64           => 0x124
  | .scvtfF64S32       => 0x125
  | .scvtfF64S64       => 0x126
  | .fmovZero          => 0x127
  | .fmovVD1Zero       => 0x128
  | .fabsF32           => 0x129
  | .fabsF64           => 0x12a
  | .fsqrtF32          => 0x12b
  | .fcvt32To64        => 0x12c
  | .fcvt64To32        => 0x12d
  | .scvtfF32S32       => 0x12e
  | .scvtfF32S64       => 0x12f
  | .fcvtIntF64 sf unsigned rmode =>
      0x140 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat
  | .frintF64 opc3 =>
      0x150 + opc3.toNat
  | .fcmpF64 withZero signalNaN =>
      0x158 + boolToNat withZero * 2 + boolToNat signalNaN
  | .fp2Op isF64 opcode =>
      0x160 + boolToNat isF64 * 16 + opcode.toNat
  | .fp3Op isF64 o1 o0 =>
      0x180 + boolToNat isF64 * 4 + boolToNat o1 * 2 + boolToNat o0
  | .fcvta isF64 sf unsigned =>
      0x188 + boolToNat isF64 * 4 + boolToNat sf * 2 + boolToNat unsigned
  | .fcvtIntF32 sf unsigned rmode =>
      0x190 + boolToNat sf * 8 + boolToNat unsigned * 4 + rmode.toNat
  | .frintF32 opc3 =>
      0x1a0 + opc3.toNat
  | .fcmpF32 withZero signalNaN =>
      0x1a8 + boolToNat withZero * 2 + boolToNat signalNaN
  | .fabdF32 => 0x1ac
  | .fabdF64 => 0x1ad
  | .simdIntToFpScalar unsigned is64 =>
      0x1b0 + boolToNat unsigned * 2 + boolToNat is64
  | .simdFpToIntScalar unsigned is64 =>
      0x1b4 + boolToNat unsigned * 2 + boolToNat is64
  | .fpFixedToF64 sf unsigned scale =>
      0xc00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fcvtzFixedF64 sf unsigned scale =>
      0xd00 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fmovImm isF64 imm8 =>
      0xe00 + boolToNat isF64 * 256 + imm8.toNat
  | .fpFixedToF32 sf unsigned scale =>
      0x1800 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fcvtzFixedF32 sf unsigned scale =>
      0x1900 + boolToNat sf * 128 + boolToNat unsigned * 64 + scale.toNat
  | .fccmp isF64 cond signalNaN nzcv =>
      0x2000 + boolToNat isF64 * 512 + cond.toNat * 32 + boolToNat signalNaN * 16 + nzcv.toNat
  | .threeSame q u size opcode =>
      0x200 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat
  | .twoRegMisc q u size opcode =>
      0x400 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat
  | .acrossLanes q u size opcode =>
      0x600 + boolToNat q * 256 + boolToNat u * 128 + size.toNat * 32 + opcode.toNat
  | .permute q size opcode =>
      0x800 + boolToNat q * 32 + size.toNat * 8 + opcode.toNat
  | .ext q imm4 =>
      0x840 + boolToNat q * 16 + imm4.toNat
  | .addpScalar =>
      0x860
  | .tbl q len isTbx =>
      0x880 + boolToNat q * 8 + len.toNat * 2 + boolToNat isTbx
  | .dupScalar imm5 =>
      0x8a0 + imm5.toNat
  | .cryptoSha2Reg opcode =>
      0x8c0 + opcode.toNat
  | .cryptoSha3Reg opcode =>
      0x8e0 + opcode.toNat
  | .cryptoSha512Reg2 =>
      0x8e8
  | .cryptoSha512Reg3 opcode =>
      0x8ec + opcode.toNat
  | .threeDiff q u size opcode =>
      0x900 + boolToNat q * 128 + boolToNat u * 64 + size.toNat * 16 + opcode.toNat
  | .simdLaneInsert w idx =>
      0xa00 + wToNat w * 16 + idx.toNat
  | .simdLaneExtract w idx =>
      0xa40 + wToNat w * 16 + idx.toNat
  | .simdDeinterleave q size selemSub2 regIdx =>
      0xb00 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + regIdx.toNat
  | .simdInterleave q size selemSub2 chunkIdx =>
      0xb80 + boolToNat q * 64 + size.toNat * 16 + selemSub2.toNat * 4 + chunkIdx.toNat
  | .insDup q op imm5 imm4 =>
      0x1000 + boolToNat q * 1024 + boolToNat op * 512 + imm5.toNat * 16 + imm4.toNat
  | .immShift q op immh immb opcode =>
      0x4000 + boolToNat q * 8192 + boolToNat op * 4096 +
        immh.toNat * 256 + immb.toNat * 32 + opcode.toNat
  | .modImmRmw q op cmode imm8 =>
      0x8000 + boolToNat q * 8192 + boolToNat op * 4096 +
        cmode.toNat * 256 + imm8.toNat

/-- Decode a numeric `RawId` back into a `SimdRawKey`, returning `none` for legacy IDs `< 0x100`
    and unallocated gaps. -/
@[expose] public def ofRawId? (r : RawId) : Option SimdRawKey :=
  if r < 0x100 then none
  else if r < 0x200 then
    if r < 0x140 then
      match r with
      | 0x100 => some (.scalarToV128 .w8)
      | 0x101 => some (.scalarToV128 .w16)
      | 0x102 => some (.scalarToV128 .w32)
      | 0x103 => some (.scalarToV128 .w64)
      | 0x104 => some (.v128ToScalar .w8)
      | 0x105 => some (.v128ToScalar .w16)
      | 0x106 => some (.v128ToScalar .w32)
      | 0x107 => some (.v128ToScalar .w64)
      | 0x110 => some .fmovWFromS
      | 0x111 => some .fmovXFromD
      | 0x112 => some .fmovXFromVD1
      | 0x113 => some .fmovSFromW
      | 0x114 => some .fmovDFromX
      | 0x115 => some .fmovVD1FromX
      | 0x116 => some .fmovSFromS
      | 0x117 => some .fmovDFromD
      | 0x118 => some .preserveLow64
      | 0x119 => some .fnegF64
      | 0x11a => some .fmovF32
      | 0x11b => some .fmovF64
      | 0x11c => some .ucvtfF32U32
      | 0x11d => some .ucvtfF32U64
      | 0x11e => some .ucvtfF64U32
      | 0x11f => some .ucvtfF64U64
      | 0x120 => some .fmulF32
      | 0x121 => some .fmulF64
      | 0x122 => some .fnegF32
      | 0x123 => some .faddF64
      | 0x124 => some .fsubF64
      | 0x125 => some .scvtfF64S32
      | 0x126 => some .scvtfF64S64
      | 0x127 => some .fmovZero
      | 0x128 => some .fmovVD1Zero
      | 0x129 => some .fabsF32
      | 0x12a => some .fabsF64
      | 0x12b => some .fsqrtF32
      | 0x12c => some .fcvt32To64
      | 0x12d => some .fcvt64To32
      | 0x12e => some .scvtfF32S32
      | 0x12f => some .scvtfF32S64
      | 0x130 => some (.simdReplicate false 0#2)
      | 0x131 => some (.simdReplicate false 1#2)
      | 0x132 => some (.simdReplicate false 2#2)
      | 0x133 => some (.simdReplicate false 3#2)
      | 0x134 => some (.simdReplicate true 0#2)
      | 0x135 => some (.simdReplicate true 1#2)
      | 0x136 => some (.simdReplicate true 2#2)
      | 0x137 => some (.simdReplicate true 3#2)
      | _ => none
    else if r < 0x150 then
      let off := r - 0x140
      some (.fcvtIntF64 (off / 8 == 1) ((off / 4) % 2 == 1) (BitVec.ofNat 2 (off % 4)))
    else if r < 0x158 then
      some (.frintF64 (BitVec.ofNat 3 (r - 0x150)))
    else if r < 0x15c then
      let off := r - 0x158
      some (.fcmpF64 (off / 2 == 1) (off % 2 == 1))
    else if r < 0x160 then none
    else if r < 0x180 then
      let off := r - 0x160
      some (.fp2Op (off / 16 == 1) (BitVec.ofNat 4 (off % 16)))
    else if r < 0x188 then
      let off := r - 0x180
      some (.fp3Op (off / 4 == 1) ((off / 2) % 2 == 1) (off % 2 == 1))
    else if r < 0x190 then
      let off := r - 0x188
      some (.fcvta (off / 4 == 1) ((off / 2) % 2 == 1) (off % 2 == 1))
    else if r < 0x1a0 then
      let off := r - 0x190
      some (.fcvtIntF32 (off / 8 == 1) ((off / 4) % 2 == 1) (BitVec.ofNat 2 (off % 4)))
    else if r < 0x1a8 then
      some (.frintF32 (BitVec.ofNat 3 (r - 0x1a0)))
    else if r < 0x1ac then
      let off := r - 0x1a8
      some (.fcmpF32 (off / 2 == 1) (off % 2 == 1))
    else if r == 0x1ac then
      some .fabdF32
    else if r == 0x1ad then
      some .fabdF64
    else if r < 0x1b0 then none
    else if r < 0x1b4 then
      let off := r - 0x1b0
      some (.simdIntToFpScalar (off / 2 == 1) (off % 2 == 1))
    else if r < 0x1b8 then
      let off := r - 0x1b4
      some (.simdFpToIntScalar (off / 2 == 1) (off % 2 == 1))
    else none
  else if r < 0x400 then
    let off := r - 0x200
    some (.threeSame (off / 256 == 1) ((off / 128) % 2 == 1)
      (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
  else if r < 0x600 then
    let off := r - 0x400
    some (.twoRegMisc (off / 256 == 1) ((off / 128) % 2 == 1)
      (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
  else if r < 0x800 then
    let off := r - 0x600
    some (.acrossLanes (off / 256 == 1) ((off / 128) % 2 == 1)
      (BitVec.ofNat 2 ((off / 32) % 4)) (BitVec.ofNat 5 (off % 32)))
  else if r < 0x840 then
    let off := r - 0x800
    some (.permute (off / 32 == 1) (BitVec.ofNat 2 ((off / 8) % 4)) (BitVec.ofNat 3 (off % 8)))
  else if r < 0x860 then
    let off := r - 0x840
    some (.ext (off / 16 == 1) (BitVec.ofNat 4 (off % 16)))
  else if r == 0x860 then
    some .addpScalar
  else if r < 0x880 then none
  else if r < 0x890 then
    let off := r - 0x880
    some (.tbl (off / 8 == 1) (BitVec.ofNat 2 ((off / 2) % 4)) (off % 2 == 1))
  else if r < 0x8a0 then none
  else if r < 0x8c0 then
    some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0)))
  else if r < 0x8e0 then
    some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0)))
  else if r < 0x8e8 then
    some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0)))
  else if r == 0x8e8 then
    some .cryptoSha512Reg2
  else if r < 0x8ec then none
  else if r < 0x8f0 then
    some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec)))
  else if r < 0x900 then none
  else if r < 0xa00 then
    let off := r - 0x900
    some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
      (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0xa40 then
    let off := r - 0xa00
    some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0xa80 then
    let off := r - 0xa40
    some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0xb00 then none
  else if r < 0xb80 then
    let off := r - 0xb00
    some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
      (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
  else if r < 0xc00 then
    let off := r - 0xb80
    some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
      (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
  else if r < 0xd00 then
    let off := r - 0xc00
    some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0xe00 then
    let off := r - 0xd00
    some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0x1000 then
    let off := r - 0xe00
    some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
  else if r < 0x1800 then
    let off := r - 0x1000
    some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
      (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
  else if r < 0x1900 then
    let off := r - 0x1800
    some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0x1a00 then
    let off := r - 0x1900
    some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
  else if r < 0x2000 then none
  else if r < 0x2400 then
    let off := r - 0x2000
    some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
      ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
  else if r < 0x4000 then none
  else if r < 0x8000 then
    let off := r - 0x4000
    some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
      (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
      (BitVec.ofNat 5 (off % 32)))
  else if r < 0xc000 then
    let off := r - 0x8000
    some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
      (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
  else none

private theorem bv_ofNat_eq {n : Nat} (x : BitVec n) (k : Nat) (h : k = x.toNat) :
    BitVec.ofNat n k = x :=
  BitVec.eq_of_toNat_eq (by simp [h])

private theorem ofRawId?_three (r : Nat) (hlo : 0x200 ≤ r) (hhi : r < 0x400) :
    ofRawId? r = some (.threeSame ((r - 0x200) / 256 == 1) (((r - 0x200) / 128) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x200) / 32) % 4)) (BitVec.ofNat 5 ((r - 0x200) % 32))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : ¬(r < 0x200) := by omega
  simp [ofRawId?, h1, h2, hhi]

private theorem ofRawId?_two (r : Nat) (hlo : 0x400 ≤ r) (hhi : r < 0x600) :
    ofRawId? r = some (.twoRegMisc ((r - 0x400) / 256 == 1) (((r - 0x400) / 128) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x400) / 32) % 4)) (BitVec.ofNat 5 ((r - 0x400) % 32))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : ¬(r < 0x200) := by omega
  have h3 : ¬(r < 0x400) := by omega
  simp [ofRawId?, h1, h2, h3, hhi]

private theorem ofRawId?_across (r : Nat) (hlo : 0x600 ≤ r) (hhi : r < 0x800) :
    ofRawId? r = some (.acrossLanes ((r - 0x600) / 256 == 1) (((r - 0x600) / 128) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x600) / 32) % 4)) (BitVec.ofNat 5 ((r - 0x600) % 32))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : ¬(r < 0x200) := by omega
  have h3 : ¬(r < 0x400) := by omega
  have h4 : ¬(r < 0x600) := by omega
  simp [ofRawId?, h1, h2, h3, h4, hhi]

private theorem ofRawId?_perm (r : Nat) (hlo : 0x800 ≤ r) (hhi : r < 0x840) :
    ofRawId? r = some (.permute ((r - 0x800) / 32 == 1)
      (BitVec.ofNat 2 (((r - 0x800) / 8) % 4)) (BitVec.ofNat 3 ((r - 0x800) % 8))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : ¬(r < 0x200) := by omega
  have h3 : ¬(r < 0x400) := by omega
  have h4 : ¬(r < 0x600) := by omega
  have h5 : ¬(r < 0x800) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, hhi]

private theorem ofRawId?_ext (r : Nat) (hlo : 0x840 ≤ r) (hhi : r < 0x860) :
    ofRawId? r = some (.ext ((r - 0x840) / 16 == 1) (BitVec.ofNat 4 ((r - 0x840) % 16))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : ¬(r < 0x200) := by omega
  have h3 : ¬(r < 0x400) := by omega
  have h4 : ¬(r < 0x600) := by omega
  have h5 : ¬(r < 0x800) := by omega
  have h6 : ¬(r < 0x840) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, h6, hhi]

private theorem ofRawId?_tbl (r : Nat) (hlo : 0x880 ≤ r) (hhi : r < 0x890) :
    ofRawId? r = some (.tbl ((r - 0x880) / 8 == 1)
      (BitVec.ofNat 2 (((r - 0x880) / 2) % 4)) ((r - 0x880) % 2 == 1)) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : ¬(r < 0x200) := by omega
  have h3 : ¬(r < 0x400) := by omega
  have h4 : ¬(r < 0x600) := by omega
  have h5 : ¬(r < 0x800) := by omega
  have h6 : ¬(r < 0x840) := by omega
  have h7 : ¬(r < 0x860) := by omega
  have h8 : (r == 0x860) = false := by simp; omega
  have h9 : ¬(r < 0x880) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, h6, h7, h8, h9, hhi]

private theorem ofRawId?_ge_0x8a0 (r : Nat) (hlo : 0x8a0 ≤ r) :
    ofRawId? r =
      if r < 0x8c0 then some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0)))
      else if r < 0x8e0 then some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0)))
      else if r < 0x8e8 then some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0)))
      else if r == 0x8e8 then some .cryptoSha512Reg2
      else if r < 0x8ec then none
      else if r < 0x8f0 then some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec)))
      else if r < 0x900 then none
      else if r < 0xa00 then
        let off := r - 0x900
        some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
          (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa40 then
        let off := r - 0xa00
        some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa80 then
        let off := r - 0xa40
        some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xb00 then none
      else if r < 0xb80 then
        let off := r - 0xb00
        some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xc00 then
        let off := r - 0xb80
        some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xd00 then
        let off := r - 0xc00
        some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0xe00 then
        let off := r - 0xd00
        some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1000 then
        let off := r - 0xe00
        some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
      else if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : ¬(r < 0x200) := by omega
  have h3 : ¬(r < 0x400) := by omega
  have h4 : ¬(r < 0x600) := by omega
  have h5 : ¬(r < 0x800) := by omega
  have h6 : ¬(r < 0x840) := by omega
  have h7 : ¬(r < 0x860) := by omega
  have h8 : (r == 0x860) = false := by simp; omega
  have h9 : ¬(r < 0x880) := by omega
  have h10 : ¬(r < 0x890) := by omega
  have h11 : ¬(r < 0x8a0) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ofRawId?_ge_0x900 (r : Nat) (hlo : 0x900 ≤ r) :
    ofRawId? r =
      if r < 0xa00 then
        let off := r - 0x900
        some (.threeDiff (off / 128 == 1) ((off / 64) % 2 == 1)
          (BitVec.ofNat 2 ((off / 16) % 4)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa40 then
        let off := r - 0xa00
        some (.simdLaneInsert (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xa80 then
        let off := r - 0xa40
        some (.simdLaneExtract (wOfNat (off / 16)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0xb00 then none
      else if r < 0xb80 then
        let off := r - 0xb00
        some (.simdDeinterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xc00 then
        let off := r - 0xb80
        some (.simdInterleave (off / 64 == 1) (BitVec.ofNat 2 ((off / 16) % 4))
          (BitVec.ofNat 2 ((off / 4) % 4)) (BitVec.ofNat 2 (off % 4)))
      else if r < 0xd00 then
        let off := r - 0xc00
        some (.fpFixedToF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0xe00 then
        let off := r - 0xd00
        some (.fcvtzFixedF64 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1000 then
        let off := r - 0xe00
        some (.fmovImm (off / 256 == 1) (BitVec.ofNat 8 (off % 256)))
      else if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none := by
  rw [ofRawId?_ge_0x8a0 r (by omega)]
  have h1 : ¬(r < 0x8c0) := by omega
  have h2 : ¬(r < 0x8e0) := by omega
  have h3 : ¬(r < 0x8e8) := by omega
  have h4 : (r == 0x8e8) = false := by simp; omega
  have h5 : ¬(r < 0x8ec) := by omega
  have h6 : ¬(r < 0x8f0) := by omega
  have h7 : ¬(r < 0x900) := by omega
  simp [h1, h2, h3, h4, h5, h6, h7]

private theorem ofRawId?_ge_0x1000 (r : Nat) (hlo : 0x1000 ≤ r) :
    ofRawId? r =
      if r < 0x1800 then
        let off := r - 0x1000
        some (.insDup (off / 1024 == 1) ((off / 512) % 2 == 1)
          (BitVec.ofNat 5 ((off / 16) % 32)) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x1900 then
        let off := r - 0x1800
        some (.fpFixedToF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x1a00 then
        let off := r - 0x1900
        some (.fcvtzFixedF32 (off / 128 == 1) ((off / 64) % 2 == 1) (BitVec.ofNat 6 (off % 64)))
      else if r < 0x2000 then none
      else if r < 0x2400 then
        let off := r - 0x2000
        some (.fccmp (off / 512 == 1) (BitVec.ofNat 4 ((off / 32) % 16))
          ((off / 16) % 2 == 1) (BitVec.ofNat 4 (off % 16)))
      else if r < 0x4000 then none
      else if r < 0x8000 then
        let off := r - 0x4000
        some (.immShift (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 3 ((off / 32) % 8))
          (BitVec.ofNat 5 (off % 32)))
      else if r < 0xc000 then
        let off := r - 0x8000
        some (.modImmRmw (off / 8192 == 1) ((off / 4096) % 2 == 1)
          (BitVec.ofNat 4 ((off / 256) % 16)) (BitVec.ofNat 8 (off % 256)))
      else none := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  have h2 : ¬(r < 0xa40) := by omega
  have h3 : ¬(r < 0xa80) := by omega
  have h4 : ¬(r < 0xb00) := by omega
  have h5 : ¬(r < 0xb80) := by omega
  have h6 : ¬(r < 0xc00) := by omega
  have h6a : ¬(r < 0xd00) := by omega
  have h6b : ¬(r < 0xe00) := by omega
  have h7 : ¬(r < 0x1000) := by omega
  simp [h1, h2, h3, h4, h5, h6, h6a, h6b, h7]

private theorem ofRawId?_dupScalar (r : Nat) (hlo : 0x8a0 ≤ r) (hhi : r < 0x8c0) :
    ofRawId? r = some (.dupScalar (BitVec.ofNat 5 (r - 0x8a0))) := by
  rw [ofRawId?_ge_0x8a0 r hlo]; simp [hhi]

private theorem ofRawId?_cryptoSha2Reg (r : Nat) (hlo : 0x8c0 ≤ r) (hhi : r < 0x8e0) :
    ofRawId? r = some (.cryptoSha2Reg (BitVec.ofNat 5 (r - 0x8c0))) := by
  rw [ofRawId?_ge_0x8a0 r (by omega)]
  have h1 : ¬(r < 0x8c0) := by omega
  simp [h1, hhi]

private theorem ofRawId?_cryptoSha3Reg (r : Nat) (hlo : 0x8e0 ≤ r) (hhi : r < 0x8e8) :
    ofRawId? r = some (.cryptoSha3Reg (BitVec.ofNat 3 (r - 0x8e0))) := by
  rw [ofRawId?_ge_0x8a0 r (by omega)]
  have h1 : ¬(r < 0x8c0) := by omega
  have h2 : ¬(r < 0x8e0) := by omega
  simp [h1, h2, hhi]

private theorem ofRawId?_cryptoSha512Reg3 (r : Nat) (hlo : 0x8ec ≤ r) (hhi : r < 0x8f0) :
    ofRawId? r = some (.cryptoSha512Reg3 (BitVec.ofNat 2 (r - 0x8ec))) := by
  rw [ofRawId?_ge_0x8a0 r (by omega)]
  have h1 : ¬(r < 0x8c0) := by omega
  have h2 : ¬(r < 0x8e0) := by omega
  have h3 : ¬(r < 0x8e8) := by omega
  have h4 : (r == 0x8e8) = false := by simp; omega
  have h5 : ¬(r < 0x8ec) := by omega
  simp [h1, h2, h3, h4, h5, hhi]

private theorem ofRawId?_threeDiff (r : Nat) (hlo : 0x900 ≤ r) (hhi : r < 0xa00) :
    ofRawId? r = some (.threeDiff ((r - 0x900) / 128 == 1) (((r - 0x900) / 64) % 2 == 1)
      (BitVec.ofNat 2 (((r - 0x900) / 16) % 4)) (BitVec.ofNat 4 ((r - 0x900) % 16))) := by
  rw [ofRawId?_ge_0x900 r hlo]; simp [hhi]

private theorem ofRawId?_simdLaneInsert (r : Nat) (hlo : 0xa00 ≤ r) (hhi : r < 0xa40) :
    ofRawId? r = some (.simdLaneInsert (wOfNat ((r - 0xa00) / 16))
      (BitVec.ofNat 4 ((r - 0xa00) % 16))) := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  simp [h1, hhi]

private theorem ofRawId?_simdLaneExtract (r : Nat) (hlo : 0xa40 ≤ r) (hhi : r < 0xa80) :
    ofRawId? r = some (.simdLaneExtract (wOfNat ((r - 0xa40) / 16))
      (BitVec.ofNat 4 ((r - 0xa40) % 16))) := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  have h2 : ¬(r < 0xa40) := by omega
  simp [h1, h2, hhi]

private theorem ofRawId?_simdDeinterleave (r : Nat) (hlo : 0xb00 ≤ r) (hhi : r < 0xb80) :
    ofRawId? r = some (.simdDeinterleave ((r - 0xb00) / 64 == 1)
      (BitVec.ofNat 2 (((r - 0xb00) / 16) % 4)) (BitVec.ofNat 2 (((r - 0xb00) / 4) % 4))
      (BitVec.ofNat 2 ((r - 0xb00) % 4))) := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  have h2 : ¬(r < 0xa40) := by omega
  have h3 : ¬(r < 0xa80) := by omega
  have h4 : ¬(r < 0xb00) := by omega
  simp [h1, h2, h3, h4, hhi]

private theorem ofRawId?_simdInterleave (r : Nat) (hlo : 0xb80 ≤ r) (hhi : r < 0xc00) :
    ofRawId? r = some (.simdInterleave ((r - 0xb80) / 64 == 1)
      (BitVec.ofNat 2 (((r - 0xb80) / 16) % 4)) (BitVec.ofNat 2 (((r - 0xb80) / 4) % 4))
      (BitVec.ofNat 2 ((r - 0xb80) % 4))) := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  have h2 : ¬(r < 0xa40) := by omega
  have h3 : ¬(r < 0xa80) := by omega
  have h4 : ¬(r < 0xb00) := by omega
  have h5 : ¬(r < 0xb80) := by omega
  simp [h1, h2, h3, h4, h5, hhi]

private theorem ofRawId?_insDup (r : Nat) (hlo : 0x1000 ≤ r) (hhi : r < 0x1800) :
    ofRawId? r = some (.insDup ((r - 0x1000) / 1024 == 1) (((r - 0x1000) / 512) % 2 == 1)
      (BitVec.ofNat 5 (((r - 0x1000) / 16) % 32)) (BitVec.ofNat 4 ((r - 0x1000) % 16))) := by
  rw [ofRawId?_ge_0x1000 r hlo]; simp [hhi]

private theorem ofRawId?_immShift (r : Nat) (hlo : 0x4000 ≤ r) (hhi : r < 0x8000) :
    ofRawId? r = some (.immShift ((r - 0x4000) / 8192 == 1) (((r - 0x4000) / 4096) % 2 == 1)
      (BitVec.ofNat 4 (((r - 0x4000) / 256) % 16)) (BitVec.ofNat 3 (((r - 0x4000) / 32) % 8))
      (BitVec.ofNat 5 ((r - 0x4000) % 32))) := by
  rw [ofRawId?_ge_0x1000 r (by omega)]
  have h12 : ¬(r < 0x1800) := by omega
  have h12a : ¬(r < 0x1900) := by omega
  have h12b : ¬(r < 0x1a00) := by omega
  have h12c : ¬(r < 0x2000) := by omega
  have h12d : ¬(r < 0x2400) := by omega
  have h13 : ¬(r < 0x4000) := by omega
  simp [h12, h12a, h12b, h12c, h12d, h13, hhi]

private theorem ofRawId?_modImmRmw (r : Nat) (hlo : 0x8000 ≤ r) (hhi : r < 0xc000) :
    ofRawId? r = some (.modImmRmw ((r - 0x8000) / 8192 == 1) (((r - 0x8000) / 4096) % 2 == 1)
      (BitVec.ofNat 4 (((r - 0x8000) / 256) % 16)) (BitVec.ofNat 8 ((r - 0x8000) % 256))) := by
  rw [ofRawId?_ge_0x1000 r (by omega)]
  have h12 : ¬(r < 0x1800) := by omega
  have h12a : ¬(r < 0x1900) := by omega
  have h12b : ¬(r < 0x1a00) := by omega
  have h12c : ¬(r < 0x2000) := by omega
  have h12d : ¬(r < 0x2400) := by omega
  have h13 : ¬(r < 0x4000) := by omega
  have h14 : ¬(r < 0x8000) := by omega
  simp [h12, h12a, h12b, h12c, h12d, h13, h14, hhi]

private theorem ofRawId?_fcvtIntF64 (r : Nat) (hlo : 0x140 ≤ r) (hhi : r < 0x150) :
    ofRawId? r = some (.fcvtIntF64 ((r - 0x140) / 8 == 1) (((r - 0x140) / 4) % 2 == 1)
      (BitVec.ofNat 2 ((r - 0x140) % 4))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : r < 0x200 := by omega
  have h3 : ¬(r < 0x140) := by omega
  simp [ofRawId?, h1, h2, h3, hhi]

private theorem ofRawId?_frintF64 (r : Nat) (hlo : 0x150 ≤ r) (hhi : r < 0x158) :
    ofRawId? r = some (.frintF64 (BitVec.ofNat 3 (r - 0x150))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : r < 0x200 := by omega
  have h3 : ¬(r < 0x140) := by omega
  have h4 : ¬(r < 0x150) := by omega
  simp [ofRawId?, h1, h2, h3, h4, hhi]

private theorem ofRawId?_fcmpF64 (r : Nat) (hlo : 0x158 ≤ r) (hhi : r < 0x15c) :
    ofRawId? r = some (.fcmpF64 ((r - 0x158) / 2 == 1) ((r - 0x158) % 2 == 1)) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : r < 0x200 := by omega
  have h3 : ¬(r < 0x140) := by omega
  have h4 : ¬(r < 0x150) := by omega
  have h5 : ¬(r < 0x158) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, hhi]

private theorem ofRawId?_fpFixedToF64 (r : Nat) (hlo : 0xc00 ≤ r) (hhi : r < 0xd00) :
    ofRawId? r = some (.fpFixedToF64 ((r - 0xc00) / 128 == 1) (((r - 0xc00) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0xc00) % 64))) := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  have h2 : ¬(r < 0xa40) := by omega
  have h3 : ¬(r < 0xa80) := by omega
  have h4 : ¬(r < 0xb00) := by omega
  have h5 : ¬(r < 0xb80) := by omega
  have h6 : ¬(r < 0xc00) := by omega
  simp [h1, h2, h3, h4, h5, h6, hhi]

private theorem ofRawId?_fcvtzFixedF64 (r : Nat) (hlo : 0xd00 ≤ r) (hhi : r < 0xe00) :
    ofRawId? r = some (.fcvtzFixedF64 ((r - 0xd00) / 128 == 1) (((r - 0xd00) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0xd00) % 64))) := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  have h2 : ¬(r < 0xa40) := by omega
  have h3 : ¬(r < 0xa80) := by omega
  have h4 : ¬(r < 0xb00) := by omega
  have h5 : ¬(r < 0xb80) := by omega
  have h6 : ¬(r < 0xc00) := by omega
  have h7 : ¬(r < 0xd00) := by omega
  simp [h1, h2, h3, h4, h5, h6, h7, hhi]

private theorem ofRawId?_fp2Op (r : Nat) (hlo : 0x160 ≤ r) (hhi : r < 0x180) :
    ofRawId? r = some (.fp2Op ((r - 0x160) / 16 == 1) (BitVec.ofNat 4 ((r - 0x160) % 16))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : r < 0x200 := by omega
  have h3 : ¬(r < 0x140) := by omega
  have h4 : ¬(r < 0x150) := by omega
  have h5 : ¬(r < 0x158) := by omega
  have h6 : ¬(r < 0x15c) := by omega
  have h7 : ¬(r < 0x160) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, h6, h7, hhi]

private theorem ofRawId?_fcvtIntF32 (r : Nat) (hlo : 0x190 ≤ r) (hhi : r < 0x1a0) :
    ofRawId? r = some (.fcvtIntF32 ((r - 0x190) / 8 == 1) (((r - 0x190) / 4) % 2 == 1)
      (BitVec.ofNat 2 ((r - 0x190) % 4))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : r < 0x200 := by omega
  have h3 : ¬(r < 0x140) := by omega
  have h4 : ¬(r < 0x150) := by omega
  have h5 : ¬(r < 0x158) := by omega
  have h6 : ¬(r < 0x15c) := by omega
  have h7 : ¬(r < 0x160) := by omega
  have h8 : ¬(r < 0x180) := by omega
  have h9 : ¬(r < 0x188) := by omega
  have h10 : ¬(r < 0x190) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hhi]

private theorem ofRawId?_frintF32 (r : Nat) (hlo : 0x1a0 ≤ r) (hhi : r < 0x1a8) :
    ofRawId? r = some (.frintF32 (BitVec.ofNat 3 (r - 0x1a0))) := by
  have h1 : ¬(r < 0x100) := by omega
  have h2 : r < 0x200 := by omega
  have h3 : ¬(r < 0x140) := by omega
  have h4 : ¬(r < 0x150) := by omega
  have h5 : ¬(r < 0x158) := by omega
  have h6 : ¬(r < 0x15c) := by omega
  have h7 : ¬(r < 0x160) := by omega
  have h8 : ¬(r < 0x180) := by omega
  have h9 : ¬(r < 0x188) := by omega
  have h10 : ¬(r < 0x190) := by omega
  have h11 : ¬(r < 0x1a0) := by omega
  simp [ofRawId?, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hhi]

private theorem ofRawId?_fmovImm (r : Nat) (hlo : 0xe00 ≤ r) (hhi : r < 0x1000) :
    ofRawId? r = some (.fmovImm ((r - 0xe00) / 256 == 1) (BitVec.ofNat 8 ((r - 0xe00) % 256))) := by
  rw [ofRawId?_ge_0x900 r (by omega)]
  have h1 : ¬(r < 0xa00) := by omega
  have h2 : ¬(r < 0xa40) := by omega
  have h3 : ¬(r < 0xa80) := by omega
  have h4 : ¬(r < 0xb00) := by omega
  have h5 : ¬(r < 0xb80) := by omega
  have h6 : ¬(r < 0xc00) := by omega
  have h7 : ¬(r < 0xd00) := by omega
  have h8 : ¬(r < 0xe00) := by omega
  simp [h1, h2, h3, h4, h5, h6, h7, h8, hhi]

private theorem ofRawId?_fpFixedToF32 (r : Nat) (hlo : 0x1800 ≤ r) (hhi : r < 0x1900) :
    ofRawId? r = some (.fpFixedToF32 ((r - 0x1800) / 128 == 1) (((r - 0x1800) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0x1800) % 64))) := by
  rw [ofRawId?_ge_0x1000 r (by omega)]
  have h12 : ¬(r < 0x1800) := by omega
  simp [h12, hhi]

private theorem ofRawId?_fcvtzFixedF32 (r : Nat) (hlo : 0x1900 ≤ r) (hhi : r < 0x1a00) :
    ofRawId? r = some (.fcvtzFixedF32 ((r - 0x1900) / 128 == 1) (((r - 0x1900) / 64) % 2 == 1)
      (BitVec.ofNat 6 ((r - 0x1900) % 64))) := by
  rw [ofRawId?_ge_0x1000 r (by omega)]
  have h12 : ¬(r < 0x1800) := by omega
  have h12a : ¬(r < 0x1900) := by omega
  simp [h12, h12a, hhi]

private theorem ofRawId?_fccmp (r : Nat) (hlo : 0x2000 ≤ r) (hhi : r < 0x2400) :
    ofRawId? r = some (.fccmp ((r - 0x2000) / 512 == 1)
      (BitVec.ofNat 4 (((r - 0x2000) / 32) % 16))
      (((r - 0x2000) / 16) % 2 == 1)
      (BitVec.ofNat 4 ((r - 0x2000) % 16))) := by
  rw [ofRawId?_ge_0x1000 r (by omega)]
  have h12 : ¬(r < 0x1800) := by omega
  have h12a : ¬(r < 0x1900) := by omega
  have h12b : ¬(r < 0x1a00) := by omega
  have h12c : ¬(r < 0x2000) := by omega
  simp [h12, h12a, h12b, h12c, hhi]

@[simp] public theorem ofRawId?_toRawId (k : SimdRawKey) :
    ofRawId? k.toRawId = some k := by
  cases k with
  | scalarToV128 w => cases w <;> rfl
  | v128ToScalar w => cases w <;> rfl
  | simdReplicate q size =>
      cases q <;>
        (have hs := size.isLt;
         rcases (by omega : size.toNat = 0 ∨ size.toNat = 1 ∨ size.toNat = 2 ∨ size.toNat = 3) with
           h | h | h | h <;>
           (have hbv : size = BitVec.ofNat 2 _ := (bv_ofNat_eq size _ h.symm).symm;
            rw [hbv]; rfl))
  | fmovWFromS | fmovXFromD | fmovXFromVD1 | fmovSFromW | fmovDFromX | fmovVD1FromX
  | fmovSFromS | fmovDFromD | preserveLow64
  | fmulF32 | fmulF64 | fnegF32 | fnegF64 | fmovF32 | fmovF64
  | faddF64 | fsubF64 | scvtfF64S32 | scvtfF64S64
  | fmovZero | fmovVD1Zero | fabsF32 | fabsF64 | fsqrtF32 | fcvt32To64 | fcvt64To32
  | scvtfF32S32 | scvtfF32S64 | fabdF32 | fabdF64
  | ucvtfF32U32 | ucvtfF32U64 | ucvtfF64U32 | ucvtfF64U64 | addpScalar | cryptoSha512Reg2 =>
      rfl
  | fcvtIntF64 sf unsigned rmode =>
      have hr := rmode.isLt
      cases sf <;> cases unsigned <;>
        (rw [ofRawId?_fcvtIntF64 _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fcvtIntF64.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | frintF64 opc3 =>
      have ho := opc3.isLt
      rw [ofRawId?_frintF64 _ (by simp [toRawId]; try omega) (by simp [toRawId]; omega)]
      simp only [Option.some.injEq, SimdRawKey.frintF64.injEq]
      apply bv_ofNat_eq; simp [toRawId]; try omega
  | fcmpF64 withZero signalNaN =>
      cases withZero <;> cases signalNaN <;> rfl
  | fp2Op isF64 opcode =>
      have ho := opcode.isLt
      cases isF64 <;>
        (rw [ofRawId?_fp2Op _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fp2Op.injEq];
         refine ⟨?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | fp3Op isF64 o1 o0 =>
      cases isF64 <;> cases o1 <;> cases o0 <;> rfl
  | fcvta isF64 sf unsigned =>
      cases isF64 <;> cases sf <;> cases unsigned <;> rfl
  | fcvtIntF32 sf unsigned rmode =>
      have hr := rmode.isLt
      cases sf <;> cases unsigned <;>
        (rw [ofRawId?_fcvtIntF32 _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fcvtIntF32.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | frintF32 opc3 =>
      have ho := opc3.isLt
      rw [ofRawId?_frintF32 _ (by simp [toRawId]; try omega) (by simp [toRawId]; omega)]
      simp only [Option.some.injEq, SimdRawKey.frintF32.injEq]
      apply bv_ofNat_eq; simp [toRawId]; try omega
  | fcmpF32 withZero signalNaN =>
      cases withZero <;> cases signalNaN <;> rfl
  | simdIntToFpScalar unsigned is64 =>
      cases unsigned <;> cases is64 <;> rfl
  | simdFpToIntScalar unsigned is64 =>
      cases unsigned <;> cases is64 <;> rfl
  | fpFixedToF64 sf unsigned scale =>
      have hs := scale.isLt
      cases sf <;> cases unsigned <;>
        (rw [ofRawId?_fpFixedToF64 _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fpFixedToF64.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | fcvtzFixedF64 sf unsigned scale =>
      have hs := scale.isLt
      cases sf <;> cases unsigned <;>
        (rw [ofRawId?_fcvtzFixedF64 _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fcvtzFixedF64.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | fmovImm isF64 imm8 =>
      have hi := imm8.isLt
      cases isF64 <;>
        (rw [ofRawId?_fmovImm _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fmovImm.injEq];
         refine ⟨?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | fpFixedToF32 sf unsigned scale =>
      have hs := scale.isLt
      cases sf <;> cases unsigned <;>
        (rw [ofRawId?_fpFixedToF32 _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fpFixedToF32.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | fcvtzFixedF32 sf unsigned scale =>
      have hs := scale.isLt
      cases sf <;> cases unsigned <;>
        (rw [ofRawId?_fcvtzFixedF32 _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fcvtzFixedF32.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | fccmp isF64 cond signalNaN nzcv =>
      have hc := cond.isLt; have hn := nzcv.isLt
      cases isF64 <;> cases signalNaN <;>
        (rw [ofRawId?_fccmp _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.fccmp.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | threeSame q u size opcode =>
      have hs := size.isLt; have ho := opcode.isLt
      cases q <;> cases u <;>
        (rw [ofRawId?_three _ (by simp [toRawId, boolToNat]; omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.threeSame.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; omega)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | twoRegMisc q u size opcode =>
      have hs := size.isLt; have ho := opcode.isLt
      cases q <;> cases u <;>
        (rw [ofRawId?_two _ (by simp [toRawId, boolToNat]; omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.twoRegMisc.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; omega)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | acrossLanes q u size opcode =>
      have hs := size.isLt; have ho := opcode.isLt
      cases q <;> cases u <;>
        (rw [ofRawId?_across _ (by simp [toRawId, boolToNat]; omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.acrossLanes.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; omega)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | permute q size opcode =>
      have hs := size.isLt; have ho := opcode.isLt
      cases q <;>
        (rw [ofRawId?_perm _ (by simp [toRawId, boolToNat]; omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.permute.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; omega)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | ext q imm4 =>
      have hi := imm4.isLt
      cases q <;>
        (rw [ofRawId?_ext _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.ext.injEq];
         refine ⟨?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | tbl q len isTbx =>
      have hl := len.isLt
      cases q <;> cases isTbx <;>
        (rw [ofRawId?_tbl _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.tbl.injEq];
         refine ⟨?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | dupScalar imm5 =>
      have hi := imm5.isLt
      rw [ofRawId?_dupScalar _ (by simp [toRawId]) (by simp [toRawId]; omega)]
      simp only [Option.some.injEq, SimdRawKey.dupScalar.injEq]
      apply bv_ofNat_eq; simp [toRawId]
  | cryptoSha2Reg opcode =>
      have ho := opcode.isLt
      rw [ofRawId?_cryptoSha2Reg _ (by simp [toRawId]) (by simp [toRawId]; omega)]
      simp only [Option.some.injEq, SimdRawKey.cryptoSha2Reg.injEq]
      apply bv_ofNat_eq; simp [toRawId]
  | cryptoSha3Reg opcode =>
      have ho := opcode.isLt
      rw [ofRawId?_cryptoSha3Reg _ (by simp [toRawId]) (by simp [toRawId]; omega)]
      simp only [Option.some.injEq, SimdRawKey.cryptoSha3Reg.injEq]
      apply bv_ofNat_eq; simp [toRawId]
  | cryptoSha512Reg3 opcode =>
      have ho := opcode.isLt
      rw [ofRawId?_cryptoSha512Reg3 _ (by simp [toRawId]) (by simp [toRawId]; omega)]
      simp only [Option.some.injEq, SimdRawKey.cryptoSha512Reg3.injEq]
      apply bv_ofNat_eq; simp [toRawId]
  | threeDiff q u size opcode =>
      have hs := size.isLt; have ho := opcode.isLt
      cases q <;> cases u <;>
        (rw [ofRawId?_threeDiff _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.threeDiff.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | simdLaneInsert w idx =>
      have hi := idx.isLt
      cases w <;>
        (rw [ofRawId?_simdLaneInsert _ (by simp [toRawId, wToNat]; try omega)
            (by simp [toRawId, wToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.simdLaneInsert.injEq];
         refine ⟨?_, ?_⟩
         · simp only [toRawId, wToNat]
           have hdiv : ∀ k : Nat, (0xa00 + k * 16 + idx.toNat - 0xa00) / 16 = k := fun k => by omega
           first
           | (rw [show (0xa00 + 0 * 16 + idx.toNat - 0xa00) / 16 = 0 by omega]; rfl)
           | (rw [show (0xa00 + 1 * 16 + idx.toNat - 0xa00) / 16 = 1 by omega]; rfl)
           | (rw [show (0xa00 + 2 * 16 + idx.toNat - 0xa00) / 16 = 2 by omega]; rfl)
           | (rw [show (0xa00 + 3 * 16 + idx.toNat - 0xa00) / 16 = 3 by omega]; rfl)
         · apply bv_ofNat_eq; simp [toRawId, wToNat]; omega)
  | simdLaneExtract w idx =>
      have hi := idx.isLt
      cases w <;>
        (rw [ofRawId?_simdLaneExtract _ (by simp [toRawId, wToNat]; try omega)
            (by simp [toRawId, wToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.simdLaneExtract.injEq];
         refine ⟨?_, ?_⟩
         · simp only [toRawId, wToNat]
           first
           | (rw [show (0xa40 + 0 * 16 + idx.toNat - 0xa40) / 16 = 0 by omega]; rfl)
           | (rw [show (0xa40 + 1 * 16 + idx.toNat - 0xa40) / 16 = 1 by omega]; rfl)
           | (rw [show (0xa40 + 2 * 16 + idx.toNat - 0xa40) / 16 = 2 by omega]; rfl)
           | (rw [show (0xa40 + 3 * 16 + idx.toNat - 0xa40) / 16 = 3 by omega]; rfl)
         · apply bv_ofNat_eq; simp [toRawId, wToNat]; omega)
  | simdDeinterleave q size selemSub2 regIdx =>
      have hs := size.isLt; have he := selemSub2.isLt; have hr := regIdx.isLt
      cases q <;>
        (rw [ofRawId?_simdDeinterleave _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.simdDeinterleave.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | simdInterleave q size selemSub2 chunkIdx =>
      have hs := size.isLt; have he := selemSub2.isLt; have hc := chunkIdx.isLt
      cases q <;>
        (rw [ofRawId?_simdInterleave _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.simdInterleave.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | insDup q op imm5 imm4 =>
      have h5 := imm5.isLt; have h4 := imm4.isLt
      cases q <;> cases op <;>
        (rw [ofRawId?_insDup _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.insDup.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | immShift q op immh immb opcode =>
      have hh := immh.isLt; have hb := immb.isLt; have ho := opcode.isLt
      cases q <;> cases op <;>
        (rw [ofRawId?_immShift _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.immShift.injEq];
         refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))
  | modImmRmw q op cmode imm8 =>
      have hc := cmode.isLt; have hi := imm8.isLt
      cases q <;> cases op <;>
        (rw [ofRawId?_modImmRmw _ (by simp [toRawId, boolToNat]; try omega)
            (by simp [toRawId, boolToNat]; omega)];
         simp only [Option.some.injEq, SimdRawKey.modImmRmw.injEq];
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
           first | (simp [toRawId, boolToNat]; (try omega); done)
                 | (apply bv_ofNat_eq; simp [toRawId, boolToNat]; omega))

public theorem toRawId_ge_0x100 (k : SimdRawKey) : 0x100 ≤ k.toRawId := by
  dsimp only [RawId]
  cases k with
  | scalarToV128 w => cases w <;> decide
  | v128ToScalar w => cases w <;> decide
  | fmovWFromS | fmovXFromD | fmovXFromVD1 | fmovSFromW | fmovDFromX | fmovVD1FromX
  | fmovSFromS | fmovDFromD | preserveLow64
  | fmulF32 | fmulF64 | fnegF32 | fnegF64 | fmovF32 | fmovF64
  | faddF64 | fsubF64 | scvtfF64S32 | scvtfF64S64
  | fmovZero | fmovVD1Zero | fabsF32 | fabsF64 | fsqrtF32 | fcvt32To64 | fcvt64To32
  | scvtfF32S32 | scvtfF32S64 | fabdF32 | fabdF64
  | ucvtfF32U32 | ucvtfF32U64 | ucvtfF64U32 | ucvtfF64U64 | addpScalar | cryptoSha512Reg2 =>
      decide
  | fcvtIntF64 sf unsigned _ | fcvtIntF32 sf unsigned _
  | fpFixedToF64 sf unsigned _ | fcvtzFixedF64 sf unsigned _
  | fpFixedToF32 sf unsigned _ | fcvtzFixedF32 sf unsigned _ =>
      cases sf <;> cases unsigned <;> simp [toRawId, boolToNat] <;> omega
  | frintF64 _ | frintF32 _ =>
      simp [toRawId] <;> omega
  | fcmpF64 withZero signalNaN | fcmpF32 withZero signalNaN
  | simdIntToFpScalar withZero signalNaN | simdFpToIntScalar withZero signalNaN =>
      cases withZero <;> cases signalNaN <;> decide
  | fp2Op isF64 _ | fmovImm isF64 _ =>
      cases isF64 <;> simp [toRawId, boolToNat] <;> omega
  | fp3Op isF64 o1 o0 =>
      cases isF64 <;> cases o1 <;> cases o0 <;> decide
  | fcvta isF64 sf unsigned =>
      cases isF64 <;> cases sf <;> cases unsigned <;> decide
  | fccmp isF64 _ signalNaN _ =>
      cases isF64 <;> cases signalNaN <;> simp [toRawId, boolToNat] <;> omega
  | simdReplicate q _ | permute q _ _ | ext q _
  | simdDeinterleave q _ _ _ | simdInterleave q _ _ _ =>
      cases q <;> simp [toRawId, boolToNat] <;> omega
  | dupScalar _ | cryptoSha2Reg _ | cryptoSha3Reg _ | cryptoSha512Reg3 _ =>
      simp [toRawId] <;> omega
  | simdLaneInsert w _ | simdLaneExtract w _ =>
      cases w <;> simp [toRawId, wToNat] <;> omega
  | threeSame q u _ _ | twoRegMisc q u _ _ | acrossLanes q u _ _ | threeDiff q u _ _ =>
      cases q <;> cases u <;> simp [toRawId, boolToNat] <;> omega
  | tbl q _ isTbx =>
      cases q <;> cases isTbx <;> simp [toRawId, boolToNat] <;> omega
  | insDup q op _ _ | immShift q op _ _ _ | modImmRmw q op _ _ =>
      cases q <;> cases op <;> simp [toRawId, boolToNat] <;> omega

public theorem ofRawId?_lt_0x100 {r : RawId} (h : r < 0x100) : ofRawId? r = none := by
  simp [ofRawId?, h]

end SimdRawKey

/-! ## 2. Per-Family Admission Predicates & Metadata -/

/-- Valid non-faulting `SimdThreeSame` encodings admitted by `Arm64RawSimd`.
    Excludes legacy ID `11` (`SQADD.16B`, `opcode = 1`). -/
@[expose] public def simdThreeSameValid (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  if opcode == 0b00011#5 then true
  else if opcode == 0b00101#5 then u && size != 0b11#2
  else if opcode == 0b00110#5 || opcode == 0b00111#5 ||
          opcode == 0b01000#5 || opcode == 0b10000#5 ||
          opcode == 0b10001#5 then
    !(size == 0b11#2 && !q)
  else if opcode == 0b01100#5 || opcode == 0b01101#5 then
    size != 0b11#2
  else if opcode == 0b10010#5 || opcode == 0b10100#5 || opcode == 0b10101#5 then
    size != 0b11#2
  else if opcode == 0b10011#5 then
    (!u && size != 0b11#2) || (u && size == 0b00#2)
  else if opcode == 0b10110#5 then
    size == 0b01#2 || size == 0b10#2
  else if opcode == 0b10111#5 then
    !u && !(size == 0b11#2 && !q)
  else false

/-- `FEAT_DIT` timing class for `SimdThreeSame`, matching `Arm64.isDitCovered` bit-for-bit. -/
@[expose] public def simdThreeSameTiming (size : BitVec 2) (opcode : BitVec 5) : RawTiming :=
  if opcode == 0b00001#5 || (opcode == 0b00010#5 && size != 0b11#2) ||
     opcode == 0b00101#5 || opcode == 0b01001#5 || opcode == 0b01011#5 then
    .leakInputs
  else .ditSafe

/-- Whether a `SimdThreeSame` encoding reads its destination `Vd` (`BSL`/`BIT`/`BIF`, `MLA`/`MLS`). -/
@[expose] public def simdThreeSameReadsRd (u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  (opcode == 0b00011#5 && u && size != 0b00#2) || opcode == 0b10010#5

/-- Valid non-faulting `SimdTwoRegMisc` encodings admitted by `Arm64RawSimd`.
    Excludes legacy ID `6` (`CNT.16B`: `q = true, u = false, size = 0, opcode = 5`). -/
@[expose] public def simdTwoRegMiscValid (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  if opcode == 0b00000#5 then (!u && size != 0b11#2) || (u && size.toNat < 2)
  else if opcode == 0b00001#5 then !u && size == 0b00#2
  else if opcode == 0b00101#5 then size == 0b00#2 && (u || !q)
  else if opcode == 0b01000#5 || opcode == 0b01001#5 || opcode == 0b01011#5 then
    !(size == 0b11#2 && !q)
  else if opcode == 0b01010#5 then !u && !(size == 0b11#2 && !q)
  else if opcode == 0b01111#5 then size.getLsbD 1 && !(size == 0b11#2 && !q)
  else if opcode == 0b10010#5 then !u && size != 0b11#2
  else false

/-- `FEAT_DIT` timing class for `SimdTwoRegMisc`, matching `Arm64.simdTwoRegMiscIsFp` (`FABS`/`FNEG`). -/
@[expose] public def simdTwoRegMiscTiming (size : BitVec 2) (opcode : BitVec 5) : RawTiming :=
  if opcode == 0b01111#5 && size.getLsbD 1 then .varTime else .ditSafe

/-- Whether a valid `SimdTwoRegMisc` encoding reads its destination register `Vd` (`XTN2`). -/
@[expose] public def simdTwoRegMiscReadsRd (q : Bool) (opcode : BitVec 5) : Bool :=
  q && opcode == 0b10010#5

/-- Valid non-faulting `SimdDupScalar` encoding (`imm5[3:0] ≠ 0`). -/
@[expose] public def simdDupScalarValid (imm5 : BitVec 5) : Bool :=
  imm5.extractLsb' 0 4 != 0#4

/-- Valid `FEAT_SHA1`/`FEAT_SHA256` 2-register SHA encodings (`SHA1H`, `SHA1SU1`, `SHA256SU0`). -/
@[expose] public def cryptoSha2RegValid (opcode : BitVec 5) : Bool :=
  opcode == 0#5 || opcode == 1#5 || opcode == 2#5

/-- Whether a valid `cryptoSha2Reg` encoding reads its destination register `Vd` (`SHA1SU1`, `SHA256SU0`). -/
@[expose] public def cryptoSha2RegReadsRd (opcode : BitVec 5) : Bool :=
  opcode != 0#5

/-- Valid `FEAT_SHA1`/`FEAT_SHA256` 3-register SHA encodings in `Arm64RawSimd`
    (excludes legacy ID `5` `SHA256H`, `opcode = 4`, and undefined `opcode = 7`). -/
@[expose] public def cryptoSha3RegValid (opcode : BitVec 3) : Bool :=
  opcode != 4#3 && opcode != 7#3

/-- Whether a `cryptoSha512Reg3` encoding reads its destination register `Vd`
    (`SHA512H`, `SHA512H2`, `SHA512SU1`; `RAX1` (`opcode = 3`) does not). -/
@[expose] public def cryptoSha512Reg3ReadsRd (opcode : BitVec 2) : Bool :=
  opcode != 3#2

/-- Whether a valid `SimdThreeDiff` encoding reads its destination register `Vd`
    (`ADDHN2`/`RADDHN2`/`SUBHN2`/`RSUBHN2`, `SABAL`/`UABAL`, `SMLAL`/`UMLAL`, `SMLSL`/`UMLSL`). -/
@[expose] public def simdThreeDiffReadsRd (q : Bool) (opcode : BitVec 4) : Bool :=
  (q && (opcode == 4#4 || opcode == 6#4)) ||
    opcode == 5#4 || opcode == 8#4 || opcode == 10#4

/-- Valid parameter tuple for table/rel-only `simdDeinterleave` / `simdInterleave` helpers. -/
@[expose] public def simdMultiStructValid (q : Bool) (size : BitVec 2)
    (selemSub2 idx : BitVec 2) : Bool :=
  !(size == 3#2 && !q) && selemSub2.toNat < 3 && idx.toNat < selemSub2.toNat + 2

/-- True when a `.ditSafe` `Arm64RawSimd` island leaves `s.fpsr` unchanged under `execInstPure`
    (false for `SQDMULH`/`SQRDMULH`, `opcode = 22`, which is `FEAT_DIT` constant-time yet
    sets sticky `FPSR.QC` on saturation). -/
@[expose] public def arm64RawSimdPreservesFpsr (r : RawId) : Bool :=
  match SimdRawKey.ofRawId? r with
  | some (.threeSame _ _ _ opcode) => opcode != 0b10110#5
  | _ => true

/-- Valid `.ditSafe` non-faulting `SimdAcrossLanes` encodings admitted by `Arm64RawSimd`. -/
@[expose] public def simdAcrossLanesValid (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  size != 0b11#2 && !(size == 0b10#2 && !q) &&
  (opcode == 0b00011#5 || opcode == 0b01010#5 || opcode == 0b11010#5 ||
   (!u && opcode == 0b11011#5))

/-- Valid `.ditSafe` non-faulting `SimdPermute` encodings (`UZP1`/`TRN1`/`ZIP1`/`UZP2`/`TRN2`/`ZIP2`). -/
@[expose] public def simdPermuteValid (q : Bool) (size : BitVec 2) (opcode : BitVec 3) : Bool :=
  (opcode == 0b001#3 || opcode == 0b010#3 || opcode == 0b011#3 ||
   opcode == 0b101#3 || opcode == 0b110#3 || opcode == 0b111#3) &&
  !(size == 0b11#2 && !q)

/-- Valid `.ditSafe` non-faulting `SimdExt` encodings. -/
@[expose] public def simdExtValid (q : Bool) (imm4 : BitVec 4) : Bool :=
  q || !imm4.getLsbD 3

/-- Consecutive table-register locations `V[rn], ..., V[rn + len]` (mod 32) for `TBL`/`TBX`. -/
@[expose] public def simdTblRegs (rn : VReg) (len : BitVec 2) : List Arm64Loc :=
  match len with
  | 0#2 => [Arm64Loc.ofVReg rn]
  | 1#2 => [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg (rn + 1#5)]
  | 2#2 => [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg (rn + 1#5), Arm64Loc.ofVReg (rn + 2#5)]
  | _   => [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg (rn + 1#5),
            Arm64Loc.ofVReg (rn + 2#5), Arm64Loc.ofVReg (rn + 3#5)]

/-- Non-faulting `SimdInsDup` sub-kinds matching `Arm64.execInstPure`. -/
public inductive SimdInsDupKind where
  | dupGpr
  | dupElem
  | insGpr
  | umov
  | smov
  | insElem
  deriving Repr

@[expose] public section
deriving instance DecidableEq for SimdInsDupKind
end

/-- Lane width (`8`, `16`, `32`, or `64`) extracted from `SimdInsDup`'s `imm5`. -/
@[expose] public def simdInsDupEsize (imm5 : BitVec 5) : Nat :=
  if (imm5.extractLsb' 0 1) == 1#1 then 8
  else if (imm5.extractLsb' 0 2) == 2#2 then 16
  else if (imm5.extractLsb' 0 3) == 4#3 then 32
  else 64

/-- Destination lane index extracted from `SimdInsDup`'s `imm5`. -/
@[expose] public def simdInsDupDstIdx (imm5 : BitVec 5) : Nat :=
  let esize := simdInsDupEsize imm5
  if esize == 8 then imm5.toNat >>> 1
  else if esize == 16 then imm5.toNat >>> 2
  else if esize == 32 then imm5.toNat >>> 3
  else imm5.toNat >>> 4

/-- Classify a non-faulting `SimdInsDup` encoding into its sub-kind, or `none` if `UNDEFINED`. -/
@[expose] public def simdInsDupKind? (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) :
    Option SimdInsDupKind :=
  if (imm5.extractLsb' 0 4) == 0#4 then none
  else
    let esize := simdInsDupEsize imm5
    if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then some .dupGpr
    else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then some .dupElem
    else if q && !op && imm4 == 0b0011#4 then some .insGpr
    else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then some .umov
    else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then some .smov
    else if q && op then some .insElem
    else none

/-- Valid `.ditSafe` non-faulting `SimdImmShift` (`immh ≠ 0`) integer shift encodings. -/
@[expose] public def simdImmShiftValid (q op : Bool) (immh : BitVec 4) (opc : BitVec 5) : Bool :=
  if immh == 0#4 then false
  else if !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q) then true
  else if opc == 0b10100#5 && !immh.getLsbD 3 then true
  else if (opc == 0b00000#5 || opc == 0b00010#5 ||
           opc == 0b00100#5 || opc == 0b00110#5) && !(immh.getLsbD 3 && !q) then true
  else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then true
  else if !op && (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3 then true
  else false

/-- Whether a valid `SimdImmShift` encoding reads its destination register `Vd`. -/
@[expose] public def simdImmShiftReadsRd (q op : Bool) (opc : BitVec 5) : Bool :=
  opc == 0b00010#5 || opc == 0b00110#5 ||
  (op && (opc == 0b01000#5 || opc == 0b01010#5)) ||
  (q && !op && (opc == 0b10000#5 || opc == 0b10001#5))

/-- Valid `.ditSafe` AdvSIMD read-modify-write modified-immediate encodings (`ORR`/`BIC` vector
    immediate, 16-bit and 32-bit lanes, `cmode = 0xx1` or `10x1`). -/
@[expose] public def simdModImmRmwValid (cmode : BitVec 4) : Bool :=
  (cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4

/-- Valid `FRINT*` 3-bit sub-opcode (`0..7` excluding `5` = `0b001101`, which is unmodeled/UNDEFINED). -/
@[expose] public def frintF64Valid (opc3 : BitVec 3) : Bool :=
  opc3 != 0b101#3

/-- Valid fixed-point conversion `scale` predicate (`sf = 1`, or `sf = 0 ∧ scale ≥ 32`). -/
@[expose] public def fpFixedConvScaleValid (sf : Bool) (scale : BitVec 6) : Bool :=
  sf || scale.getLsbD 5

/-- Valid 2-source scalar FP `opcode` (`0..8`: `FMUL`, `FDIV`, `FADD`, `FSUB`, `FMAX`, `FMIN`,
    `FMAXNM`, `FMINNM`, `FNMUL`). -/
@[expose] public def fp2OpValid (opcode : BitVec 4) : Bool :=
  decide (opcode ≤ 0b1000#4)

/-! ## 3. Metadata Table & Instruction Classifier -/

/-- Static metadata table mapping each `RawId ≥ 0x100` in `Arm64RawSimd` to
    `(RawEffect, RawTiming, retTys)`. Returns `none` for legacy IDs `< 0x100`. -/
@[expose] public def arm64RawSimdTable (r : RawId) :
    Option (RawEffect × RawTiming × List Ty) :=
  match SimdRawKey.ofRawId? r with
  | some (.scalarToV128 _) => some (.pureDet, .ditSafe, [.v128])
  | some (.v128ToScalar w) => some (.pureDet, .ditSafe, [.int w])
  | some (.simdReplicate _ _) => some (.pureDet, .ditSafe, [.v128])
  | some .fmovWFromS | some .fmovXFromD | some .fmovXFromVD1 =>
      some (.pureDet, .varTime, [.int .w64])
  | some .fmovSFromW | some .fmovDFromX | some .fmovVD1FromX
  | some .fmovSFromS | some .fmovDFromD
  | some .fmulF32 | some .fmulF64 | some .fnegF32 | some .fnegF64
  | some .fmovF32 | some .fmovF64
  | some .faddF64 | some .fsubF64 | some .scvtfF64S32 | some .scvtfF64S64
  | some .fmovZero | some .fmovVD1Zero | some .fabsF32 | some .fabsF64
  | some .fsqrtF32 | some .fcvt32To64 | some .fcvt64To32
  | some .scvtfF32S32 | some .scvtfF32S64 | some .fabdF32 | some .fabdF64
  | some (.simdIntToFpScalar _ _) | some (.simdFpToIntScalar _ _)
  | some .ucvtfF32U32 | some .ucvtfF32U64 | some .ucvtfF64U32 | some .ucvtfF64U64 =>
      some (.pureDet, .varTime, [.v128])
  | some (.fcvtIntF64 _ _ _) | some (.fcvtIntF32 _ _ _) | some (.fcvta _ _ _) =>
      some (.pureDet, .varTime, [.int .w64])
  | some (.frintF64 opc3) | some (.frintF32 opc3) =>
      if frintF64Valid opc3 then some (.pureDet, .varTime, [.v128]) else none
  | some (.fcmpF64 _ _) | some (.fcmpF32 _ _) | some (.fccmp _ _ _ _) =>
      some (.pureDet, .varTime, [.bool, .bool, .bool, .bool])
  | some (.fp2Op _ opcode) =>
      if fp2OpValid opcode then some (.pureDet, .varTime, [.v128]) else none
  | some (.fp3Op _ _ _) | some (.fmovImm _ _) =>
      some (.pureDet, .varTime, [.v128])
  | some (.fpFixedToF64 sf _ scale) | some (.fpFixedToF32 sf _ scale) =>
      if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.v128]) else none
  | some (.fcvtzFixedF64 sf _ scale) | some (.fcvtzFixedF32 sf _ scale) =>
      if fpFixedConvScaleValid sf scale then some (.pureDet, .varTime, [.int .w64]) else none
  | some .preserveLow64 =>
      some (.pureUndef, .ditSafe, [.v128])
  | some (.threeSame q u size opcode) =>
      if simdThreeSameValid q u size opcode then
        some (.pureDet, simdThreeSameTiming size opcode, [.v128])
      else none
  | some (.twoRegMisc q u size opcode) =>
      if simdTwoRegMiscValid q u size opcode then
        some (.pureDet, simdTwoRegMiscTiming size opcode, [.v128])
      else none
  | some (.acrossLanes q u size opcode) =>
      if simdAcrossLanesValid q u size opcode then
        some (.pureDet, .ditSafe, [.v128])
      else none
  | some (.permute q size opcode) =>
      if simdPermuteValid q size opcode then
        some (.pureDet, .ditSafe, [.v128])
      else none
  | some (.ext q imm4) =>
      if simdExtValid q imm4 then
        some (.pureDet, .ditSafe, [.v128])
      else none
  | some .addpScalar =>
      some (.pureDet, .ditSafe, [.v128])
  | some (.tbl _ _ _) =>
      some (.pureDet, .ditSafe, [.v128])
  | some (.dupScalar imm5) =>
      if simdDupScalarValid imm5 then some (.pureDet, .ditSafe, [.v128]) else none
  | some (.cryptoSha2Reg opcode) =>
      if cryptoSha2RegValid opcode then some (.pureDet, .ditSafe, [.v128]) else none
  | some (.cryptoSha3Reg opcode) =>
      if cryptoSha3RegValid opcode then some (.pureDet, .ditSafe, [.v128]) else none
  | some .cryptoSha512Reg2 =>
      some (.pureDet, .ditSafe, [.v128])
  | some (.cryptoSha512Reg3 _) =>
      some (.pureDet, .ditSafe, [.v128])
  | some (.threeDiff _ _ size opcode) =>
      if validSimdThreeDiff size opcode then some (.pureDet, .ditSafe, [.v128]) else none
  | some (.simdLaneInsert _ _) =>
      some (.pureDet, .ditSafe, [.v128])
  | some (.simdLaneExtract w _) =>
      some (.pureDet, .ditSafe, [.int w])
  | some (.simdDeinterleave q size selemSub2 regIdx) =>
      if simdMultiStructValid q size selemSub2 regIdx then
        some (.pureDet, .ditSafe, [.v128])
      else none
  | some (.simdInterleave q size selemSub2 chunkIdx) =>
      if simdMultiStructValid q size selemSub2 chunkIdx then
        some (.pureDet, .ditSafe, [.v128])
      else none
  | some (.insDup q op imm5 imm4) =>
      match simdInsDupKind? q op imm5 imm4 with
      | some .umov | some .smov => some (.pureDet, .ditSafe, [.int .w64])
      | some _ => some (.pureDet, .ditSafe, [.v128])
      | none => none
  | some (.immShift q op immh _ opcode) =>
      if simdImmShiftValid q op immh opcode then
        some (.pureDet, .ditSafe, [.v128])
      else none
  | some (.modImmRmw _ _ cmode _) =>
      if simdModImmRmwValid cmode then
        some (.pureDet, .ditSafe, [.v128])
      else none
  | none => none

/-- Classify an AArch64 `Instr` as a parameterized pure SIMD / `FMOV` island `(rawId, inLocs, outLocs)`
    with `rawId ≥ 0x100`. Scalar↔`v128` bitcasts (`0x100..0x107`) are not returned here. -/
@[expose] public def arm64RawSimdClassify :
    Instr → Option (RawId × List Arm64Loc × List Arm64Loc)
  | .fmovGprVec sf ftype rmode opcode rn rd =>
      if opcode == 0b110#3 then
        if hRd : rd.toNat < 31 then
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovWFromS.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovXFromD.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
            some (SimdRawKey.fmovXFromVD1.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else none
        else none
      else if opcode == 0b111#3 then
        if hRn : rn.toNat < 31 then
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovSFromW.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovDFromX.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
            some (SimdRawKey.fmovVD1FromX.toRawId,
              [Arm64Loc.ofVReg rd, .x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
        else
          if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovZero.toRawId, [], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
            some (SimdRawKey.fmovZero.toRawId, [], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
            some (SimdRawKey.fmovVD1Zero.toRawId, [Arm64Loc.ofVReg rd], [Arm64Loc.ofVReg rd])
          else none
      else if rmode == 0b00#2 && opcode == 0b011#3 then
        if hRn : rn.toNat < 31 then
          if !sf && ftype == 0b00#2 then
            some (SimdRawKey.ucvtfF32U32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b00#2 then
            some (SimdRawKey.ucvtfF32U64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if !sf && ftype == 0b01#2 then
            some (SimdRawKey.ucvtfF64U32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else if sf && ftype == 0b01#2 then
            some (SimdRawKey.ucvtfF64U64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
        else none
      else if rmode == 0b00#2 && opcode == 0b010#3 && (ftype == 0b00#2 || ftype == 0b01#2) then
        if hRn : rn.toNat < 31 then
          if ftype == 0b00#2 then
            if !sf then
              some (SimdRawKey.scvtfF32S32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
            else
              some (SimdRawKey.scvtfF32S64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else
            if !sf then
              some (SimdRawKey.scvtfF64S32.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
            else
              some (SimdRawKey.scvtfF64S64.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
        else none
      else if (opcode == 0b000#3 || opcode == 0b001#3) && (ftype == 0b00#2 || ftype == 0b01#2) then
        if hRd : rd.toNat < 31 then
          if ftype == 0b00#2 then
            some ((SimdRawKey.fcvtIntF32 sf (opcode == 0b001#3) rmode).toRawId,
              [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else
            some ((SimdRawKey.fcvtIntF64 sf (opcode == 0b001#3) rmode).toRawId,
              [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
        else none
      else if rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3) &&
          (ftype == 0b00#2 || ftype == 0b01#2) then
        if hRd : rd.toNat < 31 then
          some ((SimdRawKey.fcvta (ftype == 0b01#2) sf (opcode == 0b101#3)).toRawId,
            [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
        else none
      else none
  | .fpDataProc1 ftype opcode rn rd =>
      if opcode == 0b000000#6 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fmovSFromS.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fmovDFromD.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else none
      else if opcode == 0b000001#6 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fabsF32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fabsF64.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else none
      else if opcode == 0b000010#6 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fnegF32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fnegF64.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else none
      else if ftype == 0b00#2 && opcode == 0b000011#6 then
        some (SimdRawKey.fsqrtF32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else if ftype == 0b00#2 && opcode == 0b000101#6 then
        some (SimdRawKey.fcvt32To64.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else if ftype == 0b01#2 && opcode == 0b000100#6 then
        some (SimdRawKey.fcvt64To32.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else if (ftype == 0b00#2 || ftype == 0b01#2) && opcode.extractLsb' 3 3 == 0b001#3 &&
          frintF64Valid (opcode.truncate 3) then
        if ftype == 0b00#2 then
          some ((SimdRawKey.frintF32 (opcode.truncate 3)).toRawId,
            [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
        else
          some ((SimdRawKey.frintF64 (opcode.truncate 3)).toRawId,
            [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .fpDataProc2 ftype rm opcode rn rd =>
      if opcode == 0b0000#4 then
        if ftype == 0b00#2 then
          some (SimdRawKey.fmulF32.toRawId,
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
        else if ftype == 0b01#2 then
          some (SimdRawKey.fmulF64.toRawId,
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
        else none
      else if ftype == 0b01#2 && opcode == 0b0001#4 then
        none
      else if ftype == 0b01#2 && opcode == 0b0010#4 then
        some (SimdRawKey.faddF64.toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else if ftype == 0b01#2 && opcode == 0b0011#4 then
        some (SimdRawKey.fsubF64.toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else if (ftype == 0b00#2 || ftype == 0b01#2) && fp2OpValid opcode then
        some ((SimdRawKey.fp2Op (ftype == 0b01#2) opcode).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .fpDataProc3 ftype o1 rm o0 ra rn rd =>
      if ftype == 0b00#2 || ftype == 0b01#2 then
        some ((SimdRawKey.fp3Op (ftype == 0b01#2) o1 o0).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg ra], [Arm64Loc.ofVReg rd])
      else none
  | .fpImm ftype imm8 rd =>
      if ftype == 0b00#2 || ftype == 0b01#2 then
        some ((SimdRawKey.fmovImm (ftype == 0b01#2) imm8).toRawId, [], [Arm64Loc.ofVReg rd])
      else none
  | .fpCompare ftype rm op rn opcode2 =>
      if (ftype == 0b00#2 || ftype == 0b01#2) && op == 0b00#2 &&
          (opcode2 == 0b00000#5 || opcode2 == 0b01000#5 ||
           opcode2 == 0b10000#5 || opcode2 == 0b11000#5) then
        let withZero := opcode2.getLsbD 3
        let signalNaN := opcode2.getLsbD 4
        let ins := if withZero then [Arm64Loc.ofVReg rn] else [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        let key := if ftype == 0b00#2 then SimdRawKey.fcmpF32 withZero signalNaN
          else SimdRawKey.fcmpF64 withZero signalNaN
        some (key.toRawId, ins, Arm64Loc.allFlags)
      else none
  | .fpCondCompare ftype rm cond rn op nzcv =>
      if ftype == 0b00#2 || ftype == 0b01#2 then
        some ((SimdRawKey.fccmp (ftype == 0b01#2) cond op nzcv).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, .flagN, .flagZ, .flagC, .flagV],
          Arm64Loc.allFlags)
      else none
  | .fpFixedConv sf ftype rmode opcode scale rn rd =>
      if (ftype == 0b00#2 || ftype == 0b01#2) && fpFixedConvScaleValid sf scale then
        if rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3) then
          if hRn : rn.toNat < 31 then
            let key := if ftype == 0b00#2 then SimdRawKey.fpFixedToF32 sf (opcode == 0b011#3) scale
              else SimdRawKey.fpFixedToF64 sf (opcode == 0b011#3) scale
            some (key.toRawId, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
        else if rmode == 0b11#2 && (opcode == 0b000#3 || opcode == 0b001#3) then
          if hRd : rd.toNat < 31 then
            let key := if ftype == 0b00#2 then SimdRawKey.fcvtzFixedF32 sf (opcode == 0b001#3) scale
              else SimdRawKey.fcvtzFixedF64 sf (opcode == 0b001#3) scale
            some (key.toRawId, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else none
        else none
      else none
  | .simdFabdScalar is64 rm rn rd =>
      let key := if is64 then SimdRawKey.fabdF64 else SimdRawKey.fabdF32
      some (key.toRawId, [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
  | .simdIntToFpScalar unsigned is64 rn rd =>
      some ((SimdRawKey.simdIntToFpScalar unsigned is64).toRawId,
        [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .simdFpToIntScalar unsigned is64 rn rd =>
      some ((SimdRawKey.simdFpToIntScalar unsigned is64).toRawId,
        [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .simdThreeSame q u size rm opcode rn rd =>
      if simdThreeSameValid q u size opcode then
        let ins :=
          if simdThreeSameReadsRd u size opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
          else if opcode == 0b00101#5 then
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd]
          else
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        some ((SimdRawKey.threeSame q u size opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .simdTwoRegMisc q u size opcode rn rd =>
      if simdTwoRegMiscValid q u size opcode then
        let ins :=
          if simdTwoRegMiscReadsRd q opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn]
          else
            [Arm64Loc.ofVReg rn]
        some ((SimdRawKey.twoRegMisc q u size opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .simdAcrossLanes q u size opcode rn rd =>
      if simdAcrossLanesValid q u size opcode then
        some ((SimdRawKey.acrossLanes q u size opcode).toRawId,
          [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .simdPermute q size rm opcode rn rd =>
      if simdPermuteValid q size opcode then
        some ((SimdRawKey.permute q size opcode).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .simdExt q rm imm4 rn rd =>
      if simdExtValid q imm4 then
        some ((SimdRawKey.ext q imm4).toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .simdAddpScalar rn rd =>
      some (SimdRawKey.addpScalar.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .simdTbl q rm len isTbx rn rd =>
      let ins :=
        (if isTbx then [Arm64Loc.ofVReg rd] else []) ++
          simdTblRegs rn len ++ [Arm64Loc.ofVReg rm]
      some ((SimdRawKey.tbl q len isTbx).toRawId, ins, [Arm64Loc.ofVReg rd])
  | .simdDupScalar imm5 rn rd =>
      if simdDupScalarValid imm5 then
        some ((SimdRawKey.dupScalar imm5).toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .cryptoSha2Reg opcode rn rd =>
      if cryptoSha2RegValid opcode then
        let ins :=
          if cryptoSha2RegReadsRd opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn]
          else
            [Arm64Loc.ofVReg rn]
        some ((SimdRawKey.cryptoSha2Reg opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .cryptoSha3Reg opcode rm rn rd =>
      if cryptoSha3RegValid opcode then
        some ((SimdRawKey.cryptoSha3Reg opcode).toRawId,
          [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm],
          [Arm64Loc.ofVReg rd])
      else none
  | .cryptoSha512Reg2 rn rd =>
      some (SimdRawKey.cryptoSha512Reg2.toRawId,
        [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .cryptoSha512Reg3 opcode rm rn rd =>
      let ins :=
        if cryptoSha512Reg3ReadsRd opcode then
          [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        else
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
      some ((SimdRawKey.cryptoSha512Reg3 opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
  | .simdThreeDiff q u size rm opcode rn rd =>
      if validSimdThreeDiff size opcode then
        let ins :=
          if simdThreeDiffReadsRd q opcode then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
          else
            [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm]
        some ((SimdRawKey.threeDiff q u size opcode).toRawId, ins, [Arm64Loc.ofVReg rd])
      else none
  | .simdInsDup q op imm5 imm4 rn rd =>
      let rid := (SimdRawKey.insDup q op imm5 imm4).toRawId
      match simdInsDupKind? q op imm5 imm4 with
      | some .dupGpr =>
          if hRn : rn.toNat < 31 then
            some (rid, [.x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
      | some .dupElem =>
          some (rid, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      | some .insGpr =>
          if hRn : rn.toNat < 31 then
            some (rid, [Arm64Loc.ofVReg rd, .x ⟨rn.toNat, hRn⟩], [Arm64Loc.ofVReg rd])
          else none
      | some .umov | some .smov =>
          if hRd : rd.toNat < 31 then
            some (rid, [Arm64Loc.ofVReg rn], [.x ⟨rd.toNat, hRd⟩])
          else none
      | some .insElem =>
          some (rid, [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      | none => none
  | .simdImmShift q op immh immb opc rn rd =>
      if simdImmShiftValid q op immh opc then
        let ins :=
          if simdImmShiftReadsRd q op opc then
            [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn]
          else
            [Arm64Loc.ofVReg rn]
        some ((SimdRawKey.immShift q op immh immb opc).toRawId, ins, [Arm64Loc.ofVReg rd])
      else if immh == 0#4 && !opc.getLsbD 0 && simdModImmRmwValid (opc.extractLsb' 1 4) then
        some ((SimdRawKey.modImmRmw q op (opc.extractLsb' 1 4) (immb ++ rn)).toRawId,
          [Arm64Loc.ofVReg rd], [Arm64Loc.ofVReg rd])
      else none
  | _ => none

/-! ## 4. Pure Functional Evaluators & `arm64RawSimdRel` -/

/-- Pure 128-bit value evaluator for `SimdThreeSame` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdThreeSameVal (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128) : Option (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  let truncQ (v : BitVec 128) : BitVec 128 := if q then v else (v.truncate 64).zeroExtend 128
  if opcode == 0b00011#5 then
    match u, size with
    | false, 0b00#2 => some (truncQ (vn &&& vm))
    | false, 0b01#2 => some (truncQ (vn &&& ~~~vm))
    | false, 0b10#2 => some (truncQ (vn ||| vm))
    | false, 0b11#2 => some (truncQ (vn ||| ~~~vm))
    | true,  0b00#2 => some (truncQ (vn ^^^ vm))
    | true,  0b01#2 => some (truncQ (((vn ^^^ vm) &&& vd) ^^^ vm))
    | _, _ => (evalSimdThreeSameExt q u size opcode vd vn vm).toOption
  else if size == 0b11#2 && !q then
    (evalSimdThreeSameExt q u size opcode vd vn vm).toOption
  else if opcode == 0b10000#5 then
    some (zipSimdLanes q esize vn vm (fun a b => if u then a - b else a + b))
  else if opcode == 0b10001#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let cond := if u then a == b else (a &&& b) != 0#128
      if cond then laneMask else 0#128))
  else if opcode == 0b00111#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ule b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ule (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128))
  else if opcode == 0b00110#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ult b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ult (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128))
  else if opcode == 0b01000#5 then
    some (zipSimdLanes q esize vn vm (fun a b =>
      let shByte : BitVec 8 := b.truncate 8
      let shInt : Int := shByte.toInt
      if shInt >= 0 then
        let amt := shInt.toNat
        if amt >= esize then 0#128 else (a <<< amt) &&& laneMask
      else
        let amt := (-shInt).toNat
        if u || !a.getLsbD (esize - 1) then
          if amt >= esize then 0#128 else a >>> amt
        else
          if amt >= esize then laneMask
          else ((a >>> amt) ||| (laneMask <<< (esize - amt))) &&& laneMask))
  else if !u && opcode == 0b10111#5 then
    let elems := (if q then 128 else 64) / esize
    let half := elems / 2
    let pairLane (i : Nat) : BitVec 128 :=
      let src := if i < half then vn else vm
      let j := if i < half then i else i - half
      (getSimdLane src esize (2 * j) + getSimdLane src esize (2 * j + 1)) &&& laneMask
    let res : BitVec 128 := Id.run do
      let mut acc : BitVec 128 := 0#128
      for i in [0:elems] do
        acc := acc ||| (pairLane i <<< (i * esize))
      return acc
    some res
  else
    (evalSimdThreeSameExt q u size opcode vd vn vm).toOption

/-- Pure 128-bit value evaluator for `SimdTwoRegMisc` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdTwoRegMiscVal (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn : BitVec 128) : Option (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  if !u && opcode == 0b00000#5 && size != 0b11#2 then
    let subLanes := 64 / esize
    let revDword (d : BitVec 64) : BitVec 64 := Id.run do
      let mut acc : BitVec 64 := 0#64
      let m64 : BitVec 64 := (1#64 <<< esize) - 1#64
      for i in [0:subLanes] do
        let elem := (d >>> (i * esize)) &&& m64
        acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
      return acc
    let lo := revDword (vn.truncate 64)
    let hi := if q then revDword (vn.extractLsb' 64 64) else 0#64
    some (hi ++ lo)
  else if u && opcode == 0b00000#5 && size.toNat < 2 then
    let subLanes := 32 / esize
    let revWord (w : BitVec 32) : BitVec 32 := Id.run do
      let mut acc : BitVec 32 := 0#32
      let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
      for i in [0:subLanes] do
        let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
        acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
      return acc
    let w0 := revWord (vn.extractLsb' 0 32)
    let w1 := revWord (vn.extractLsb' 32 32)
    let w2 := if q then revWord (vn.extractLsb' 64 32) else 0#32
    let w3 := if q then revWord (vn.extractLsb' 96 32) else 0#32
    some (w3 ++ w2 ++ w1 ++ w0)
  else if !u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a =>
      if !a.getLsbD (esize - 1) && a != 0#128 then laneMask else 0#128))
  else if u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a =>
      if !a.getLsbD (esize - 1) then laneMask else 0#128))
  else if !u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a => if a == 0#128 then laneMask else 0#128))
  else if u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a =>
      if a.getLsbD (esize - 1) || a == 0#128 then laneMask else 0#128))
  else if !u && opcode == 0b01010#5 && !(size == 0b11#2 && !q) then
    some (mapSimdLanes q esize vn (fun a => if a.getLsbD (esize - 1) then laneMask else 0#128))
  else if u && opcode == 0b00101#5 && size == 0b00#2 then
    let raw := ~~~vn
    some (if q then raw else (raw.truncate 64).zeroExtend 128)
  else if !u && opcode == 0b00101#5 && size == 0b00#2 then
    some (mapSimdLanes q 8 vn (fun a =>
      BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i))))
  else
    (evalSimdTwoRegMiscExt q u size opcode vd vn).toOption

/-- Pure 128-bit value evaluator for `SimdAcrossLanes` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdAcrossLanesVal (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vn : BitVec 128) : Option (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let numLanes := (if q then 128 else 64) / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  if u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2 then
    let maxVal : BitVec 128 := Id.run do
      let mut cur : BitVec 128 := 0#128
      for i in [0:numLanes] do
        let lane := (vn >>> (i * esize)) &&& mask
        if BitVec.ult cur lane then
          cur := lane
      return cur
    some maxVal
  else if opcode == 0b01100#5 || opcode == 0b11100#5 ||
          opcode == 0b01111#5 || opcode == 0b11111#5 then
    none
  else if (size == 0b10#2 && !q) || size == 0b11#2 then
    none
  else if opcode == 0b00011#5 || (!u && opcode == 0b11011#5) then
    let long := opcode == 0b00011#5
    let outBits := if long then 2 * esize else esize
    let outMask : BitVec 128 := (1#128 <<< outBits) - 1#128
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let total : BitVec 128 := Id.run do
      let mut acc : BitVec 128 := 0#128
      for i in [0:numLanes] do
        let lane := (vn >>> (i * esize)) &&& mask
        let ext := if long && !u && (lane &&& signBit) != 0#128 then lane ||| ~~~mask else lane
        acc := acc + ext
      return acc
    some (total &&& outMask)
  else if opcode == 0b01010#5 || opcode == 0b11010#5 then
    let isMin := opcode == 0b11010#5
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let key (x : BitVec 128) : BitVec 128 := if u then x else x ^^^ signBit
    let best : BitVec 128 := Id.run do
      let mut cur : BitVec 128 := vn &&& mask
      for i in [1:numLanes] do
        let lane := (vn >>> (i * esize)) &&& mask
        let better := if isMin then BitVec.ult (key lane) (key cur) else BitVec.ult (key cur) (key lane)
        if better then
          cur := lane
      return cur
    some best
  else
    none

/-- Pure 128-bit value evaluator for `SimdExt` matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdExtVal (q : Bool) (imm4 : BitVec 4) (vn vm : BitVec 128) : BitVec 128 :=
  let idx := imm4.toNat
  if q then
    let pair256 : BitVec 256 := vm ++ vn
    (pair256 >>> (idx * 8)).truncate 128
  else
    let pair128 : BitVec 128 := (vm.truncate 64) ++ (vn.truncate 64)
    ((pair128 >>> (idx * 8)).truncate 64).zeroExtend 128

/-- Pure 128-bit value evaluator for `SimdImmShift` (`immh ≠ 0`) matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdImmShiftVal (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (vd vn : BitVec 128) : Option (BitVec 128) :=
  if immh == 0#4 then none
  else
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let shiftLeftAmt := immhb - esize
    let shiftRightAmt := 2 * esize - immhb
    if !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q) then
      some (mapSimdLanes q esize vn (fun lane => lane <<< shiftLeftAmt))
    else if op && opc == 0b10100#5 && !immh.getLsbD 3 then
      let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
      let dstEsize := 2 * esize
      let numLanes := 64 / esize
      let srcMask : BitVec 64 := (1#64 <<< esize) - 1#64
      let res : BitVec 128 := Id.run do
        let mut acc : BitVec 128 := 0#128
        for i in [0:numLanes] do
          let lane64 := (half >>> (i * esize)) &&& srcMask
          let wide128 := (lane64.zeroExtend 128) <<< shiftLeftAmt
          acc := acc ||| (wide128 <<< (i * dstEsize))
        return acc
      some res
    else if op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q) then
      some (mapSimdLanes q esize vn (fun lane => lane >>> shiftRightAmt))
    else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then
      let isSli := opc == 0b01010#5
      let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
      some (zipSimdLanes q esize vn vd (fun a d =>
        let m : BitVec 128 :=
          if isSli then (laneMask <<< shiftLeftAmt) &&& laneMask else laneMask >>> shiftRightAmt
        let sh := if isSli then (a <<< shiftLeftAmt) &&& laneMask else a >>> shiftRightAmt
        (d &&& ~~~m) ||| (sh &&& m)))
    else
      (evalSimdImmShiftNonZeroExt q op immh immb opc vd vn).toOption

/-- Pure 128-bit value evaluator for AdvSIMD read-modify-write modified-immediate encodings
    (`ORR`/`BIC` vector immediate, 16-bit and 32-bit lanes) matching `Arm64.execInstPure`. -/
@[expose] public def evalSimdModImmRmwVal (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8)
    (vd : BitVec 128) : BitVec 128 :=
  let imm64 := AsmCore.advSimdExpandImm op cmode imm8
  let packQ (d64 : BitVec 64) : BitVec 128 := if q then d64 ++ d64 else d64.zeroExtend 128
  let dst := if q then vd else (vd.truncate 64).zeroExtend 128
  if op then dst &&& packQ (~~~imm64) else dst ||| packQ imm64

/-- Pure operand-list evaluator for `SimdTbl` (`TBL`/`TBX`) given destination `vd` and
    table+index argument list `rest`. -/
@[expose] public def evalSimdTblArgs (q : Bool) (len : BitVec 2) (isTbx : Bool)
    (vd : BitVec 128) (rest : List Val) : Option (List Val) :=
  match len, rest with
  | 0#2, [.v128 t0, .v128 idxV] =>
      some [.v128 (AtomSep.evalSimdTblVal q 0#2 isTbx t0 0#128 0#128 0#128 idxV vd)]
  | 1#2, [.v128 t0, .v128 t1, .v128 idxV] =>
      some [.v128 (AtomSep.evalSimdTblVal q 1#2 isTbx t0 t1 0#128 0#128 idxV vd)]
  | 2#2, [.v128 t0, .v128 t1, .v128 t2, .v128 idxV] =>
      some [.v128 (AtomSep.evalSimdTblVal q 2#2 isTbx t0 t1 t2 0#128 idxV vd)]
  | 3#2, [.v128 t0, .v128 t1, .v128 t2, .v128 t3, .v128 idxV] =>
      some [.v128 (AtomSep.evalSimdTblVal q 3#2 isTbx t0 t1 t2 t3 idxV vd)]
  | _, _ => none

/-- Replicate a scalar element (`8`/`16`/`32`/`64` bits) across all lanes of a `64`/`128`-bit
    vector (`LD1R` value evaluator). -/
@[expose] public def simdReplicateVal (q : Bool) (size : BitVec 2) (elem : BitVec 128) : BitVec 128 :=
  mapSimdLanes q ((MemWidth.ofBits size).bytes * 8) 0#128 (fun _ => elem)

/-- Interleave `selem ∈ {2, 3, 4}` vector values into contiguous memory chunk `chunkIdx < selem`
    (`ST2`–`ST4` value evaluator). -/
@[expose] public def simdInterleaveChunkVals (q : Bool) (size : BitVec 2) (selem : Nat)
    (v0 v1 v2 v3 : BitVec 128) (chunkIdx : Nat) : BitVec 128 :=
  simdInterleaveChunk q size selem 0#5
    (fun r => if r == 0#5 then v0 else if r == 1#5 then v1 else if r == 2#5 then v2 else v3)
    (BitVec.ofNat 5 chunkIdx)

/-- Pure functional evaluator for `Arm64RawSimd` islands (`RawId ≥ 0x100`). -/
@[expose] public def arm64RawSimdEval (r : RawId) (ins : List Val) : Option (List Val) :=
  match SimdRawKey.ofRawId? r with
  | some (.scalarToV128 .w8) =>
      match ins with | [.int .w8 v] => some [.v128 (v.zeroExtend 128)] | _ => none
  | some (.scalarToV128 .w16) =>
      match ins with | [.int .w16 v] => some [.v128 (v.zeroExtend 128)] | _ => none
  | some (.scalarToV128 .w32) =>
      match ins with | [.int .w32 v] => some [.v128 (v.zeroExtend 128)] | _ => none
  | some (.scalarToV128 .w64) =>
      match ins with | [.int .w64 v] => some [.v128 (v.zeroExtend 128)] | _ => none
  | some (.v128ToScalar .w8) =>
      match ins with | [.v128 v] => some [.int .w8 (v.truncate 8)] | _ => none
  | some (.v128ToScalar .w16) =>
      match ins with | [.v128 v] => some [.int .w16 (v.truncate 16)] | _ => none
  | some (.v128ToScalar .w32) =>
      match ins with | [.v128 v] => some [.int .w32 (v.truncate 32)] | _ => none
  | some (.v128ToScalar .w64) =>
      match ins with | [.v128 v] => some [.int .w64 (v.truncate 64)] | _ => none
  | some (.simdReplicate q size) =>
      match size, ins with
      | 0#2, [.int .w8 v]  => some [.v128 (simdReplicateVal q 0#2 (v.zeroExtend 128))]
      | 1#2, [.int .w16 v] => some [.v128 (simdReplicateVal q 1#2 (v.zeroExtend 128))]
      | 2#2, [.int .w32 v] => some [.v128 (simdReplicateVal q 2#2 (v.zeroExtend 128))]
      | 3#2, [.int .w64 v] => some [.v128 (simdReplicateVal q 3#2 (v.zeroExtend 128))]
      | _, _ => none
  | some .fmovWFromS =>
      match ins with | [.v128 vn] => some [.int .w64 ((vn.truncate 32).zeroExtend 64)] | _ => none
  | some .fmovXFromD =>
      match ins with | [.v128 vn] => some [.int .w64 (vn.truncate 64)] | _ => none
  | some .fmovXFromVD1 =>
      match ins with | [.v128 vn] => some [.int .w64 (vn.extractLsb' 64 64)] | _ => none
  | some .fmovSFromW =>
      match ins with
      | [.int .w64 xn] => some [.v128 ((xn.truncate 32).zeroExtend 128)]
      | _ => none
  | some .fmovDFromX =>
      match ins with | [.int .w64 xn] => some [.v128 (xn.zeroExtend 128)] | _ => none
  | some .fmovVD1FromX =>
      match ins with
      | [.v128 vd, .int .w64 xn] => some [.v128 (xn ++ vd.truncate 64)]
      | _ => none
  | some .fmovSFromS =>
      match ins with
      | [.v128 vn] => some [.v128 ((vn.truncate 32).zeroExtend 128)]
      | _ => none
  | some .fmovDFromD =>
      match ins with
      | [.v128 vn] => some [.v128 ((vn.truncate 64).zeroExtend 128)]
      | _ => none
  | some .preserveLow64 => none
  | some .fmulF32 =>
      match ins with
      | [.v128 vn, .v128 vm] =>
          some [.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .fmulF64 =>
      match ins with
      | [.v128 vn, .v128 vm] =>
          some [.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .fnegF32 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .fnegF64 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .fmovF32 =>
      match ins with
      | [.v128 vn] => some [.v128 ((vn.truncate 32).zeroExtend 128)]
      | _ => none
  | some .fmovF64 =>
      match ins with
      | [.v128 vn] => some [.v128 ((vn.truncate 64).zeroExtend 128)]
      | _ => none
  | some .ucvtfF32U32 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp32_32 true (xn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .ucvtfF32U64 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp32_64 true xn).zeroExtend 128)]
      | _ => none
  | some .ucvtfF64U32 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp64_32 true (xn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .ucvtfF64U64 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp64_64 true xn).zeroExtend 128)]
      | _ => none
  | some .faddF64 =>
      match ins with
      | [.v128 vn, .v128 vm] =>
          some [.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .fsubF64 =>
      match ins with
      | [.v128 vn, .v128 vm] =>
          some [.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .scvtfF64S32 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp64_32 false (xn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .scvtfF64S64 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp64_64 false xn).zeroExtend 128)]
      | _ => none
  | some .fmovZero =>
      match ins with
      | [] => some [.v128 0#128]
      | _ => none
  | some .fmovVD1Zero =>
      match ins with
      | [.v128 vd] => some [.v128 (0#64 ++ vd.truncate 64)]
      | _ => none
  | some .fabsF32 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFp1Op32 0b000001#6 (vn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .fabsF64 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFp1Op64 0b000001#6 (vn.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .fsqrtF32 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFp1Op32 0b000011#6 (vn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .fcvt32To64 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFpCvt32To64 (vn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .fcvt64To32 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFpCvt64To32 (vn.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .scvtfF32S32 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp32_32 false (xn.truncate 32)).zeroExtend 128)]
      | _ => none
  | some .scvtfF32S64 =>
      match ins with
      | [.int .w64 xn] =>
          some [.v128 ((evalIntToFp32_64 false xn).zeroExtend 128)]
      | _ => none
  | some (.fcvtIntF64 sf unsigned rmode) =>
      match ins with
      | [.v128 vn] =>
          let x := vn.truncate 64
          let res64 : BitVec 64 :=
            if sf then evalFpToInt64_64 unsigned rmode x
            else (evalFpToInt32_64 unsigned rmode x).zeroExtend 64
          some [.int .w64 res64]
      | _ => none
  | some (.frintF64 opc3) =>
      if frintF64Valid opc3 then
        match ins with
        | [.v128 vn] =>
            let opcode : BitVec 6 := 0b001000#6 ||| opc3.zeroExtend 6
            some [.v128 ((evalFp1Op64 opcode (vn.truncate 64)).zeroExtend 128)]
        | _ => none
      else none
  | some (.fcmpF64 withZero signalNaN) =>
      if withZero then
        match ins with
        | [.v128 vn] =>
            let ps := evalFpCmp64 signalNaN (vn.truncate 64) 0#64
            some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
        | _ => none
      else
        match ins with
        | [.v128 vn, .v128 vm] =>
            let ps := evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
            some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
        | _ => none
  | some (.fp2Op isF64 opcode) =>
      if fp2OpValid opcode then
        match ins with
        | [.v128 vn, .v128 vm] =>
            if isF64 then
              some [.v128 ((evalFp2Op64 opcode (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
            else
              some [.v128 ((evalFp2Op32 opcode (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)]
        | _ => none
      else none
  | some (.fp3Op isF64 o1 o0) =>
      match ins with
      | [.v128 vn, .v128 vm, .v128 va] =>
          if isF64 then
            some [.v128 ((evalFp3Op64 o1 o0 (vn.truncate 64) (vm.truncate 64) (va.truncate 64)).zeroExtend 128)]
          else
            some [.v128 ((evalFp3Op32 o1 o0 (vn.truncate 32) (vm.truncate 32) (va.truncate 32)).zeroExtend 128)]
      | _ => none
  | some (.fcvta isF64 sf unsigned) =>
      match ins with
      | [.v128 vn] =>
          let res64 : BitVec 64 :=
            if isF64 then
              let x := vn.truncate 64
              if sf then evalFpToIntRound64_64 unsigned .RNA 0 x
              else (evalFpToIntRound32_64 unsigned .RNA 0 x).zeroExtend 64
            else
              let x := vn.truncate 32
              if sf then evalFpToIntRound64_32 unsigned .RNA 0 x
              else (evalFpToIntRound32_32 unsigned .RNA 0 x).zeroExtend 64
          some [.int .w64 res64]
      | _ => none
  | some (.fcvtIntF32 sf unsigned rmode) =>
      match ins with
      | [.v128 vn] =>
          let x := vn.truncate 32
          let res64 : BitVec 64 :=
            if sf then evalFpToInt64_32 unsigned rmode x
            else (evalFpToInt32_32 unsigned rmode x).zeroExtend 64
          some [.int .w64 res64]
      | _ => none
  | some (.frintF32 opc3) =>
      if frintF64Valid opc3 then
        match ins with
        | [.v128 vn] =>
            let opcode : BitVec 6 := 0b001000#6 ||| opc3.zeroExtend 6
            some [.v128 ((evalFp1Op32 opcode (vn.truncate 32)).zeroExtend 128)]
        | _ => none
      else none
  | some (.fcmpF32 withZero signalNaN) =>
      if withZero then
        match ins with
        | [.v128 vn] =>
            let ps := evalFpCmp32 signalNaN (vn.truncate 32) 0#32
            some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
        | _ => none
      else
        match ins with
        | [.v128 vn, .v128 vm] =>
            let ps := evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
            some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
        | _ => none
  | some .fabdF32 =>
      match ins with
      | [.v128 vn, .v128 vm] =>
          some [.v128 ((fpAbs32 (fpSub32 (vn.truncate 32) (vm.truncate 32))).zeroExtend 128)]
      | _ => none
  | some .fabdF64 =>
      match ins with
      | [.v128 vn, .v128 vm] =>
          some [.v128 ((fpAbs64 (fpSub64 (vn.truncate 64) (vm.truncate 64))).zeroExtend 128)]
      | _ => none
  | some (.simdIntToFpScalar unsigned is64) =>
      match ins with
      | [.v128 vn] =>
          let res : BitVec 128 :=
            if is64 then (evalIntToFp64_64 unsigned (vn.truncate 64)).zeroExtend 128
            else (evalIntToFp32_32 unsigned (vn.truncate 32)).zeroExtend 128
          some [.v128 res]
      | _ => none
  | some (.simdFpToIntScalar unsigned is64) =>
      match ins with
      | [.v128 vn] =>
          let res : BitVec 128 :=
            if is64 then (evalFpToInt64_64 unsigned 0b11#2 (vn.truncate 64)).zeroExtend 128
            else (evalFpToInt32_32 unsigned 0b11#2 (vn.truncate 32)).zeroExtend 128
          some [.v128 res]
      | _ => none
  | some (.fpFixedToF64 sf unsigned scale) =>
      if fpFixedConvScaleValid sf scale then
        match ins with
        | [.int .w64 xn] =>
            let fbits := 64 - scale.toNat
            let res64 : BitVec 64 :=
              if sf then evalFixedToFp64_64 unsigned fbits xn
              else evalFixedToFp64_32 unsigned fbits (xn.truncate 32)
            some [.v128 (res64.zeroExtend 128)]
        | _ => none
      else none
  | some (.fcvtzFixedF64 sf unsigned scale) =>
      if fpFixedConvScaleValid sf scale then
        match ins with
        | [.v128 vn] =>
            let fbits := 64 - scale.toNat
            let x := vn.truncate 64
            let res64 : BitVec 64 :=
              if sf then evalFpToIntRound64_64 unsigned .RTZ fbits x
              else (evalFpToIntRound32_64 unsigned .RTZ fbits x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none
      else none
  | some (.fmovImm isF64 imm8) =>
      match ins with
      | [] =>
          if isF64 then some [.v128 ((vfpExpandImm64 imm8).zeroExtend 128)]
          else some [.v128 ((vfpExpandImm32 imm8).zeroExtend 128)]
      | _ => none
  | some (.fpFixedToF32 sf unsigned scale) =>
      if fpFixedConvScaleValid sf scale then
        match ins with
        | [.int .w64 xn] =>
            let fbits := 64 - scale.toNat
            let res32 : BitVec 32 :=
              if sf then evalFixedToFp32_64 unsigned fbits xn
              else evalFixedToFp32_32 unsigned fbits (xn.truncate 32)
            some [.v128 (res32.zeroExtend 128)]
        | _ => none
      else none
  | some (.fcvtzFixedF32 sf unsigned scale) =>
      if fpFixedConvScaleValid sf scale then
        match ins with
        | [.v128 vn] =>
            let fbits := 64 - scale.toNat
            let x := vn.truncate 32
            let res64 : BitVec 64 :=
              if sf then evalFpToIntRound64_32 unsigned .RTZ fbits x
              else (evalFpToIntRound32_32 unsigned .RTZ fbits x).zeroExtend 64
            some [.int .w64 res64]
        | _ => none
      else none
  | some (.fccmp isF64 cond signalNaN nzcv) =>
      match ins with
      | [.v128 vn, .v128 vm, .bool fn, .bool fz, .bool fc, .bool fv] =>
          let curPs : PState := { n := fn, z := fz, c := fc, v := fv }
          let ps :=
            if ConditionHolds (CondCode.ofBits cond) curPs then
              if isF64 then evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
              else evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
            else PState.ofBits4 nzcv
          some [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
      | _ => none
  | some (.threeSame q u size opcode) =>
      if simdThreeSameValid q u size opcode then
        if simdThreeSameReadsRd u size opcode then
          match ins with
          | [.v128 vd, .v128 vn, .v128 vm] =>
              (evalSimdThreeSameVal q u size opcode vd vn vm).map fun v => [.v128 v]
          | _ => none
        else if opcode == 0b00101#5 then
          match ins with
          | [.v128 vn, .v128 vm, .v128 _vd] =>
              (evalSimdThreeSameVal q u size opcode 0#128 vn vm).map fun v => [.v128 v]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              (evalSimdThreeSameVal q u size opcode 0#128 vn vm).map fun v => [.v128 v]
          | _ => none
      else none
  | some (.twoRegMisc q u size opcode) =>
      if simdTwoRegMiscValid q u size opcode then
        if simdTwoRegMiscReadsRd q opcode then
          match ins with
          | [.v128 vd, .v128 vn] =>
              (evalSimdTwoRegMiscVal q u size opcode vd vn).map fun v => [.v128 v]
          | _ => none
        else
          match ins with
          | [.v128 vn] =>
              (evalSimdTwoRegMiscVal q u size opcode 0#128 vn).map fun v => [.v128 v]
          | _ => none
      else none
  | some (.acrossLanes q u size opcode) =>
      if simdAcrossLanesValid q u size opcode then
        match ins with
        | [.v128 vn] =>
            (evalSimdAcrossLanesVal q u size opcode vn).map fun v => [.v128 v]
        | _ => none
      else none
  | some (.permute q size opcode) =>
      if simdPermuteValid q size opcode then
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)]
        | _ => none
      else none
  | some (.ext q imm4) =>
      if simdExtValid q imm4 then
        match ins with
        | [.v128 vn, .v128 vm] => some [.v128 (evalSimdExtVal q imm4 vn vm)]
        | _ => none
      else none
  | some .addpScalar =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)]
      | _ => none
  | some (.tbl q len isTbx) =>
      if isTbx then
        match ins with
        | .v128 vd :: rest => evalSimdTblArgs q len true vd rest
        | _ => none
      else
        evalSimdTblArgs q len false 0#128 ins
  | some (.dupScalar imm5) =>
      if simdDupScalarValid imm5 then
        match ins with
        | [.v128 vn] => some [.v128 (evalSimdDupScalar imm5 vn)]
        | _ => none
      else none
  | some (.cryptoSha2Reg opcode) =>
      if cryptoSha2RegValid opcode then
        if cryptoSha2RegReadsRd opcode then
          match ins with
          | [.v128 vd, .v128 vn] =>
              (evalCryptoSha2Reg opcode vd vn).toOption.map fun v => [.v128 v]
          | _ => none
        else
          match ins with
          | [.v128 vn] =>
              (evalCryptoSha2Reg opcode 0#128 vn).toOption.map fun v => [.v128 v]
          | _ => none
      else none
  | some (.cryptoSha3Reg opcode) =>
      if cryptoSha3RegValid opcode then
        match ins with
        | [.v128 vd, .v128 vn, .v128 vm] =>
            (evalCryptoSha3Reg opcode vd vn vm).toOption.map fun v => [.v128 v]
        | _ => none
      else none
  | some .cryptoSha512Reg2 =>
      match ins with
      | [.v128 vd, .v128 vn] => some [.v128 (evalCryptoSha512Reg2 vd vn)]
      | _ => none
  | some (.cryptoSha512Reg3 opcode) =>
      if cryptoSha512Reg3ReadsRd opcode then
        match ins with
        | [.v128 vd, .v128 vn, .v128 vm] =>
            some [.v128 (evalCryptoSha512Reg3 opcode vd vn vm)]
        | _ => none
      else
        match ins with
        | [.v128 vn, .v128 vm] =>
            some [.v128 (evalCryptoSha512Reg3 opcode 0#128 vn vm)]
        | _ => none
  | some (.threeDiff q u size opcode) =>
      if validSimdThreeDiff size opcode then
        if simdThreeDiffReadsRd q opcode then
          match ins with
          | [.v128 vd, .v128 vn, .v128 vm] =>
              some [.v128 (evalSimdThreeDiff q u size opcode vd vn vm)]
          | _ => none
        else
          match ins with
          | [.v128 vn, .v128 vm] =>
              some [.v128 (evalSimdThreeDiff q u size opcode 0#128 vn vm)]
          | _ => none
      else none
  | some (.simdLaneInsert .w8 idx) =>
      match ins with
      | [.v128 vt, .int .w8 v] => some [.v128 (setSimdLane vt 8 idx.toNat (v.zeroExtend 128))]
      | _ => none
  | some (.simdLaneInsert .w16 idx) =>
      match ins with
      | [.v128 vt, .int .w16 v] => some [.v128 (setSimdLane vt 16 idx.toNat (v.zeroExtend 128))]
      | _ => none
  | some (.simdLaneInsert .w32 idx) =>
      match ins with
      | [.v128 vt, .int .w32 v] => some [.v128 (setSimdLane vt 32 idx.toNat (v.zeroExtend 128))]
      | _ => none
  | some (.simdLaneInsert .w64 idx) =>
      match ins with
      | [.v128 vt, .int .w64 v] => some [.v128 (setSimdLane vt 64 idx.toNat (v.zeroExtend 128))]
      | _ => none
  | some (.simdLaneExtract .w8 idx) =>
      match ins with
      | [.v128 vt] => some [.int .w8 ((getSimdLane vt 8 idx.toNat).truncate 8)]
      | _ => none
  | some (.simdLaneExtract .w16 idx) =>
      match ins with
      | [.v128 vt] => some [.int .w16 ((getSimdLane vt 16 idx.toNat).truncate 16)]
      | _ => none
  | some (.simdLaneExtract .w32 idx) =>
      match ins with
      | [.v128 vt] => some [.int .w32 ((getSimdLane vt 32 idx.toNat).truncate 32)]
      | _ => none
  | some (.simdLaneExtract .w64 idx) =>
      match ins with
      | [.v128 vt] => some [.int .w64 ((getSimdLane vt 64 idx.toNat).truncate 64)]
      | _ => none
  | some (.simdDeinterleave q size selemSub2 regIdx) =>
      if simdMultiStructValid q size selemSub2 regIdx then
        match selemSub2, ins with
        | 0#2, [.v128 c0, .v128 c1] =>
            some [.v128 (simdDeinterleaveReg q size 2 regIdx.toNat c0 c1 0#128 0#128)]
        | 1#2, [.v128 c0, .v128 c1, .v128 c2] =>
            some [.v128 (simdDeinterleaveReg q size 3 regIdx.toNat c0 c1 c2 0#128)]
        | 2#2, [.v128 c0, .v128 c1, .v128 c2, .v128 c3] =>
            some [.v128 (simdDeinterleaveReg q size 4 regIdx.toNat c0 c1 c2 c3)]
        | _, _ => none
      else none
  | some (.simdInterleave q size selemSub2 chunkIdx) =>
      if simdMultiStructValid q size selemSub2 chunkIdx then
        match selemSub2, ins with
        | 0#2, [.v128 v0, .v128 v1] =>
            some [.v128 (simdInterleaveChunkVals q size 2 v0 v1 0#128 0#128 chunkIdx.toNat)]
        | 1#2, [.v128 v0, .v128 v1, .v128 v2] =>
            some [.v128 (simdInterleaveChunkVals q size 3 v0 v1 v2 0#128 chunkIdx.toNat)]
        | 2#2, [.v128 v0, .v128 v1, .v128 v2, .v128 v3] =>
            some [.v128 (simdInterleaveChunkVals q size 4 v0 v1 v2 v3 chunkIdx.toNat)]
        | _, _ => none
      else none
  | some (.insDup q op imm5 imm4) =>
      let esize := simdInsDupEsize imm5
      let dstIdx := simdInsDupDstIdx imm5
      let mask : BitVec 128 := (1#128 <<< esize) - 1#128
      match simdInsDupKind? q op imm5 imm4 with
      | some .dupGpr =>
          match ins with
          | [.int .w64 xn] =>
              let elem := (xn.zeroExtend 128) &&& mask
              some [.v128 (mapSimdLanes q esize 0#128 (fun _ => elem))]
          | _ => none
      | some .dupElem =>
          match ins with
          | [.v128 vn] =>
              let elem := getSimdLane vn esize dstIdx
              some [.v128 (mapSimdLanes q esize 0#128 (fun _ => elem))]
          | _ => none
      | some .insGpr =>
          match ins with
          | [.v128 vd, .int .w64 xn] =>
              let elem := (xn.zeroExtend 128) &&& mask
              let clearMask := ~~~(mask <<< (dstIdx * esize))
              some [.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))]
          | _ => none
      | some .umov =>
          match ins with
          | [.v128 vn] =>
              let elem := (getSimdLane vn esize dstIdx).truncate 64
              let out := if q then elem else (elem.truncate 32).zeroExtend 64
              some [.int .w64 out]
          | _ => none
      | some .smov =>
          match ins with
          | [.v128 vn] =>
              let elem := (getSimdLane vn esize dstIdx).truncate 64
              let signExt :=
                if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
              let out := if q then signExt else (signExt.truncate 32).zeroExtend 64
              some [.int .w64 out]
          | _ => none
      | some .insElem =>
          match ins with
          | [.v128 vd, .v128 vn] =>
              let srcIdx : Nat :=
                if esize == 8 then imm4.toNat
                else if esize == 16 then imm4.toNat >>> 1
                else if esize == 32 then imm4.toNat >>> 2
                else imm4.toNat >>> 3
              let elem := getSimdLane vn esize srcIdx
              let clearMask := ~~~(mask <<< (dstIdx * esize))
              some [.v128 ((vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))]
          | _ => none
      | none => none
  | some (.immShift q op immh immb opc) =>
      if simdImmShiftValid q op immh opc then
        if simdImmShiftReadsRd q op opc then
          match ins with
          | [.v128 vd, .v128 vn] =>
              (evalSimdImmShiftVal q op immh immb opc vd vn).map fun v => [.v128 v]
          | _ => none
        else
          match ins with
          | [.v128 vn] =>
              (evalSimdImmShiftVal q op immh immb opc 0#128 vn).map fun v => [.v128 v]
          | _ => none
      else none
  | some (.modImmRmw q op cmode imm8) =>
      if simdModImmRmwValid cmode then
        match ins with
        | [.v128 vd] => some [.v128 (evalSimdModImmRmwVal q op cmode imm8 vd)]
        | _ => none
      else none
  | none => none

/-- Pure input-output relation for parameterized AArch64 SIMD & `FMOV` islands (`RawId ≥ 0x100`). -/
public def arm64RawSimdRel (r : RawId) (ins outs : List Val) : Prop :=
  match SimdRawKey.ofRawId? r with
  | some .preserveLow64 =>
      ∃ vIn vOut : BitVec 128,
        ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64
  | _ => arm64RawSimdEval r ins = some outs

/-! ## 5. Private State & Evaluator Bridge Helpers -/

@[elab_as_elim]
private theorem bv2_elim {P : BitVec 2 → Prop}
    (h0 : P 0#2) (h1 : P 1#2) (h2 : P 2#2) (h3 : P 3#2) (x : BitVec 2) : P x := by
  rcases x with ⟨⟨n, hn⟩⟩
  match n with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | _ + 4 => omega

private theorem bv5_ne_31 {r : BitVec 5} (hr : r.toNat < 31) : (r == 31#5) = false := by
  cases h : (r == 31#5) with
  | false => rfl
  | true =>
      have heq : r = 31#5 := eq_of_beq h
      subst heq; simp at hr

private theorem bv5_eq_31_of_not_lt {r : BitVec 5} (hr : ¬ r.toNat < 31) : r = 31#5 := by
  have := r.isLt; exact BitVec.eq_of_toNat_eq (by show r.toNat = 31; omega)

private theorem readLoc_ofVReg (s : State) (r : VReg) :
    Arm64Loc.readLoc s (Arm64Loc.ofVReg r) = .v128 (s.readVReg128 r) := by
  simp [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128]

private theorem writeLocs_ofVReg (s : State) (rd : VReg) (val : BitVec 128) :
    Arm64Loc.writeLocs s [(Arm64Loc.ofVReg rd, .v128 val)] = s.writeVReg128 rd val := by
  simp [Arm64Loc.writeLocs, Arm64Loc.writeLoc, Arm64Loc.ofVReg, CpuState.writeVReg128]

private theorem readLoc_gpr (s : State) (r : BitVec 5) (hr : r.toNat < 31) :
    Arm64Loc.readLoc s (.x ⟨r.toNat, hr⟩) = .int .w64 (s.readReg64 (Reg.fromZRBits r)) := by
  simp [Arm64Loc.readLoc, CpuState.readReg64, Reg.fromZRBits, bv5_ne_31 hr]

private theorem writeLocs_gpr (s : State) (r : BitVec 5) (hr : r.toNat < 31) (val : BitVec 64) :
    Arm64Loc.writeLocs s [(.x ⟨r.toNat, hr⟩, .int .w64 val)] =
      s.writeReg64 (Reg.fromZRBits r) val := by
  simp [Arm64Loc.writeLocs, Arm64Loc.writeLoc, CpuState.writeReg64, Reg.fromZRBits,
    bv5_ne_31 hr]

private theorem proj_advancePC_writeVReg128 (s : State) (rd : VReg) (val : BitVec 128) :
    { (s.writeVReg128 rd val).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeVReg128 rd val := by
  cases s; rfl

private theorem proj_advancePC_orFpsr_writeVReg128 (s : State) (rd : VReg) (val : BitVec 128)
    (flags : BitVec 32) :
    { ((s.writeVReg128 rd val).orFpsr flags).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeVReg128 rd val := by
  cases s; rfl

private theorem proj_advancePC_writeReg64 (s : State) (r : Reg) (val : BitVec 64) :
    { (s.writeReg64 r val).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeReg64 r val := by
  cases s; rfl

private theorem proj_advancePC_orFpsr_writeReg64 (s : State) (r : Reg) (val : BitVec 64)
    (flags : BitVec 32) :
    { ((s.writeReg64 r val).orFpsr flags).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.writeReg64 r val := by
  cases s; rfl

private theorem writeLocs_allFlags (s : State) (ps : PState) :
    Arm64Loc.writeLocs s
      (Arm64Loc.allFlags.zip [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]) =
      s.setPState ps := by
  cases s; cases ps; rfl

private theorem proj_advancePC_orFpsr_setPState (s : State) (ps : PState) (flags : BitVec 32) :
    { ((s.setPState ps).orFpsr flags).advancePC with pc := s.pc, fpsr := s.fpsr } =
      s.setPState ps := by
  cases s; rfl

private theorem frint_opcode_eq {opcode : BitVec 6}
    (hHi : opcode.extractLsb' 3 3 = 0b001#3) :
    0b001000#6 ||| (opcode.truncate 3).zeroExtend 6 = opcode := by
  revert opcode hHi; decide

private theorem frint_opcode_cases {opcode : BitVec 6}
    (hHi : opcode.extractLsb' 3 3 = 0b001#3)
    (hVal : frintF64Valid (opcode.truncate 3) = true) :
    opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨
    opcode = 0b001011#6 ∨ opcode = 0b001100#6 ∨ opcode = 0b001110#6 ∨
    opcode = 0b001111#6 := by
  revert opcode hHi hVal; decide

private theorem fpFixedConv_not_undef {sf : Bool} {scale : BitVec 6}
    (hVal : fpFixedConvScaleValid sf scale = true) :
    sf = false → ¬(scale.toNat < 32) := by
  revert sf scale hVal; decide

private theorem fpFixedConv_pure_ok {sf : Bool} {scale : BitVec 6}
    (hVal : fpFixedConvScaleValid sf scale = true) :
    (!sf && !scale.getLsbD 5) = false := by
  cases sf with
  | true => rfl
  | false =>
      have hBit : scale.getLsbD 5 = true := by simpa [fpFixedConvScaleValid] using hVal
      simp [hBit]

private theorem applyToState_writeVReg128_advancePC (s : State) (rd : VReg) (val : BitVec 128) :
    ((((AtomSep.MachineRegs.ofState s).writeVReg128 rd val).applyToState s).setSve
      (s.sve.clearZHigh rd)).setPC (s.pc + 4#64) =
      (s.writeVReg128 rd val).advancePC := by
  have h1 : (((AtomSep.MachineRegs.ofState s).writeVReg128 rd val).applyToState s).setSve
      (s.sve.clearZHigh rd) = s.writeVReg128 rd val := by
    change ((AtomSep.MachineRegs.ofState s).writeVReg128 rd val).applyToState
      (s.writeVReg128 rd val) = s.writeVReg128 rd val
    rw [← AtomSep.MachineRegs.ofState_writeVReg128]
    exact AtomSep.MachineRegs.applyToState_ofState (s.writeVReg128 rd val)
  rw [h1]
  cases s; rfl

private theorem readVReg128_ofState (s : State) (r : VReg) :
    (AtomSep.MachineRegs.ofState s).readVReg128 r = s.readVReg128 r := by
  rcases r with ⟨⟨n, hn⟩⟩
  repeat (cases n with | zero => rfl | succ n => ?_)
  omega

private theorem narrowSimdLanes_false_ignore_vd (esize : Nat) (vd vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    narrowSimdLanes false esize vd vn f = narrowSimdLanes false esize 0#128 vn f := rfl

private theorem zipSimdLanes_ignore_snd (q : Bool) (esize : Nat) (vn vd : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    zipSimdLanes q esize vn vd (fun a _ => f a) =
      zipSimdLanes q esize vn 0#128 (fun a _ => f a) := rfl

private theorem step_sound_vreg {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : VReg} {timing : RawTiming} {s : State} {res : BitVec 128}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.v128 res])
    (hExec : execInstPure insn s = (s.writeVReg128 rd res).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs)).advancePC) :=
  ⟨[.v128 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]
       exact proj_advancePC_writeVReg128 _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    fun _ _ => by rw [hExec]; rfl,
    fun _ _ => by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]⟩

private theorem step_sound_vreg_varTime_orFpsr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : VReg} {s : State} {res : BitVec 128} {flags : BitVec 32}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.v128 res])
    (hExec : execInstPure insn s = ((s.writeVReg128 rd res).orFpsr flags).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip outs)).advancePC) :=
  ⟨[.v128 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]
       exact proj_advancePC_orFpsr_writeVReg128 _ _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    (fun h _ => by cases h),
    (fun h _ => by cases h)⟩

private theorem step_sound_gpr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : BitVec 5} {hRd : rd.toNat < 31} {timing : RawTiming} {s : State} {res : BitVec 64}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.int .w64 res])
    (hExec : execInstPure insn s = (s.writeReg64 (Reg.fromZRBits rd) res).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs)).advancePC) :=
  ⟨[.int .w64 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_gpr]
       exact proj_advancePC_writeReg64 _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    fun _ _ => by rw [hExec]; rfl,
    fun _ _ => by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_gpr]⟩

private theorem step_sound_gpr_varTime_orFpsr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {rd : BitVec 5} {hRd : rd.toNat < 31} {s : State} {res : BitVec 64} {flags : BitVec 32}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) [.int .w64 res])
    (hExec : execInstPure insn s = ((s.writeReg64 (Reg.fromZRBits rd) res).orFpsr flags).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s ([.x ⟨rd.toNat, hRd⟩].zip outs)).advancePC) :=
  ⟨[.int .w64 res], hRel,
    by rw [hExec, List.zip_cons_cons, List.zip_nil_right, writeLocs_gpr]
       exact proj_advancePC_orFpsr_writeReg64 _ _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    (fun h _ => by cases h),
    (fun h _ => by cases h)⟩

private theorem step_sound_flags_varTime_orFpsr {insn : Instr} {r : RawId} {inLocs : List Arm64Loc}
    {s : State} {ps : PState} {flags : BitVec 32}
    (hRun : s.status = .Running)
    (hRel : arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s))
      [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v])
    (hExec : execInstPure insn s = ((s.setPState ps).orFpsr flags).advancePC) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s (Arm64Loc.allFlags.zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (RawTiming.varTime = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s (Arm64Loc.allFlags.zip outs)).advancePC) :=
  ⟨[.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v], hRel,
    by rw [hExec, writeLocs_allFlags]
       exact proj_advancePC_orFpsr_setPState _ _ _,
    by rw [hExec]; rfl,
    by rw [hExec]; exact hRun,
    by rw [hExec]; rfl,
    (fun h _ => by cases h),
    (fun h _ => by cases h)⟩

private theorem threeSame_ditSafe_pack {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 5} {rn rd : VReg} {s : State} {res : BitVec 128}
    (hEval : evalSimdThreeSameVal q u size opcode
      (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
      (s.readVReg128 rn) (s.readVReg128 rm) = some res)
    (hExec : execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
      (s.writeVReg128 rd res).advancePC) :
    ∃ res,
      evalSimdThreeSameVal q u size opcode
        (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) (s.readVReg128 rm) = some res ∧
      (simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true →
        execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
          (s.writeVReg128 rd res).advancePC) ∧
      { execInstPure (.simdThreeSame q u size rm opcode rn rd) s with pc := s.pc, fpsr := s.fpsr } =
        s.writeVReg128 rd res ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).pc = s.pc + 4#64 ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).status = s.status ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).dit = s.dit :=
  ⟨res, hEval, fun _ _ => hExec, by rw [hExec]; exact proj_advancePC_writeVReg128 _ _ _,
    by rw [hExec]; rfl, by rw [hExec]; rfl, by rw [hExec]; rfl⟩

private theorem simdThreeSame_step_aux {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdThreeSameValid q u size opcode = true) :
    ∃ res,
      evalSimdThreeSameVal q u size opcode
        (if simdThreeSameReadsRd u size opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) (s.readVReg128 rm) = some res ∧
      (simdThreeSameTiming size opcode = .ditSafe → (opcode != 0b10110#5) = true →
        execInstPure (.simdThreeSame q u size rm opcode rn rd) s =
          (s.writeVReg128 rd res).advancePC) ∧
      { execInstPure (.simdThreeSame q u size rm opcode rn rd) s with pc := s.pc, fpsr := s.fpsr } =
        s.writeVReg128 rd res ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).pc = s.pc + 4#64 ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).status = s.status ∧
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s).dit = s.dit := by
  unfold simdThreeSameValid at hValid
  by_cases h3 : opcode == 0b00011#5
  · have hEq : opcode = 0b00011#5 := eq_of_beq h3; subst hEq
    cases u with
    | false =>
        induction size using bv2_elim <;>
          exact threeSame_ditSafe_pack
            (by simp [evalSimdThreeSameVal]) rfl
    | true =>
        induction size using bv2_elim
        · exact threeSame_ditSafe_pack
            (by simp [evalSimdThreeSameVal]) rfl
        · exact threeSame_ditSafe_pack
            (by simp [evalSimdThreeSameVal, simdThreeSameReadsRd]) rfl
        · exact threeSame_ditSafe_pack
            (by simp [evalSimdThreeSameVal, simdThreeSameReadsRd, evalSimdThreeSameExt,
              Except.toOption]; rfl)
            (by simp [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
              applySimdSatResult])
        · exact threeSame_ditSafe_pack
            (by simp [evalSimdThreeSameVal, simdThreeSameReadsRd, evalSimdThreeSameExt,
              Except.toOption]; rfl)
            (by simp [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
              applySimdSatResult])
  · by_cases h5 : opcode == 0b00101#5
    · have hEq : opcode = 0b00101#5 := eq_of_beq h5; subst hEq
      have hValid' : u = true ∧ size ≠ 0b11#2 := by
        simpa [Bool.and_eq_true, bne_iff_ne] using hValid
      rcases hValid' with ⟨rfl, hsz⟩
      have hne3 : (size != 0b11#2) = true := bne_iff_ne.mpr hsz
      have hnot3q : (size == 0b11#2 && !q) = false := by simp [hsz]
      have hTim : simdThreeSameTiming size 0b00101#5 = .leakInputs := rfl
      refine ⟨_, by
          simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, hnot3q, evalSimdThreeSameExt, hne3]
          simp [Except.toOption]; rfl,
        (fun h _ => by rw [hTim] at h; cases h),
        by
          simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
            applySimdSatResult, hnot3q, hne3]
          cases s; simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128],
        by
          simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
            applySimdSatResult, hnot3q, hne3]
          simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128],
        by
          simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
            applySimdSatResult, hnot3q, hne3]
          simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128],
        by
          simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
            applySimdSatResult, hnot3q, hne3]
          simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128]⟩
    · by_cases hCmp : opcode == 0b00110#5 || opcode == 0b00111#5 ||
          opcode == 0b01000#5 || opcode == 0b10000#5 || opcode == 0b10001#5
      · have hnot3q : (size == 0b11#2 && !q) = false := by
          simp only [h3, h5, hCmp, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hValid
          exact hValid
        rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hCmp :
            (((opcode = 6#5 ∨ opcode = 7#5) ∨ opcode = 8#5) ∨ opcode = 16#5) ∨ opcode = 17#5) with
          (((rfl | rfl) | rfl) | rfl) | rfl <;>
          exact threeSame_ditSafe_pack
            (by simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, hnot3q, ↓reduceIte,
                beq_self_eq_true, Bool.false_eq_true]; rfl)
            (by simp [execInstPure, hnot3q])
      · by_cases hMm : opcode == 0b01100#5 || opcode == 0b01101#5
        · have hne3 : (size != 0b11#2) = true := by
            simp only [h3, h5, hCmp, hMm, Bool.false_eq_true, ↓reduceIte] at hValid
            exact hValid
          have hnot3q : (size == 0b11#2 && !q) = false := by simp [bne_iff_ne.mp hne3]
          rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hMm :
              opcode = 12#5 ∨ opcode = 13#5) with rfl | rfl <;>
            exact threeSame_ditSafe_pack
              (by simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, hnot3q,
                    evalSimdThreeSameExt, hne3]
                  simp [Except.toOption]; rfl)
              (by simp only [execInstPure, hnot3q, evalSimdThreeSameExt,
                    evalSimdThreeSameExtSatFlags, applySimdSatResult, hne3]
                  simp)
        · by_cases hMla : opcode == 0b10010#5 || opcode == 0b10100#5 || opcode == 0b10101#5
          · have hne3 : (size != 0b11#2) = true := by
              simp only [h3, h5, hCmp, hMm, hMla, Bool.false_eq_true, ↓reduceIte] at hValid
              exact hValid
            have hnot3q : (size == 0b11#2 && !q) = false := by simp [bne_iff_ne.mp hne3]
            rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hMla :
                (opcode = 18#5 ∨ opcode = 20#5) ∨ opcode = 21#5) with (rfl | rfl) | rfl <;>
              exact threeSame_ditSafe_pack
                (by simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, hnot3q,
                      evalSimdThreeSameExt, hne3]
                    simp [Except.toOption]; rfl)
                (by simp only [execInstPure, hnot3q, evalSimdThreeSameExt,
                      evalSimdThreeSameExtSatFlags, applySimdSatResult, hne3]
                    simp)
          · by_cases h19 : opcode == 0b10011#5
            · have hEq : opcode = 0b10011#5 := eq_of_beq h19; subst hEq
              cases u with
              | false =>
                  have hne3 : (size != 0b11#2) = true := by simpa using hValid
                  have hnot3q : (size == 0b11#2 && !q) = false := by simp [bne_iff_ne.mp hne3]
                  exact threeSame_ditSafe_pack
                    (by simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, hnot3q,
                          evalSimdThreeSameExt, hne3]
                        simp [Except.toOption]; rfl)
                    (by simp only [execInstPure, hnot3q, evalSimdThreeSameExt,
                          evalSimdThreeSameExtSatFlags, applySimdSatResult, hne3]
                        simp)
              | true =>
                  have hsz0 : size = 0b00#2 := by simpa using hValid
                  subst hsz0
                  exact threeSame_ditSafe_pack
                    (by simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, evalSimdThreeSameExt]
                        simp [Except.toOption]; rfl)
                    (by simp only [execInstPure, evalSimdThreeSameExt,
                          evalSimdThreeSameExtSatFlags, applySimdSatResult]
                        simp)
            · by_cases h22 : opcode == 0b10110#5
              · have hEq : opcode = 0b10110#5 := eq_of_beq h22; subst hEq
                have hsz12 : (size == 0b01#2 || size == 0b10#2) = true := by
                  simp only [h3, h5, hCmp, hMm, hMla, h19, Bool.false_eq_true, beq_self_eq_true,
                    ↓reduceIte] at hValid
                  exact hValid
                have hnot3q : (size == 0b11#2 && !q) = false := by
                  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hsz12 :
                    size = 1#2 ∨ size = 2#2) with rfl | rfl <;> rfl
                refine ⟨_, by
                    simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, hnot3q,
                      evalSimdThreeSameExt, hsz12]
                    simp [Except.toOption]; rfl,
                  (fun _ hne => by simp at hne),
                  by
                    simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
                      applySimdSatResult, hnot3q, hsz12]
                    cases s; simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128],
                  by
                    simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
                      applySimdSatResult, hnot3q, hsz12]
                    simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128],
                  by
                    simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
                      applySimdSatResult, hnot3q, hsz12]
                    simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128],
                  by
                    simp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags,
                      applySimdSatResult, hnot3q, hsz12]
                    simp [CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128]⟩
              · by_cases h23 : opcode == 0b10111#5
                · have hEq : opcode = 0b10111#5 := eq_of_beq h23; subst hEq
                  have hValid' : u = false ∧ (size == 0b11#2 && !q) = false := by
                    simp only [h3, h5, hCmp, hMm, hMla, h19, h22, Bool.false_eq_true,
                      beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hValid
                    exact hValid
                  rcases hValid' with ⟨rfl, hnot3q⟩
                  exact threeSame_ditSafe_pack
                    (by simp only [evalSimdThreeSameVal, simdThreeSameReadsRd, hnot3q]; simp; rfl)
                    (by simp only [execInstPure, hnot3q]; simp)
                · simp [h3, h5, hCmp, hMm, hMla, h19, h22, h23] at hValid

private theorem simdTwoRegMisc_step_aux {q u : Bool} {size : BitVec 2}
    {opcode : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdTwoRegMiscValid q u size opcode = true) :
    ∃ res,
      evalSimdTwoRegMiscVal q u size opcode
        (if simdTwoRegMiscReadsRd q opcode then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) = some res ∧
      execInstPure (.simdTwoRegMisc q u size opcode rn rd) s =
        (s.writeVReg128 rd res).advancePC := by
  unfold simdTwoRegMiscValid at hValid
  by_cases h0 : opcode == 0b00000#5
  · have hEq : opcode = 0b00000#5 := eq_of_beq h0; subst hEq
    cases u with
    | false =>
        have hne3 : (size != 0b11#2) = true := by simpa using hValid
        exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hne3, ↓reduceIte, beq_self_eq_true,
            Bool.not_false, Bool.and_true]; rfl,
          by simp [execInstPure, hne3]⟩
    | true =>
        have hlt2 : size.toNat < 2 := by simpa using hValid
        exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hlt2, ↓reduceIte, beq_self_eq_true,
            Bool.not_true, Bool.false_and, Bool.false_eq_true, decide_true,
            Bool.and_true]; rfl,
          by simp [execInstPure, hlt2]⟩
  · by_cases h1 : opcode == 0b00001#5
    · have hEq : opcode = 0b00001#5 := eq_of_beq h1; subst hEq
      have hValid' : u = false ∧ size = 0b00#2 := by simpa using hValid
      rcases hValid' with ⟨rfl, rfl⟩
      exact ⟨_, by simp [evalSimdTwoRegMiscVal, evalSimdTwoRegMiscExt, Except.toOption]; rfl,
        by simp [execInstPure, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
          applySimdSatResult]⟩
    · by_cases h5 : opcode == 0b00101#5
      · have hEq : opcode = 0b00101#5 := eq_of_beq h5; subst hEq
        have hsz0 : size = 0b00#2 := (by simpa using hValid : size = 0b00#2 ∧ _).1
        subst hsz0
        cases u <;>
          exact ⟨_, by simp only [evalSimdTwoRegMiscVal, ↓reduceIte, beq_self_eq_true,
              Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true]; rfl,
            by simp [execInstPure]⟩
      · by_cases h89b : opcode == 0b01000#5 || opcode == 0b01001#5 || opcode == 0b01011#5
        · have hnot3q : (size == 0b11#2 && !q) = false := by
            simp only [h0, h1, h5, h89b, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hValid
            exact hValid
          rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using h89b :
              (opcode = 8#5 ∨ opcode = 9#5) ∨ opcode = 11#5) with (rfl | rfl) | rfl
          · cases u <;>
              exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hnot3q, ↓reduceIte, beq_self_eq_true,
                  Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
                  Bool.and_true]; rfl,
                by simp [execInstPure, hnot3q]⟩
          · cases u <;>
              exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hnot3q, ↓reduceIte, beq_self_eq_true,
                  Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
                  Bool.and_true]; rfl,
                by simp [execInstPure, hnot3q]⟩
          · exact ⟨_, by
                simp only [evalSimdTwoRegMiscVal, evalSimdTwoRegMiscExt, hnot3q]
                simp [Except.toOption]; rfl,
              by
                simp only [execInstPure, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                  applySimdSatResult, hnot3q]
                simp⟩
        · by_cases h10 : opcode == 0b01010#5
          · have hEq : opcode = 0b01010#5 := eq_of_beq h10; subst hEq
            have hValid' : u = false ∧ (size == 0b11#2 && !q) = false := by
              simp only [h0, h1, h5, h89b, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
                Bool.and_eq_true, Bool.not_eq_true'] at hValid
              exact hValid
            rcases hValid' with ⟨rfl, hnot3q⟩
            exact ⟨_, by simp only [evalSimdTwoRegMiscVal, hnot3q]; simp; rfl,
              by simp only [execInstPure, hnot3q]; simp⟩
          · by_cases h15 : opcode == 0b01111#5
            · have hEq : opcode = 0b01111#5 := eq_of_beq h15; subst hEq
              have hValid' : size.getLsbD 1 = true ∧ (size == 0b11#2 && !q) = false := by
                simp only [h0, h1, h5, h89b, h10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
                  Bool.and_eq_true, Bool.not_eq_true'] at hValid
                exact hValid
              rcases hValid' with ⟨hs1, hnot3q⟩
              exact ⟨_, by
                  simp only [evalSimdTwoRegMiscVal, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscExt,
                    hs1, hnot3q]
                  simp [Except.toOption]; rfl,
                by
                  simp only [execInstPure, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                    applySimdSatResult, hs1, hnot3q]
                  simp⟩
            · by_cases h18 : opcode == 0b10010#5
              · have hEq : opcode = 0b10010#5 := eq_of_beq h18; subst hEq
                have hValid' : u = false ∧ size ≠ 0b11#2 := by
                  simp only [h0, h1, h5, h89b, h10, h15, Bool.false_eq_true, beq_self_eq_true,
                    ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hValid
                  exact hValid
                rcases hValid' with ⟨rfl, hsz⟩
                have hne3 : (size != 0b11#2) = true := bne_iff_ne.mpr hsz
                cases q with
                | true =>
                    exact ⟨_, by
                        simp only [evalSimdTwoRegMiscVal, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscExt,
                          hne3]
                        simp [Except.toOption]; rfl,
                      by
                        simp only [execInstPure, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                          applySimdSatResult, hne3]
                        simp⟩
                | false =>
                    exact ⟨_, by
                        simp only [evalSimdTwoRegMiscVal, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscExt,
                          hne3]
                        simp [Except.toOption]; rfl,
                      by
                        simp only [execInstPure, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags,
                          applySimdSatResult, hne3]
                        simp [narrowSimdLanes_false_ignore_vd]⟩
              · simp [h0, h1, h5, h89b, h10, h15, h18] at hValid

private theorem simdAcrossLanes_step_aux {q u : Bool} {size : BitVec 2}
    {opcode : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdAcrossLanesValid q u size opcode = true) :
    ∃ res,
      evalSimdAcrossLanesVal q u size opcode (s.readVReg128 rn) = some res ∧
      execInstPure (.simdAcrossLanes q u size opcode rn rd) s =
        (s.writeVReg128 rd res).advancePC := by
  unfold simdAcrossLanesValid at hValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at hValid
  rcases hValid with ⟨⟨hsz3, hnot2q⟩, hop⟩
  have hsz3f : (size == 0b11#2) = false := by simp [hsz3]
  have hsz3ne : (size != 0b11#2) = true := bne_iff_ne.mpr hsz3
  rcases hop with ((rfl | rfl) | rfl) | ⟨hu, rfl⟩
  · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
      by simp only [execInstPure, hnot2q, hsz3f]; simp⟩
  · cases u
    · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
        by simp only [execInstPure, hnot2q, hsz3f]; simp⟩
    · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3ne]; simp; rfl,
        by simp only [execInstPure, hnot2q, hsz3ne]; simp⟩
  · exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
      by simp only [execInstPure, hnot2q, hsz3f]; simp⟩
  · subst hu
    exact ⟨_, by simp only [evalSimdAcrossLanesVal, hnot2q, hsz3f]; simp; rfl,
      by simp only [execInstPure, hnot2q, hsz3f]; simp⟩

private theorem simdImmShift_step_aux {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc : BitVec 5} {rn rd : VReg} (s : State)
    (hValid : simdImmShiftValid q op immh opc = true) :
    ∃ res,
      evalSimdImmShiftVal q op immh immb opc
        (if simdImmShiftReadsRd q op opc then s.readVReg128 rd else 0#128)
        (s.readVReg128 rn) = some res ∧
      execInstPure (.simdImmShift q op immh immb opc rn rd) s =
        (s.writeVReg128 rd res).advancePC := by
  unfold simdImmShiftValid at hValid
  by_cases h0 : immh == 0#4
  · simp [h0] at hValid
  · have h0f : (immh == 0#4) = false := by cases h : (immh == 0#4) <;> simp_all
    by_cases hShl : !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)
    · have hCond := hShl
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
      rcases hCond with ⟨⟨rfl, rfl⟩, hq⟩
      exact ⟨_, by simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hq]; simp; rfl,
        by simp only [execInstPure, h0f, hq]; simp⟩
    · by_cases hShll : opc == 0b10100#5 && !immh.getLsbD 3
      · have hCond := hShll
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
        rcases hCond with ⟨rfl, hb3⟩
        cases op with
        | true =>
            exact ⟨_, by simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hb3]; simp; rfl,
              by simp only [execInstPure, h0f, hb3]; simp⟩
        | false =>
            exact ⟨_, by
                simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hb3,
                  evalSimdImmShiftNonZeroExt]
                simp [Except.toOption]; rfl,
              by
                simp only [execInstPure, h0f, hb3, evalSimdImmShiftNonZeroExt,
                  evalSimdImmShiftNonZeroExtSatFlags, applySimdSatResult]
                simp⟩
      · by_cases hShr : (opc == 0b00000#5 || opc == 0b00010#5 ||
            opc == 0b00100#5 || opc == 0b00110#5) && !(immh.getLsbD 3 && !q)
        · have hCond := hShr
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨hopc, hq⟩
          rcases hopc with ((rfl | rfl) | rfl) | rfl
          · cases op with
            | true =>
                exact ⟨_, by simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hq]; simp; rfl,
                  by simp only [execInstPure, h0f, hq]; simp⟩
            | false =>
                exact ⟨_, by
                    simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hq,
                      evalSimdImmShiftNonZeroExt]
                    simp [Except.toOption]; rfl,
                  by
                    simp only [execInstPure, h0f, hq, evalSimdImmShiftNonZeroExt,
                      evalSimdImmShiftNonZeroExtSatFlags, applySimdSatResult]
                    simp [zipSimdLanes_ignore_snd]⟩
          · exact ⟨_, by
                simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hq,
                  evalSimdImmShiftNonZeroExt]
                simp [Except.toOption]; rfl,
              by
                simp only [execInstPure, h0f, hq, evalSimdImmShiftNonZeroExt,
                  evalSimdImmShiftNonZeroExtSatFlags, applySimdSatResult]
                simp⟩
          · exact ⟨_, by
                simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hq,
                  evalSimdImmShiftNonZeroExt]
                simp [Except.toOption]; rfl,
              by
                simp only [execInstPure, h0f, hq, evalSimdImmShiftNonZeroExt,
                  evalSimdImmShiftNonZeroExtSatFlags, applySimdSatResult]
                simp [zipSimdLanes_ignore_snd]⟩
          · exact ⟨_, by
                simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hq,
                  evalSimdImmShiftNonZeroExt]
                simp [Except.toOption]; rfl,
              by
                simp only [execInstPure, h0f, hq, evalSimdImmShiftNonZeroExt,
                  evalSimdImmShiftNonZeroExtSatFlags, applySimdSatResult]
                simp⟩
        · by_cases hSli : op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)
          · have hCond := hSli
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨rfl, hopc⟩, hq⟩
            rcases hopc with rfl | rfl <;>
              exact ⟨_, by simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hq]; simp; rfl,
                by simp only [execInstPure, h0f, hq]; simp⟩
          · by_cases hShrn : !op && (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3
            · have hCond := hShrn
              simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hCond
              rcases hCond with ⟨⟨rfl, hopc⟩, hb3⟩
              rcases hopc with rfl | rfl <;> cases q <;>
                exact ⟨_, by
                    simp only [evalSimdImmShiftVal, simdImmShiftReadsRd, h0f, hb3,
                      evalSimdImmShiftNonZeroExt]
                    simp [Except.toOption]; rfl,
                  by
                    simp only [execInstPure, h0f, hb3, evalSimdImmShiftNonZeroExt,
                      evalSimdImmShiftNonZeroExtSatFlags, applySimdSatResult,
                      narrowSimdLanes_false_ignore_vd]
                    simp []⟩
            · simp only [h0f, hShl, hShll, hShr, hSli, hShrn, Bool.false_eq_true, ↓reduceIte] at hValid

private theorem simdModImmRmw_cmode_props {cmode : BitVec 4} (h : simdModImmRmwValid cmode = true) :
    (cmode == 0b1110#4) = false ∧
    (cmode == 0b1111#4) = false ∧
    ((cmode &&& 0b1001#4) == 0b0000#4) = false ∧
    ((cmode &&& 0b1101#4) == 0b1000#4) = false ∧
    ((cmode &&& 0b1110#4) == 0b1100#4) = false := by
  revert cmode h; decide

private theorem simdModImmRmw_eval_eq {q op : Bool} {immb : BitVec 3} {opc : BitVec 5} {rn : VReg}
    (ho2 : opc.getLsbD 0 = false)
    (hValid : simdModImmRmwValid (opc.extractLsb' 1 4) = true)
    (vd : BitVec 128) :
    evalSimdModImmExt q op immb opc rn vd =
      .ok (evalSimdModImmRmwVal q op (opc.extractLsb' 1 4) (immb ++ rn) vd) := by
  have ⟨h14, h15, h0, h8, h12⟩ := simdModImmRmw_cmode_props hValid
  unfold evalSimdModImmExt evalSimdModImmRmwVal
  unfold simdModImmRmwValid at hValid
  simp only [ho2, Bool.false_eq_true, ↓reduceIte]
  cases op <;> simp [h14, h15, h0, h8, h12, hValid]

private theorem simdModImmRmw_step_aux {q op : Bool} {immb : BitVec 3} {opc : BitVec 5}
    {rn rd : VReg} (s : State)
    (ho2 : opc.getLsbD 0 = false)
    (hValid : simdModImmRmwValid (opc.extractLsb' 1 4) = true) :
    execInstPure (.simdImmShift q op 0#4 immb opc rn rd) s =
      (s.writeVReg128 rd (evalSimdModImmRmwVal q op (opc.extractLsb' 1 4) (immb ++ rn)
        (s.readVReg128 rd))).advancePC := by
  have ⟨h14, _, h0, h8, _⟩ := simdModImmRmw_cmode_props hValid
  simp only [execInstPure, beq_self_eq_true, ↓reduceIte, ho2, Bool.false_eq_true,
    h14, h0, h8, Bool.and_false, simdModImmRmw_eval_eq ho2 hValid, applySimdResult]

private theorem simdModImmRmw_evalPure {pc : BitVec 64} {q op : Bool} {immb : BitVec 3}
    {opc : BitVec 5} {rn rd : VReg} (rb : AtomSep.MachineRegs)
    (ho2 : opc.getLsbD 0 = false)
    (hValid : simdModImmRmwValid (opc.extractLsb' 1 4) = true) :
    AtomSep.evalSimdImmShiftPure? pc q op 0#4 immb opc rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (evalSimdModImmRmwVal q op (opc.extractLsb' 1 4) (immb ++ rn) (rb.readVReg128 rd))) := by
  have ⟨h14, _, h0, h8, _⟩ := simdModImmRmw_cmode_props hValid
  simp only [AtomSep.evalSimdImmShiftPure?, beq_self_eq_true, ↓reduceIte, ho2, Bool.false_eq_true,
    h14, h0, h8, Bool.and_false, simdModImmRmw_eval_eq ho2 hValid, AtomSep.liftSimdResult?]

private theorem simdInsDupKind?_cases {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    {kd : SimdInsDupKind} (hkd : simdInsDupKind? q op imm5 imm4 = some kd) :
    (imm5.extractLsb' 0 4 == 0#4) = false ∧
    match kd with
    | .dupGpr  => op = false ∧ imm4 = 0b0001#4 ∧ (simdInsDupEsize imm5 == 64 && !q) = false
    | .dupElem => op = false ∧ imm4 = 0b0000#4 ∧ (simdInsDupEsize imm5 == 64 && !q) = false
    | .insGpr  => q = true ∧ op = false ∧ imm4 = 0b0011#4
    | .umov    => op = false ∧ imm4 = 0b0111#4 ∧
        ((q && simdInsDupEsize imm5 == 64) || (!q && simdInsDupEsize imm5 < 64)) = true
    | .smov    => op = false ∧ imm4 = 0b0101#4 ∧
        ((q && simdInsDupEsize imm5 < 64) || (!q && simdInsDupEsize imm5 < 32)) = true
    | .insElem => q = true ∧ op = true := by
  unfold simdInsDupKind? at hkd
  by_cases h0 : imm5.extractLsb' 0 4 == 0#4
  · simp [h0] at hkd
  · have h0f : (imm5.extractLsb' 0 4 == 0#4) = false := by cases h : (imm5.extractLsb' 0 4 == 0#4) <;> simp_all
    refine ⟨h0f, ?_⟩
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hkd
    repeat' (first | (simp only [reduceCtorEq] at hkd) | (split at hkd))
    all_goals
      simp only [Option.some.injEq] at hkd; subst hkd
      rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      first
      | exact ⟨hc.1.1, hc.1.2, hc.2⟩
      | exact ⟨hc.1, hc.2⟩

private theorem evalPureInstr?_simdThreeSame (pc : BitVec 64) (q u : Bool) (size : BitVec 2)
    (rm : VReg) (opcode : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame q u size rm opcode rn rd) rb =
      AtomSep.evalSimdThreeSamePure? pc q u size rm opcode rn rd rb := rfl

private theorem evalPureInstr?_simdTwoRegMisc (pc : BitVec 64) (q u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc q u size opcode rn rd) rb =
      AtomSep.evalSimdTwoRegMiscPure? pc q u size opcode rn rd rb := rfl

private theorem evalPureInstr?_simdAcrossLanes (pc : BitVec 64) (q u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdAcrossLanes q u size opcode rn rd) rb =
      AtomSep.evalSimdAcrossLanesPure? pc q u size opcode rn rd rb := rfl

private theorem evalPureInstr?_simdPermute (pc : BitVec 64) (q : Bool) (size : BitVec 2)
    (rm : VReg) (opcode : BitVec 3) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute q size rm opcode rn rd) rb =
      AtomSep.evalSimdPermutePure? pc q size rm opcode rn rd rb := rfl

private theorem evalPureInstr?_simdExt (pc : BitVec 64) (q : Bool) (rm : VReg) (imm4 : BitVec 4)
    (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdExt q rm imm4 rn rd) rb =
      AtomSep.evalSimdExtPure? pc q rm imm4 rn rd rb := rfl

private theorem evalPureInstr?_simdInsDup (pc : BitVec 64) (q op : Bool) (imm5 : BitVec 5)
    (imm4 : BitVec 4) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup q op imm5 imm4 rn rd) rb =
      AtomSep.evalSimdInsDupPure? pc q op imm5 imm4 rn rd rb := rfl

private theorem evalPureInstr?_simdImmShift (pc : BitVec 64) (q op : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (opc : BitVec 5) (rn rd : VReg) (rb : AtomSep.MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift q op immh immb opc rn rd) rb =
      AtomSep.evalSimdImmShiftPure? pc q op immh immb opc rn rd rb := rfl

private theorem isCtPureNoEff_simdThreeSame (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 5) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdThreeSame q u size rm opcode rn rd) =
      isDitCovered (.simdThreeSame q u size rm opcode rn rd) :=
  Bool.and_true _

private theorem isCtPureNoEff_simdTwoRegMisc (q u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdTwoRegMisc q u size opcode rn rd) =
      isDitCovered (.simdTwoRegMisc q u size opcode rn rd) :=
  Bool.and_true _

private theorem isCtPureNoEff_simdImmShift (q op : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (opc : BitVec 5) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdImmShift q op immh immb opc rn rd) =
      isDitCovered (.simdImmShift q op immh immb opc rn rd) :=
  Bool.and_true _

private theorem isCtPureNoEff_simdThreeDiff (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 4) (rn rd : VReg) :
    AtomSep.Effects.isCtPureNoEff (.simdThreeDiff q u size rm opcode rn rd) =
      isDitCovered (.simdThreeDiff q u size rm opcode rn rd) :=
  Bool.and_true _

private theorem validSimdThreeDiff_ditCovered {q u : Bool} {size : BitVec 2} {rm : VReg}
    {opcode : BitVec 4} {rn rd : VReg}
    (hv : validSimdThreeDiff size opcode = true) :
    isDitCovered (.simdThreeDiff q u size rm opcode rn rd) = true := by
  simp [isDitCovered, simdThreeDiffOpTiming, hv]; rfl

private theorem evalSimdThreeDiff_ignore_vd {q u : Bool} {size : BitVec 2} {opcode : BitVec 4}
    (hNoRd : simdThreeDiffReadsRd q opcode = false) (vd vn vm : BitVec 128) :
    evalSimdThreeDiff q u size opcode vd vn vm = evalSimdThreeDiff q u size opcode 0#128 vn vm := by
  have hCases : ∀ (q' : Bool) (o : BitVec 4), simdThreeDiffReadsRd q' o = false →
      o = 0#4 ∨ o = 1#4 ∨ o = 2#4 ∨ o = 3#4 ∨ (q' = false ∧ o = 4#4) ∨
      (q' = false ∧ o = 6#4) ∨ o = 7#4 ∨ o = 9#4 ∨ o = 11#4 ∨ o = 12#4 ∨
      o = 13#4 ∨ o = 14#4 ∨ o = 15#4 := by decide
  rcases hCases q opcode hNoRd with
    rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem cryptoSha2Reg_step_aux {opcode : BitVec 5} (hv : cryptoSha2RegValid opcode = true)
    (vd vn : BitVec 128) :
    ∃ res,
      evalCryptoSha2Reg opcode (if cryptoSha2RegReadsRd opcode then vd else 0#128) vn = .ok res ∧
      evalCryptoSha2Reg opcode vd vn = .ok res := by
  have h : opcode = 0#5 ∨ opcode = 1#5 ∨ opcode = 2#5 := by
    simpa [cryptoSha2RegValid, Bool.or_eq_true, beq_iff_eq, or_assoc] using hv
  rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

private theorem cryptoSha3Reg_step_aux {opcode : BitVec 3} (hv : cryptoSha3RegValid opcode = true)
    (vd vn vm : BitVec 128) :
    ∃ res, evalCryptoSha3Reg opcode vd vn vm = .ok res := by
  have hCases : ∀ o : BitVec 3, cryptoSha3RegValid o = true →
      o = 0#3 ∨ o = 1#3 ∨ o = 2#3 ∨ o = 3#3 ∨ o = 5#3 ∨ o = 6#3 := by decide
  rcases hCases opcode hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem simdInsDup_evalPure_aux {pc : BitVec 64} {q op : Bool}
    {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : VReg} {kd : SimdInsDupKind}
    (rb : AtomSep.MachineRegs) (hkd : simdInsDupKind? q op imm5 imm4 = some kd) :
    (∃ rb', AtomSep.evalPureInstr? pc (.simdInsDup q op imm5 imm4 rn rd) rb =
      some (pc + 4#64, rb')) ∧
    (∀ st : State, (execInstPure (.simdInsDup q op imm5 imm4 rn rd) st).dit = st.dit) := by
  rcases simdInsDupKind?_cases hkd with ⟨h0f, hspec⟩
  cases kd with
  | dupGpr =>
      rcases hspec with ⟨rfl, rfl, hq64⟩
      simp only [simdInsDupEsize] at hq64
      exact ⟨⟨_, by
          rw [evalPureInstr?_simdInsDup]
          simp only [AtomSep.evalSimdInsDupPure?, h0f, hq64]
          simp; rfl⟩,
        fun st => by simp only [execInstPure, h0f, hq64]; simp [CpuState.advancePC, CpuState.writeVReg128]⟩
  | dupElem =>
      rcases hspec with ⟨rfl, rfl, hq64⟩
      simp only [simdInsDupEsize] at hq64
      exact ⟨⟨_, by
          rw [evalPureInstr?_simdInsDup]
          simp only [AtomSep.evalSimdInsDupPure?, h0f, hq64]
          simp; rfl⟩,
        fun st => by simp only [execInstPure, h0f, hq64]; simp [CpuState.advancePC, CpuState.writeVReg128]⟩
  | insGpr =>
      rcases hspec with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨_, by
          rw [evalPureInstr?_simdInsDup]
          simp only [AtomSep.evalSimdInsDupPure?, h0f]
          simp; rfl⟩,
        fun st => by simp only [execInstPure, h0f]; simp [CpuState.advancePC, CpuState.writeVReg128]⟩
  | umov =>
      rcases hspec with ⟨rfl, rfl, hcond⟩
      cases q <;>
        (cases hb1 : (imm5.extractLsb' 0 1 == 1#1) <;>
         cases hb2 : (imm5.extractLsb' 0 2 == 2#2) <;>
         cases hb3 : (imm5.extractLsb' 0 3 == 4#3) <;>
         (simp only [simdInsDupEsize, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte] at hcond;
          first
          | (simp at hcond; done)
          | exact ⟨⟨_, by
                rw [evalPureInstr?_simdInsDup]
                simp only [AtomSep.evalSimdInsDupPure?, h0f, hb1, hb2, hb3]
                simp; rfl⟩,
              fun st => by
                simp only [execInstPure, h0f, hb1, hb2, hb3]
                simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]⟩))
  | smov =>
      rcases hspec with ⟨rfl, rfl, hcond⟩
      cases q <;>
        (cases hb1 : (imm5.extractLsb' 0 1 == 1#1) <;>
         cases hb2 : (imm5.extractLsb' 0 2 == 2#2) <;>
         cases hb3 : (imm5.extractLsb' 0 3 == 4#3) <;>
         (simp only [simdInsDupEsize, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte] at hcond;
          first
          | (simp at hcond; done)
          | exact ⟨⟨_, by
                rw [evalPureInstr?_simdInsDup]
                simp only [AtomSep.evalSimdInsDupPure?, h0f, hb1, hb2, hb3]
                simp; rfl⟩,
              fun st => by
                simp only [execInstPure, h0f, hb1, hb2, hb3]
                simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]⟩))
  | insElem =>
      rcases hspec with ⟨rfl, rfl⟩
      exact ⟨⟨_, by
          rw [evalPureInstr?_simdInsDup]
          simp only [AtomSep.evalSimdInsDupPure?, h0f]
          simp; rfl⟩,
        fun st => by simp only [execInstPure, h0f]; simp [CpuState.advancePC, CpuState.writeVReg128]⟩

/-! ## 6. Exported Soundness Theorems -/

/-- Every classified `Arm64RawSimd` island has `rawId ≥ 0x100`, disjoint from legacy `0..11`. -/
public theorem arm64RawSimdClassify_disjoint_legacy {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc}
    (h : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    0x100 ≤ r := by
  cases insn <;> simp only [arm64RawSimdClassify] at h <;> try simp only [reduceCtorEq] at h
  case fmovGprVec | fpDataProc1 | fpDataProc2 | fpDataProc3 | fpImm
      | fpCompare | fpCondCompare | fpFixedConv
      | simdFabdScalar | simdIntToFpScalar | simdFpToIntScalar =>
      repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        exact SimdRawKey.toRawId_ge_0x100 _
  case simdThreeSame | simdTwoRegMisc | simdAcrossLanes | simdPermute | simdExt
      | simdDupScalar | cryptoSha2Reg | cryptoSha3Reg | simdThreeDiff =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        exact SimdRawKey.toRawId_ge_0x100 _
      · cases h
  case simdImmShift =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        exact SimdRawKey.toRawId_ge_0x100 _
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
          exact SimdRawKey.toRawId_ge_0x100 _
        · cases h
  case simdAddpScalar | simdTbl | cryptoSha512Reg2 | cryptoSha512Reg3 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
      exact SimdRawKey.toRawId_ge_0x100 _
  case simdInsDup =>
      repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        exact SimdRawKey.toRawId_ge_0x100 _

/-- `arm64RawSimdTable` returns `none` on all legacy IDs `< 0x100`. -/
public theorem arm64RawSimdTable_lt_0x100 {r : RawId} (h : r < 0x100) :
    arm64RawSimdTable r = none := by
  simp [arm64RawSimdTable, SimdRawKey.ofRawId?_lt_0x100 h]

/-- `arm64RawSimdRel` is `False` on all legacy IDs `< 0x100`. -/
public theorem arm64RawSimdRel_lt_0x100 {r : RawId} {ins outs : List Val} (h : r < 0x100) :
    ¬ arm64RawSimdRel r ins outs := by
  simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_lt_0x100 h]

/-- Output types of `arm64RawSimdRel` always match `arm64RawSimdTable`. -/
public theorem arm64RawSimdRel_tys {r : RawId} {ins outs : List Val}
    {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys))
    (hRel : arm64RawSimdRel r ins outs) :
    outs.map Val.ty = retTys := by
  cases hk : SimdRawKey.ofRawId? r with
  | none => simp [arm64RawSimdTable, hk] at hTbl
  | some k =>
      cases k with
      | scalarToV128 w =>
          cases w <;>
            simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
              Option.some.injEq, Prod.mk.injEq] at hTbl hRel <;>
            rcases hTbl with ⟨_, _, rfl⟩ <;>
            (split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl))
      | v128ToScalar w =>
          cases w <;>
            simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
              Option.some.injEq, Prod.mk.injEq] at hTbl hRel <;>
            rcases hTbl with ⟨_, _, rfl⟩ <;>
            (split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl))
      | simdReplicate q size =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
      | fmovWFromS | fmovXFromD | fmovXFromVD1 | fmovSFromW | fmovDFromX | fmovVD1FromX
      | fmovSFromS | fmovDFromD
      | fmulF32 | fmulF64 | fnegF32 | fnegF64 | fmovF32 | fmovF64
      | faddF64 | fsubF64 | scvtfF64S32 | scvtfF64S64
      | fmovZero | fmovVD1Zero | fabsF32 | fabsF64 | fsqrtF32 | fcvt32To64 | fcvt64To32
      | scvtfF32S32 | scvtfF32S64 | fabdF32 | fabdF64
      | simdIntToFpScalar _ _ | simdFpToIntScalar _ _
      | fcvtIntF64 _ _ _ | fcvtIntF32 _ _ _ | fcvta _ _ _ | fccmp _ _ _ _
      | ucvtfF32U32 | ucvtfF32U64 | ucvtfF64U32 | ucvtfF64U64
      | addpScalar =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
      | fp3Op isF64 _ _ | fmovImm isF64 _ =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          split at hRel
          · cases isF64 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRel; cases hRel; rfl)
          · simp only [reduceCtorEq] at hRel
      | fp2Op isF64 opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel
            · cases isF64 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRel; cases hRel; rfl)
            · simp only [reduceCtorEq] at hRel
          · cases hTbl
      | frintF64 opc3 | frintF32 opc3 =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
          · cases hTbl
      | fcmpF64 withZero _ | fcmpF32 withZero _ =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          cases withZero <;>
            (simp only [Bool.false_eq_true, ↓reduceIte] at hRel;
             split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl))
      | fpFixedToF64 sf _ scale | fcvtzFixedF64 sf _ scale
      | fpFixedToF32 sf _ scale | fcvtzFixedF32 sf _ scale =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
          · cases hTbl
      | preserveLow64 =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          rcases hRel with ⟨_, _, _, rfl, _⟩
          rfl
      | threeSame q u size opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel
            · split at hRel <;> try simp only [reduceCtorEq] at hRel
              rcases Option.map_eq_some_iff.mp hRel with ⟨v, _, rfl⟩; rfl
            · split at hRel <;> (split at hRel <;> try simp only [reduceCtorEq] at hRel) <;>
                (rcases Option.map_eq_some_iff.mp hRel with ⟨v, _, rfl⟩; rfl)
          · cases hTbl
      | twoRegMisc q u size opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> (split at hRel <;> try simp only [reduceCtorEq] at hRel) <;>
              (rcases Option.map_eq_some_iff.mp hRel with ⟨v, _, rfl⟩; rfl)
          · cases hTbl
      | acrossLanes q u size opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> try simp only [reduceCtorEq] at hRel
            rcases Option.map_eq_some_iff.mp hRel with ⟨v, _, rfl⟩
            rfl
          · cases hTbl
      | permute q size opcode | ext q imm4 =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
          · cases hTbl
      | tbl q len isTbx =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, evalSimdTblArgs, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          split at hRel
          · split at hRel <;> try simp only [reduceCtorEq] at hRel
            split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
          · split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
      | dupScalar imm5 =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
          · cases hTbl
      | cryptoSha2Reg opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> (split at hRel <;> try simp only [reduceCtorEq] at hRel) <;>
              (rcases Option.map_eq_some_iff.mp hRel with ⟨v, _, rfl⟩; rfl)
          · cases hTbl
      | cryptoSha3Reg opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> try simp only [reduceCtorEq] at hRel
            rcases Option.map_eq_some_iff.mp hRel with ⟨v, _, rfl⟩; rfl
          · cases hTbl
      | cryptoSha512Reg2 =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
      | cryptoSha512Reg3 opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
            Option.some.injEq, Prod.mk.injEq] at hTbl hRel
          rcases hTbl with ⟨_, _, rfl⟩
          split at hRel <;>
            (split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl))
      | threeDiff q u size opcode =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;>
              (split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl))
          · cases hTbl
      | simdLaneInsert w idx | simdLaneExtract w idx =>
          cases w <;>
            simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk,
              Option.some.injEq, Prod.mk.injEq] at hTbl hRel <;>
            rcases hTbl with ⟨_, _, rfl⟩ <;>
            (split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl))
      | simdDeinterleave q size selemSub2 regIdx | simdInterleave q size selemSub2 regIdx =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
          · cases hTbl
      | insDup q op imm5 imm4 =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          cases hkd : simdInsDupKind? q op imm5 imm4 with
          | none => simp [hkd] at hTbl
          | some kd =>
              cases kd <;>
                simp only [hkd, Option.some.injEq, Prod.mk.injEq] at hTbl hRel <;>
                rcases hTbl with ⟨_, _, rfl⟩ <;>
                (split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl))
      | immShift q op immh immb opc =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> (split at hRel <;> try simp only [reduceCtorEq] at hRel) <;>
              (rcases Option.map_eq_some_iff.mp hRel with ⟨v, _, rfl⟩; rfl)
          · cases hTbl
      | modImmRmw q op cmode imm8 =>
          simp only [arm64RawSimdTable, arm64RawSimdRel, arm64RawSimdEval, hk] at hTbl hRel
          split at hTbl
          · rename_i hv
            simp only [hv, ↓reduceIte] at hRel
            simp only [Option.some.injEq, Prod.mk.injEq] at hTbl
            rcases hTbl with ⟨_, _, rfl⟩
            split at hRel <;> first | (simp only [reduceCtorEq] at hRel) | (cases hRel; rfl)
          · cases hTbl

/-- Output length of `arm64RawSimdRel` matches `rawRetTys arm64RawSimdTable r`. -/
public theorem arm64RawSimdRel_len {r : RawId} {ins outs : List Val}
    (hRel : arm64RawSimdRel r ins outs) :
    outs.length = (rawRetTys arm64RawSimdTable r).length := by
  cases hTbl : arm64RawSimdTable r with
  | none =>
      exfalso
      unfold arm64RawSimdTable at hTbl
      unfold arm64RawSimdRel arm64RawSimdEval at hRel
      cases hk : SimdRawKey.ofRawId? r with
      | none => simp [hk] at hRel
      | some k =>
          simp only [hk] at hTbl hRel
          cases k <;> simp_all
          all_goals
            split at hTbl <;> simp_all
  | some spec =>
      rcases spec with ⟨eff, timing, retTys⟩
      rw [rawRetTys_eq_of_table hTbl]
      have ht := arm64RawSimdRel_tys hTbl hRel
      simpa using congrArg List.length ht

/-- Every input and output location of a classified `Arm64RawSimd` island is eligible (non-`sp`). -/
public theorem arm64RawSimd_eligible (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc)
    (h : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    Arm64Loc.eligibleIslandLocs inLocs = true ∧ Arm64Loc.eligibleIslandLocs outLocs = true := by
  cases insn <;> simp only [arm64RawSimdClassify] at h <;> try simp only [reduceCtorEq] at h
  case fmovGprVec | fpDataProc1 | fpDataProc2 | fpDataProc3 | fpImm
      | fpCondCompare | fpFixedConv
      | simdFabdScalar | simdIntToFpScalar | simdFpToIntScalar =>
      repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  case fpCompare _ _ _ _ opcode2 =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        cases opcode2.getLsbD 3 <;> exact ⟨rfl, rfl⟩
      · cases h
  case simdThreeSame q u size rm opcode rn rd =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        cases simdThreeSameReadsRd u size opcode
        · cases (opcode == 0b00101#5) <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · cases h
  case simdTwoRegMisc q u size opcode rn rd =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        cases simdTwoRegMiscReadsRd q opcode <;> exact ⟨rfl, rfl⟩
      · cases h
  case simdAcrossLanes | simdPermute | simdExt | simdDupScalar | cryptoSha3Reg =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · cases h
  case cryptoSha2Reg opcode _ _ =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        cases cryptoSha2RegReadsRd opcode <;> exact ⟨rfl, rfl⟩
      · cases h
  case cryptoSha512Reg2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  case cryptoSha512Reg3 opcode _ _ _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      cases cryptoSha512Reg3ReadsRd opcode <;> exact ⟨rfl, rfl⟩
  case simdThreeDiff q _ _ _ opcode _ _ =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        cases simdThreeDiffReadsRd q opcode <;> exact ⟨rfl, rfl⟩
      · cases h
  case simdAddpScalar =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  case simdTbl q rm len isTbx rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      cases isTbx <;> induction len using bv2_elim <;> exact ⟨rfl, rfl⟩
  case simdInsDup =>
      repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  case simdImmShift q op immh immb opc rn rd =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        cases simdImmShiftReadsRd q op opc <;> exact ⟨rfl, rfl⟩
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · cases h

/-- Every classified `Arm64RawSimd` island is registered in `arm64RawSimdTable` with matching
    output location types. -/
public theorem arm64RawSimd_table_ok (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc)
    (h : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    ∃ eff timing retTys,
      arm64RawSimdTable r = some (eff, timing, retTys) ∧
      outLocs.map Arm64Loc.ty = retTys := by
  cases insn <;> simp only [arm64RawSimdClassify] at h <;> try simp only [reduceCtorEq] at h
  case fmovGprVec | fpDataProc3 | fpImm | fpCompare | fpCondCompare
      | simdFabdScalar | simdIntToFpScalar | simdFpToIntScalar =>
      repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
        exact ⟨_, _, _, by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]; rfl, rfl⟩
  case fpDataProc2 _ _ opcode _ _ =>
      repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
        first
        | exact ⟨_, _, _, by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]; rfl, rfl⟩
        | (have hVal : fp2OpValid opcode = true := by
             rename_i hFp2 _
             exact (Bool.and_eq_true _ _ ▸ hFp2).2
           exact ⟨_, _, _,
             by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte]; rfl, rfl⟩)
  case fpDataProc1 _ opcode _ _ =>
      repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
        first
        | exact ⟨_, _, _, by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]; rfl, rfl⟩
        | (have hVal : frintF64Valid (opcode.truncate 3) = true := by
             rename_i hFr _ _
             exact (Bool.and_eq_true _ _ ▸ hFr).2
           exact ⟨_, _, _,
             by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte]; rfl, rfl⟩)
  case fpFixedConv =>
      split at h
      · rename_i hv
        have hSc : fpFixedConvScaleValid _ _ = true := (Bool.and_eq_true _ _ ▸ hv).2
        repeat' (first | (simp only [reduceCtorEq] at h) | (split at h))
        all_goals
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
          exact ⟨_, _, _,
            by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hSc, ↓reduceIte]; rfl, rfl⟩
      · cases h
  case simdThreeSame | simdTwoRegMisc | simdAcrossLanes | simdPermute | simdExt
      | simdDupScalar | cryptoSha2Reg | cryptoSha3Reg | simdThreeDiff =>
      split at h
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
        exact ⟨_, _, _,
          by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte]; rfl, rfl⟩
      · cases h
  case simdImmShift =>
      split at h
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
        exact ⟨_, _, _,
          by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte]; rfl, rfl⟩
      · split at h
        · rename_i hrmw
          simp only [Bool.and_eq_true] at hrmw
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
          exact ⟨_, _, _,
            by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hrmw.2, ↓reduceIte]; rfl, rfl⟩
        · cases h
  case simdAddpScalar | simdTbl | cryptoSha512Reg2 | cryptoSha512Reg3 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩
      exact ⟨_, _, _, by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]; rfl, rfl⟩
  case simdInsDup q op imm5 imm4 rn rd =>
      cases hkd : simdInsDupKind? q op imm5 imm4 with
      | none => simp [hkd] at h
      | some kd =>
          cases kd <;> simp only [hkd] at h <;> (try split at h <;> try simp only [reduceCtorEq] at h) <;>
            (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, rfl⟩;
             exact ⟨_, _, _,
               by simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hkd]; rfl, rfl⟩)

private abbrev Arm64RawSimdStepPost (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) (timing : RawTiming) (s : State) : Prop :=
  ∃ outs,
    arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
    { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
      Arm64Loc.writeLocs s (outLocs.zip outs) ∧
    (execInstPure insn s).pc = s.pc + 4#64 ∧
    (execInstPure insn s).status = .Running ∧
    (execInstPure insn s).dit = s.dit ∧
    (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
    (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
      execInstPure insn s = (Arm64Loc.writeLocs s (outLocs.zip outs)).advancePC)

private theorem arm64RawSimd_step_sound_fmovGprVec {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fmovGprVec sf ftype rmode opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fmovGprVec sf ftype rmode opcode rn rd) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hOp6
        split at hCls
        · rename_i hRd
          split at hCls
          · rename_i h1
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
            apply step_sound_gpr hRun
            · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
            · simp [execInstPure, hOp6, h1, CpuState.writeReg32, CpuState.readVReg32]
          · split at hCls
            · rename_i h1 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
              apply step_sound_gpr hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
              · simp [execInstPure, hOp6, h1, h2, CpuState.readVReg64]
            · split at hCls
              · rename_i h1 h2 h3
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                apply step_sound_gpr hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
                · simp [execInstPure, hOp6, h1, h2, h3]
              · cases hCls
        · cases hCls
      · rename_i hOp6
        split at hCls
        · rename_i hOp7
          split at hCls
          · rename_i hRn
            split at hCls
            · rename_i h1
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
              apply step_sound_vreg hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_gpr]; rfl
              · simp [execInstPure, hOp6, hOp7, h1, CpuState.writeVReg32, CpuState.readReg32]
            · split at hCls
              · rename_i h1 h2
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                apply step_sound_vreg hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_gpr]; rfl
                · simp [execInstPure, hOp6, hOp7, h1, h2, CpuState.writeVReg64]
              · split at hCls
                · rename_i h1 h2 h3
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                  apply step_sound_vreg hRun
                  · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                      readLoc_ofVReg, readLoc_gpr]; rfl
                  · simp [execInstPure, hOp6, hOp7, h1, h2, h3]
                · cases hCls
          · rename_i hRn
            have hRn31 : rn = 31#5 := bv5_eq_31_of_not_lt hRn
            subst hRn31
            split at hCls
            · rename_i h1
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
              apply step_sound_vreg hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; rfl
              · simp [execInstPure, hOp6, hOp7, h1, Reg.fromZRBits, CpuState.writeVReg32,
                  CpuState.readReg32, CpuState.readReg64]
            · split at hCls
              · rename_i h1 h2
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                apply step_sound_vreg hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; rfl
                · simp [execInstPure, hOp6, hOp7, h1, h2, Reg.fromZRBits, CpuState.writeVReg64,
                    CpuState.readReg64]
              · split at hCls
                · rename_i h1 h2 h3
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                  apply step_sound_vreg hRun
                  · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                      readLoc_ofVReg]; rfl
                  · simp [execInstPure, hOp6, hOp7, h1, h2, h3, Reg.fromZRBits, CpuState.readReg64]
                · cases hCls
        · rename_i hOp7
          split at hCls
          · rename_i hUcvtf
            have hRmOp : rmode = 0b00#2 ∧ opcode = 0b011#3 := by
              simpa [Bool.and_eq_true, beq_iff_eq] using hUcvtf
            rcases hRmOp with ⟨rfl, rfl⟩
            split at hCls
            · rename_i hRn
              split at hCls
              · rename_i h1
                have h1' : sf = false ∧ ftype = 0b00#2 := by
                  simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h1
                rcases h1' with ⟨rfl, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                  Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                apply step_sound_vreg_varTime_orFpsr hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_gpr]; rfl
                · simp [execInstPure, CpuState.writeVReg32, CpuState.readReg32]; rfl
              · split at hCls
                · rename_i _ h2
                  have h2' : sf = true ∧ ftype = 0b00#2 := by
                    simpa [Bool.and_eq_true, beq_iff_eq] using h2
                  rcases h2' with ⟨rfl, rfl⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                  simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                    Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                  apply step_sound_vreg_varTime_orFpsr hRun
                  · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_gpr]; rfl
                  · simp [execInstPure, CpuState.writeVReg32]; rfl
                · split at hCls
                  · rename_i _ _ h3
                    have h3' : sf = false ∧ ftype = 0b01#2 := by
                      simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h3
                    rcases h3' with ⟨rfl, rfl⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                    simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                      Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                    apply step_sound_vreg_varTime_orFpsr hRun
                    · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_gpr]; rfl
                    · simp [execInstPure, CpuState.writeVReg64, CpuState.readReg32]; rfl
                  · split at hCls
                    · rename_i _ _ _ h4
                      have h4' : sf = true ∧ ftype = 0b01#2 := by
                        simpa [Bool.and_eq_true, beq_iff_eq] using h4
                      rcases h4' with ⟨rfl, rfl⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                        Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                      apply step_sound_vreg_varTime_orFpsr hRun
                      · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_gpr]; rfl
                      · simp [execInstPure, CpuState.writeVReg64]; rfl
                    · cases hCls
            · cases hCls
          · split at hCls
            · rename_i _ hScvtf
              have hSc : rmode = 0b00#2 ∧ opcode = 0b010#3 ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hScvtf
              rcases hSc with ⟨rfl, rfl, hFt⟩
              split at hCls
              · rename_i hRn
                rcases hFt with rfl | rfl <;> cases sf <;>
                  (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                     Bool.not_false, Bool.not_true, Bool.false_eq_true,
                     ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
                   rcases hCls with ⟨rfl, rfl, rfl⟩;
                   simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                     Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
                   apply step_sound_vreg_varTime_orFpsr hRun
                   · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_gpr]; rfl
                   · simp [execInstPure, CpuState.writeVReg32, CpuState.writeVReg64, CpuState.readReg32]; rfl)
              · cases hCls
            · split at hCls
              · rename_i _ _ hFcvt
                have hFc : (opcode = 0b000#3 ∨ opcode = 0b001#3) ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFcvt
                rcases hFc with ⟨hOp01, hFt⟩
                split at hCls
                · rename_i hRd
                  rcases hFt with rfl | rfl <;>
                    (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                       Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
                     rcases hCls with ⟨rfl, rfl, rfl⟩;
                     simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                       Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
                     rcases hOp01 with rfl | rfl <;> cases sf <;>
                       (apply step_sound_gpr_varTime_orFpsr hRun
                        · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
                        · simp [execInstPure, CpuState.writeReg32, CpuState.readVReg32, CpuState.readVReg64]; rfl))
                · cases hCls
              · split at hCls
                · rename_i _ _ _ hFcvta
                  have hFa : rmode = 0b00#2 ∧ (opcode = 0b100#3 ∨ opcode = 0b101#3) ∧
                      (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                    simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFcvta
                  rcases hFa with ⟨rfl, hOp45, hFt⟩
                  split at hCls
                  · rename_i hRd
                    simp only [Option.some.injEq, Prod.mk.injEq] at hCls
                    rcases hCls with ⟨rfl, rfl, rfl⟩
                    simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                      Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                    rcases hFt with rfl | rfl <;> rcases hOp45 with rfl | rfl <;> cases sf <;>
                      (apply step_sound_gpr_varTime_orFpsr hRun
                       · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
                       · simp [execInstPure, CpuState.writeReg32, CpuState.readVReg32, CpuState.readVReg64]; rfl)
                  · cases hCls
                · cases hCls

private theorem arm64RawSimd_step_sound_fpDataProc1 {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc1 ftype opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpDataProc1 ftype opcode rn rd) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hOp0; have hEq : opcode = 0b000000#6 := eq_of_beq hOp0; subst hEq
        split at hCls
        · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
          apply step_sound_vreg hRun
          · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
          · simp [execInstPure, CpuState.writeVReg32, CpuState.readVReg32]
        · split at hCls
          · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
            apply step_sound_vreg hRun
            · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
            · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg64]
          · cases hCls
      · split at hCls
        · rename_i _ hOp1; have hEq : opcode = 0b000001#6 := eq_of_beq hOp1; subst hEq
          split at hCls
          · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
            apply step_sound_vreg hRun
            · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
            · simp [execInstPure, CpuState.writeVReg32, CpuState.readVReg32]
          · split at hCls
            · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
              apply step_sound_vreg hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
              · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg64]
            · cases hCls
        · split at hCls
          · rename_i _ _ hOp2; have hEq : opcode = 0b000010#6 := eq_of_beq hOp2; subst hEq
            split at hCls
            · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
              apply step_sound_vreg hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
              · simp [execInstPure, CpuState.writeVReg32, CpuState.readVReg32]
            · split at hCls
              · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                apply step_sound_vreg hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
                · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg64]
              · cases hCls
          · split at hCls
            · rename_i _ _ _ hSqrt
              have hSq : ftype = 0b00#2 ∧ opcode = 0b000011#6 := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hSqrt
              rcases hSq with ⟨rfl, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              apply step_sound_vreg_varTime_orFpsr hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
              · simp [execInstPure, CpuState.writeVReg32, CpuState.readVReg32]; rfl
            · split at hCls
              · rename_i _ _ _ _ hCvt3264
                have hC : ftype = 0b00#2 ∧ opcode = 0b000101#6 := by
                  simpa [Bool.and_eq_true, beq_iff_eq] using hCvt3264
                rcases hC with ⟨rfl, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                  Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                apply step_sound_vreg_varTime_orFpsr hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
                · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg32]; rfl
              · split at hCls
                · rename_i _ _ _ _ _ hCvt6432
                  have hC : ftype = 0b01#2 ∧ opcode = 0b000100#6 := by
                    simpa [Bool.and_eq_true, beq_iff_eq] using hCvt6432
                  rcases hC with ⟨rfl, rfl⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                  simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                    Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                  apply step_sound_vreg_varTime_orFpsr hRun
                  · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
                  · simp [execInstPure, CpuState.writeVReg32, CpuState.readVReg64]; rfl
                · split at hCls
                  · rename_i _ _ _ _ _ _ hFrint
                    have hFr : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ opcode.extractLsb' 3 3 = 0b001#3 ∧
                        frintF64Valid (opcode.truncate 3) = true := by
                      simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFrint
                    rcases hFr with ⟨hFt, hHi, hVal⟩
                    rcases hFt with rfl | rfl
                    · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls
                      rcases hCls with ⟨rfl, rfl, rfl⟩
                      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                      rcases frint_opcode_cases hHi hVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        (apply step_sound_vreg_varTime_orFpsr hRun
                         · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                             frintF64Valid, readLoc_ofVReg]; rfl
                         · simp [execInstPure, CpuState.writeVReg32, CpuState.readVReg32]; rfl)
                    · simp only [show (0b01#2 == 0b00#2) = false from rfl, Bool.false_eq_true,
                        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls
                      rcases hCls with ⟨rfl, rfl, rfl⟩
                      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                      rcases frint_opcode_cases hHi hVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        (apply step_sound_vreg_varTime_orFpsr hRun
                         · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                             frintF64Valid, readLoc_ofVReg]; rfl
                         · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg64]; rfl)
                  · cases hCls

private theorem arm64RawSimd_step_sound_fpDataProc2 {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (ftype : BitVec 2) (rm : VReg) (opcode : BitVec 4) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc2 ftype rm opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpDataProc2 ftype rm opcode rn rd) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hOp0; have hEq : opcode = 0b0000#4 := eq_of_beq hOp0; subst hEq
        split at hCls
        · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
            Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
          apply step_sound_vreg_varTime_orFpsr hRun
          · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
          · simp [execInstPure, CpuState.writeVReg32, CpuState.readVReg32]; rfl
        · split at hCls
          · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
            simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
              Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
            apply step_sound_vreg_varTime_orFpsr hRun
            · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
            · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg64]; rfl
          · cases hCls
      · split at hCls
        · cases hCls
        · split at hCls
          · rename_i _ _ hAdd
            have hA : ftype = 0b01#2 ∧ opcode = 0b0010#4 := by
              simpa [Bool.and_eq_true, beq_iff_eq] using hAdd
            rcases hA with ⟨rfl, rfl⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
            simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
              Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
            apply step_sound_vreg_varTime_orFpsr hRun
            · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
            · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg64]; rfl
          · split at hCls
            · rename_i _ _ _ hSub
              have hS : ftype = 0b01#2 ∧ opcode = 0b0011#4 := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hSub
              rcases hS with ⟨rfl, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              apply step_sound_vreg_varTime_orFpsr hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
              · simp [execInstPure, CpuState.writeVReg64, CpuState.readVReg64]; rfl
            · split at hCls
              · rename_i _ _ _ _ hFp2
                have h2 : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fp2OpValid opcode = true := by
                  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFp2
                rcases h2 with ⟨hFt, hVal⟩
                have hLe : opcode ≤ 0b1000#4 := of_decide_eq_true hVal
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                rcases hFt with rfl | rfl <;>
                  (apply step_sound_vreg_varTime_orFpsr hRun
                   · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hVal, readLoc_ofVReg]; rfl
                   · simp [execInstPure, hLe, CpuState.writeVReg32, CpuState.writeVReg64,
                       CpuState.readVReg32, CpuState.readVReg64]; rfl)
              · cases hCls

private theorem arm64RawSimd_step_sound_fpDataProc3 {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (ftype : BitVec 2) (o1 : Bool) (rm : VReg) (o0 : Bool) (ra rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc3 ftype o1 rm o0 ra rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpDataProc3 ftype o1 rm o0 ra rn rd) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFt
        have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hFt
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
          Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        rcases hF with rfl | rfl <;>
          (apply step_sound_vreg_varTime_orFpsr hRun
           · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
           · simp [execInstPure, CpuState.writeVReg32, CpuState.writeVReg64,
               CpuState.readVReg32, CpuState.readVReg64]; rfl)
      · cases hCls

private theorem arm64RawSimd_step_sound_fpImm {r : RawId}
    {inLocs outLocs : List Arm64Loc} {timing : RawTiming}
    (s : State) (hRun : s.status = .Running)
    (ftype : BitVec 2) (imm8 : BitVec 8) (rd : VReg)
    (hCls : arm64RawSimdClassify (.fpImm ftype imm8 rd) = some (r, inLocs, outLocs)) :
    Arm64RawSimdStepPost (.fpImm ftype imm8 rd) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFt
        have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hFt
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        rcases hF with rfl | rfl <;>
          (apply step_sound_vreg hRun
           · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; rfl
           · simp [execInstPure, CpuState.writeVReg32, CpuState.writeVReg64])
      · cases hCls

private theorem arm64RawSimd_step_sound_fpCompare {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (ftype : BitVec 2) (rm : VReg) (op : BitVec 2) (rn : VReg) (opcode2 : BitVec 5)
    (hCls : arm64RawSimdClassify (.fpCompare ftype rm op rn opcode2) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpCompare ftype rm op rn opcode2) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hCmp
        have hC : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ op = 0b00#2 ∧
            (opcode2 = 0b00000#5 ∨ opcode2 = 0b01000#5 ∨
             opcode2 = 0b10000#5 ∨ opcode2 = 0b11000#5) := by
          simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc, or_assoc] using hCmp
        rcases hC with ⟨hFt, rfl, hOp2⟩
        rcases hFt with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
            Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
          rcases hOp2 with rfl | rfl | rfl | rfl <;>
            (apply step_sound_flags_varTime_orFpsr hRun
             · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]
               exact ⟨rfl, rfl, rfl, rfl⟩
             · simp [execInstPure, CpuState.readVReg32]; rfl)
        · simp only [show (0b01#2 == 0b00#2) = false from rfl, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, rfl, rfl⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
            Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
          rcases hOp2 with rfl | rfl | rfl | rfl <;>
            (apply step_sound_flags_varTime_orFpsr hRun
             · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]
               exact ⟨rfl, rfl, rfl, rfl⟩
             · simp [execInstPure, CpuState.readVReg64]; rfl)
      · cases hCls

private theorem arm64RawSimd_step_sound_fpCondCompare {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4) (rn : VReg) (op : Bool) (nzcv : BitVec 4)
    (hCls : arm64RawSimdClassify (.fpCondCompare ftype rm cond rn op nzcv) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpCondCompare ftype rm cond rn op nzcv) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFt
        have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hFt
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
          Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        rcases hF with rfl | rfl <;>
          (apply step_sound_flags_varTime_orFpsr hRun
           · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, Arm64Loc.readLoc]
             rfl
           · simp [execInstPure, CpuState.readVReg32, CpuState.readVReg64]; rfl)
      · cases hCls

private theorem arm64RawSimd_step_sound_fpFixedConv {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (scale : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpFixedConv sf ftype rmode opcode scale rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdStepPost (.fpFixedConv sf ftype rmode opcode scale rn rd) r inLocs outLocs timing s := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFtSc
        have hFS : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fpFixedConvScaleValid sf scale = true := by
          simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFtSc
        rcases hFS with ⟨hFt, hVal⟩
        have hNotUndef := fpFixedConv_not_undef hVal
        split at hCls
        · rename_i hToFp
          have hRmOp : rmode = 0b00#2 ∧ (opcode = 0b010#3 ∨ opcode = 0b011#3) := by
            simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToFp
          rcases hRmOp with ⟨rfl, hOp23⟩
          split at hCls
          · rename_i hRn
            rcases hFt with rfl | rfl <;>
              (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                 Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
               rcases hCls with ⟨rfl, rfl, rfl⟩;
               simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                 Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
               rcases hOp23 with rfl | rfl <;> cases sf <;>
                 (apply step_sound_vreg_varTime_orFpsr hRun
                  · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                      hVal, readLoc_gpr]; rfl
                  · simp [execInstPure, hNotUndef, CpuState.writeVReg32, CpuState.writeVReg64,
                      CpuState.readReg32]; rfl))
          · cases hCls
        · split at hCls
          · rename_i _ hToInt
            have hRmOp : rmode = 0b11#2 ∧ (opcode = 0b000#3 ∨ opcode = 0b001#3) := by
              simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToInt
            rcases hRmOp with ⟨rfl, hOp01⟩
            split at hCls
            · rename_i hRd
              rcases hFt with rfl | rfl <;>
                (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                   Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
                 rcases hCls with ⟨rfl, rfl, rfl⟩;
                 simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                   Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
                 rcases hOp01 with rfl | rfl <;> cases sf <;>
                   (apply step_sound_gpr_varTime_orFpsr hRun
                    · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                        hVal, readLoc_ofVReg]; rfl
                    · simp [execInstPure, hNotUndef, CpuState.writeReg32, CpuState.readVReg32,
                        CpuState.readVReg64]; rfl))
            · cases hCls
          · cases hCls
      · cases hCls

/-- Single-step architectural soundness of every classified `Arm64RawSimd` island:
    `execInstPure insn s` never faults, advances `pc` by 4, preserves `dit` (and `fpsr` whenever
    `timing = .ditSafe`), and writes the exact outputs related by `arm64RawSimdRel`. -/
public theorem arm64RawSimd_step_sound {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (s : State) (hRun : s.status = .Running)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    ∃ outs,
      arm64RawSimdRel r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } =
        Arm64Loc.writeLocs s (outLocs.zip outs) ∧
      (execInstPure insn s).pc = s.pc + 4#64 ∧
      (execInstPure insn s).status = .Running ∧
      (execInstPure insn s).dit = s.dit ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true → (execInstPure insn s).fpsr = s.fpsr) ∧
      (timing = .ditSafe → arm64RawSimdPreservesFpsr r = true →
        execInstPure insn s = (Arm64Loc.writeLocs s (outLocs.zip outs)).advancePC) := by
  cases insn
  case fmovGprVec sf ftype rmode opcode rn rd =>
      exact arm64RawSimd_step_sound_fmovGprVec s hRun sf ftype rmode opcode rn rd hCls hTbl
  case fpDataProc1 ftype opcode rn rd =>
      exact arm64RawSimd_step_sound_fpDataProc1 s hRun ftype opcode rn rd hCls hTbl
  case fpDataProc2 ftype rm opcode rn rd =>
      exact arm64RawSimd_step_sound_fpDataProc2 s hRun ftype rm opcode rn rd hCls hTbl
  case fpDataProc3 ftype o1 rm o0 ra rn rd =>
      exact arm64RawSimd_step_sound_fpDataProc3 s hRun ftype o1 rm o0 ra rn rd hCls hTbl
  case fpImm ftype imm8 rd =>
      exact arm64RawSimd_step_sound_fpImm s hRun ftype imm8 rd hCls
  case fpCompare ftype rm op rn opcode2 =>
      exact arm64RawSimd_step_sound_fpCompare s hRun ftype rm op rn opcode2 hCls hTbl
  case fpCondCompare ftype rm cond rn op nzcv =>
      exact arm64RawSimd_step_sound_fpCondCompare s hRun ftype rm cond rn op nzcv hCls hTbl
  case fpFixedConv sf ftype rmode opcode scale rn rd =>
      exact arm64RawSimd_step_sound_fpFixedConv s hRun sf ftype rmode opcode scale rn rd hCls hTbl
  case simdFabdScalar is64 rm rn rd =>
      simp only [arm64RawSimdClassify, Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩
      cases is64 <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
           Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
         apply step_sound_vreg_varTime_orFpsr hRun
         · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
         · simp [execInstPure, CpuState.writeVReg32, CpuState.writeVReg64,
             CpuState.readVReg32, CpuState.readVReg64]; rfl)
  case simdIntToFpScalar unsigned is64 rn rd =>
      simp only [arm64RawSimdClassify, Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
        Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
      cases is64 <;>
        (apply step_sound_vreg_varTime_orFpsr hRun
         · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
         · simp [execInstPure, CpuState.writeVReg32, CpuState.writeVReg64,
             CpuState.readVReg32, CpuState.readVReg64]; rfl)
  case simdFpToIntScalar unsigned is64 rn rd =>
      simp only [arm64RawSimdClassify, Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
        Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
      cases is64 <;>
        (apply step_sound_vreg_varTime_orFpsr hRun
         · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
         · simp [execInstPure, CpuState.writeVReg32, CpuState.writeVReg64,
             CpuState.readVReg32, CpuState.readVReg64]; rfl)
  all_goals (simp only [arm64RawSimdClassify] at hCls; try simp only [reduceCtorEq] at hCls)
  case simdThreeSame q u size rm opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, rfl, _⟩
        rcases simdThreeSame_step_aux (rm := rm) (rn := rn) (rd := rd) s hv with
          ⟨res, heval, hditExec, hproj, hpc, hst, hdit⟩
        cases hr : simdThreeSameReadsRd u size opcode with
        | true =>
            simp only [hr, ↓reduceIte] at heval ⊢
            refine ⟨[.v128 res], ?_, ?_, hpc, hst.trans hRun, hdit,
              fun hT hF => by
                have hne : (opcode != 0b10110#5) = true := by
                  simpa [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] using hF
                rw [hditExec hT hne]; rfl,
              fun hT hF => by
                have hne : (opcode != 0b10110#5) = true := by
                  simpa [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] using hF
                rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hditExec hT hne⟩
            · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr,
                readLoc_ofVReg, heval]
            · rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hproj
        | false =>
            simp only [hr, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            cases h5 : (opcode == 0b00101#5) with
            | true =>
                simp only [↓reduceIte]
                refine ⟨[.v128 res], ?_, ?_, hpc, hst.trans hRun, hdit,
                  fun hT hF => by
                    have hne : (opcode != 0b10110#5) = true := by
                      simpa [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] using hF
                    rw [hditExec hT hne]; rfl,
                  fun hT hF => by
                    have hne : (opcode != 0b10110#5) = true := by
                      simpa [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] using hF
                    rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hditExec hT hne⟩
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr, h5,
                    readLoc_ofVReg, heval]
                · rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hproj
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨[.v128 res], ?_, ?_, hpc, hst.trans hRun, hdit,
                  fun hT hF => by
                    have hne : (opcode != 0b10110#5) = true := by
                      simpa [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] using hF
                    rw [hditExec hT hne]; rfl,
                  fun hT hF => by
                    have hne : (opcode != 0b10110#5) = true := by
                      simpa [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] using hF
                    rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hditExec hT hne⟩
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr, h5,
                    readLoc_ofVReg, heval]
                · rw [List.zip_cons_cons, List.zip_nil_right, writeLocs_ofVReg]; exact hproj
      · cases hCls
  case simdTwoRegMisc q u size opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        rcases simdTwoRegMisc_step_aux (rn := rn) (rd := rd) s hv with ⟨res, heval, hexec⟩
        cases hr : simdTwoRegMiscReadsRd q opcode with
        | true =>
            simp only [hr, ↓reduceIte] at heval ⊢
            exact step_sound_vreg hRun
              (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr,
                  readLoc_ofVReg, heval]) hexec
        | false =>
            simp only [hr, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            exact step_sound_vreg hRun
              (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr,
                  readLoc_ofVReg, heval]) hexec
      · cases hCls
  case simdAcrossLanes q u size opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        rcases simdAcrossLanes_step_aux (rn := rn) (rd := rd) s hv with ⟨res, heval, hexec⟩
        exact step_sound_vreg hRun
          (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv,
              readLoc_ofVReg, heval]) hexec
      · cases hCls
  case simdPermute q size rm opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        have hEvalP : AtomSep.evalSimdPermutePure? s.pc q size rm opcode rn rd
            (AtomSep.MachineRegs.ofState s) =
            some (s.pc + 4#64, (AtomSep.MachineRegs.ofState s).writeVReg128 rd
              (AtomSep.evalSimdPermuteVal q size opcode (s.readVReg128 rn) (s.readVReg128 rm))) := by
          unfold simdPermuteValid at hv
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hv
          rcases hv with ⟨hop, hnot3q⟩
          have hbad : ((opcode == 0b000#3 || opcode == 0b100#3) || (size == 0b11#2 && !q)) = false := by
            rw [hnot3q, Bool.or_false]
            rcases hop with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl
          simp only [AtomSep.evalSimdPermutePure?, hbad, Bool.false_eq_true, ↓reduceIte,
            readVReg128_ofState]
        have hSve : (execInstPure (.simdPermute q size rm opcode rn rd) s).sve =
            s.sve.clearZHigh rd := by
          unfold simdPermuteValid at hv
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hv
          rcases hv with ⟨hop, hnot3q⟩
          rcases hop with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;>
            simp [execInstPure, hnot3q, CpuState.advancePC, CpuState.writeVReg128]
        have hexec : execInstPure (.simdPermute q size rm opcode rn rd) s =
            (s.writeVReg128 rd
              (AtomSep.evalSimdPermuteVal q size opcode (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
          rw [AtomSep.evalSimdPermutePure?_sound rfl hEvalP, hSve,
            applyToState_writeVReg128_advancePC]
        exact step_sound_vreg hRun
          (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, readLoc_ofVReg])
          hexec
      · cases hCls
  case simdExt q rm imm4 rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        have hbad : (!q && imm4.getLsbD 3) = false := by
          unfold simdExtValid at hv; cases q <;> simp_all
        apply step_sound_vreg hRun
        · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, readLoc_ofVReg]; rfl
        · cases q
          · simp only [execInstPure, evalSimdExtVal, hbad, CpuState.writeVReg64]; simp
          · simp [execInstPure, evalSimdExtVal]
      · cases hCls
  case simdAddpScalar rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
      apply step_sound_vreg hRun
      · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg]; rfl
      · rfl
  case simdTbl q rm len isTbx rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
      have hEvalT := AtomSep.evalSimdTblPure?_sound (s := s) (pc := s.pc)
        (q := q) (rm := rm) (len := len) (isTbx := isTbx) (rn := rn) (rd := rd)
        rfl (by rfl : AtomSep.evalSimdTblPure? s.pc q rm len isTbx rn rd
          (AtomSep.MachineRegs.ofState s) = _)
      have hSveT : (execInstPure (.simdTbl q rm len isTbx rn rd) s).sve = s.sve.clearZHigh rd := rfl
      cases isTbx <;> induction len using bv2_elim <;>
        (simp only [↓reduceIte, beq_self_eq_true, Bool.or_true,
           Bool.true_or, Bool.false_eq_true] at hEvalT;
         rw [hSveT, applyToState_writeVReg128_advancePC] at hEvalT;
         simp only [readVReg128_ofState] at hEvalT;
         apply step_sound_vreg hRun;
         · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
             simdTblRegs, readLoc_ofVReg]; rfl
         · exact hEvalT)
  case simdInsDup q op imm5 imm4 rn rd =>
      cases hkd : simdInsDupKind? q op imm5 imm4 with
      | none => simp [hkd] at hCls
      | some kd =>
          rcases simdInsDupKind?_cases hkd with ⟨hNE0, hspec⟩
          cases kd with
          | dupGpr =>
              simp only [hkd] at hCls
              split at hCls
              · rename_i hRn
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                rcases hspec with ⟨rfl, rfl, hq64⟩
                apply step_sound_vreg hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                    hkd, readLoc_gpr]; rfl
                · simp only [simdInsDupEsize] at hq64
                  simp only [execInstPure, hNE0, hq64, simdInsDupEsize]; simp
              · cases hCls
          | dupElem =>
              simp only [hkd, Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              rcases hspec with ⟨rfl, rfl, hq64⟩
              apply step_sound_vreg hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                  hkd, readLoc_ofVReg]; rfl
              · simp only [simdInsDupEsize] at hq64
                simp only [execInstPure, hNE0, hq64, simdInsDupEsize, simdInsDupDstIdx]; simp
          | insGpr =>
              simp only [hkd] at hCls
              split at hCls
              · rename_i hRn
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                rcases hspec with ⟨rfl, rfl, rfl⟩
                apply step_sound_vreg hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                    hkd, readLoc_ofVReg, readLoc_gpr]; rfl
                · simp only [execInstPure, hNE0, simdInsDupEsize, simdInsDupDstIdx]; simp
              · cases hCls
          | umov =>
              simp only [hkd] at hCls
              split at hCls
              · rename_i hRd
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                rcases hspec with ⟨rfl, rfl, hcond⟩
                apply step_sound_gpr hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                    hkd, readLoc_ofVReg]; rfl
                · cases q <;>
                  cases hb1 : (imm5.extractLsb' 0 1 == 1#1) <;>
                  cases hb2 : (imm5.extractLsb' 0 2 == 2#2) <;>
                  cases hb3 : (imm5.extractLsb' 0 3 == 4#3) <;>
                  (simp only [simdInsDupEsize, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte] at hcond;
                   first
                   | (simp at hcond; done)
                   | (simp only [execInstPure, hNE0, hb1, hb2, hb3,
                        simdInsDupEsize, simdInsDupDstIdx, CpuState.writeReg]
                      simp))
              · cases hCls
          | smov =>
              simp only [hkd] at hCls
              split at hCls
              · rename_i hRd
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
                rcases hspec with ⟨rfl, rfl, hcond⟩
                apply step_sound_gpr hRun
                · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                    hkd, readLoc_ofVReg]; rfl
                · cases q <;>
                  cases hb1 : (imm5.extractLsb' 0 1 == 1#1) <;>
                  cases hb2 : (imm5.extractLsb' 0 2 == 2#2) <;>
                  cases hb3 : (imm5.extractLsb' 0 3 == 4#3) <;>
                  (simp only [simdInsDupEsize, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte] at hcond;
                   first
                   | (simp at hcond; done)
                   | (simp only [execInstPure, hNE0, hb1, hb2, hb3,
                        simdInsDupEsize, simdInsDupDstIdx, CpuState.writeReg]
                      simp))
              · cases hCls
          | insElem =>
              simp only [hkd, Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              rcases hspec with ⟨rfl, rfl⟩
              apply step_sound_vreg hRun
              · simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
                  hkd, readLoc_ofVReg]; rfl
              · simp only [execInstPure, hNE0, simdInsDupEsize, simdInsDupDstIdx]; simp
  case simdImmShift q op immh immb opc rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        rcases simdImmShift_step_aux (immb := immb) (rn := rn) (rd := rd) s hv with
          ⟨res, heval, hexec⟩
        cases hr : simdImmShiftReadsRd q op opc <;>
          (simp only [hr, ↓reduceIte, Bool.false_eq_true] at heval ⊢;
           exact step_sound_vreg hRun
             (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr,
                 readLoc_ofVReg, heval]) hexec)
      · split at hCls
        · rename_i hrmw
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hrmw
          rcases hrmw with ⟨⟨rfl, ho2⟩, hv⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
          exact step_sound_vreg hRun
            (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv,
                readLoc_ofVReg])
            (simdModImmRmw_step_aux s ho2 hv)
        · cases hCls
  case simdDupScalar imm5 rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        have h0f : (imm5.extractLsb' 0 4 == 0#4) = false := by
          simpa [simdDupScalarValid, bne_iff_ne] using hv
        exact step_sound_vreg (res := evalSimdDupScalar imm5 (s.readVReg128 rn)) hRun
          (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, readLoc_ofVReg])
          (by simp [execInstPure, h0f])
      · cases hCls
  case cryptoSha2Reg opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        rcases cryptoSha2Reg_step_aux hv (s.readVReg128 rd) (s.readVReg128 rn) with ⟨res, heval, hexec⟩
        cases hr : cryptoSha2RegReadsRd opcode <;>
          (simp only [hr, ↓reduceIte, Bool.false_eq_true] at heval ⊢;
           exact step_sound_vreg (res := res) hRun
             (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr,
                 readLoc_ofVReg, heval, Except.toOption])
             (by simp [execInstPure, hexec, applySimdResult]))
      · cases hCls
  case cryptoSha3Reg opcode rm rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        rcases cryptoSha3Reg_step_aux hv (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) with
          ⟨res, hexec⟩
        exact step_sound_vreg (res := res) hRun
          (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv,
              readLoc_ofVReg, hexec, Except.toOption])
          (by simp [execInstPure, hexec, applySimdResult])
      · cases hCls
  case cryptoSha512Reg2 rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
      exact step_sound_vreg hRun
        (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, readLoc_ofVReg])
        rfl
  case cryptoSha512Reg3 opcode rm rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
      cases hr : cryptoSha512Reg3ReadsRd opcode with
      | true =>
          simp only [↓reduceIte]
          exact step_sound_vreg hRun
            (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hr,
                readLoc_ofVReg])
            rfl
      | false =>
          have h3 : opcode = 3#2 := by simpa [cryptoSha512Reg3ReadsRd] using hr
          subst h3
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact step_sound_vreg (res := evalCryptoSha512Reg3 3#2 0#128 (s.readVReg128 rn) (s.readVReg128 rm)) hRun
            (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hr,
                readLoc_ofVReg])
            (by simp [execInstPure, evalCryptoSha512Reg3])
  case simdThreeDiff q u size rm opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, rfl, rfl⟩
        cases hr : simdThreeDiffReadsRd q opcode with
        | true =>
            simp only [↓reduceIte]
            exact step_sound_vreg
              (res := evalSimdThreeDiff q u size opcode (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm)) hRun
              (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr,
                  readLoc_ofVReg])
              (by simp [execInstPure, hv])
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact step_sound_vreg
              (res := evalSimdThreeDiff q u size opcode 0#128 (s.readVReg128 rn) (s.readVReg128 rm)) hRun
              (by simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, hr,
                  readLoc_ofVReg])
              (by simp [execInstPure, hv, evalSimdThreeDiff_ignore_vd hr])
      · cases hCls

private theorem size_getElem_one_of_hv {q : Bool} {size : BitVec 2}
    (h : (size.getLsbD 1 && !(size == 3#2 && !q)) = true) : size[1] = true := by
  revert h; revert q size; decide

private theorem cryptoSha2RegValid_cases {opcode : BitVec 5} (hv : cryptoSha2RegValid opcode = true) :
    opcode = 0#5 ∨ opcode = 1#5 ∨ opcode = 2#5 := by
  revert hv; revert opcode; decide

private theorem cryptoSha3RegValid_cases {opcode : BitVec 3} (hv : cryptoSha3RegValid opcode = true) :
    opcode = 0#3 ∨ opcode = 1#3 ∨ opcode = 2#3 ∨ opcode = 3#3 ∨ opcode = 5#3 ∨ opcode = 6#3 := by
  revert hv; revert opcode; decide

private theorem bv2_cases (opcode : BitVec 2) :
    opcode = 0#2 ∨ opcode = 1#2 ∨ opcode = 2#2 ∨ opcode = 3#2 := by
  revert opcode; decide

private theorem validSimdThreeDiff_not_bad {size : BitVec 2} {opcode : BitVec 4}
    (hv : validSimdThreeDiff size opcode = true) :
    (size == 3#2 || opcode == 9#4 || opcode == 11#4 ||
      opcode == 13#4 || opcode == 14#4 || opcode == 15#4) = false := by
  revert hv; revert size opcode; decide

private theorem simdThreeSame_valid_dit_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hv : simdThreeSameValid q u size opcode = true) :
    (simdThreeSameOpTiming q u size opcode == .ditSafe) =
      (simdThreeSameTiming size opcode == .ditSafe) := by
  revert q u size opcode; decide +kernel

private theorem simdTwoRegMisc_valid_dit_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hv : simdTwoRegMiscValid q u size opcode = true) :
    (simdTwoRegMiscOpTiming q u size opcode == .ditSafe) =
      (simdTwoRegMiscTiming size opcode == .ditSafe) := by
  revert q u size opcode; decide +kernel

private theorem simdAcrossLanes_valid_dit (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hv : simdAcrossLanesValid q u size opcode = true) :
    (simdAcrossLanesOpTiming q u size opcode == .ditSafe) = true := by
  revert q u size opcode; decide +kernel

private theorem simdPermute_valid_dit (q : Bool) (size : BitVec 2) (opcode : BitVec 3)
    (hv : simdPermuteValid q size opcode = true) :
    simdPermuteIsValid q size opcode = true := by
  revert q size opcode; decide +kernel

private theorem simdExt_valid_dit (q : Bool) (imm4 : BitVec 4)
    (hv : simdExtValid q imm4 = true) :
    simdExtIsValid q imm4 = true := by
  revert q imm4; decide +kernel

private theorem simdInsDup_valid_dit (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (hv : (simdInsDupKind? q op imm5 imm4).isSome = true) :
    simdInsDupIsValid q op imm5 imm4 = true := by
  revert q op imm5 imm4; decide +kernel

private theorem simdImmShift_valid_dit (q op : Bool) (immh : BitVec 4) (opc : BitVec 5)
    (hv : simdImmShiftValid q op immh opc = true) :
    (simdImmShiftOpTiming q op immh opc == .ditSafe) = true := by
  revert q op immh opc; decide +kernel

private abbrev Arm64RawSimdEvalPurePost (pc : BitVec 64) (insn : Instr)
    (timing : RawTiming) (rb : AtomSep.MachineRegs) : Prop :=
  (∃ rb', AtomSep.evalPureInstr? pc insn rb = some (pc + 4#64, rb')) ∧
  (∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) ∧
  AtomSep.Effects.isZeroMemNoSvc insn = true ∧
  (timing = .ditSafe → AtomSep.Effects.isCtPureNoEff insn = true) ∧
  isDitCovered insn = (timing == .ditSafe)

private theorem arm64RawSimd_evalPure_props_fmovGprVec {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fmovGprVec sf ftype rmode opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fmovGprVec sf ftype rmode opcode rn rd) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hOp6; have hEqOp : opcode = 0b110#3 := eq_of_beq hOp6; subst hEqOp
        split at hCls
        · rename_i hRd
          split at hCls
          · rename_i h1
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
            rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
            simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
              Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
            exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
          · split at hCls
            · rename_i _ h2
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
            · split at hCls
              · rename_i _ _ h3
                simp only [Bool.and_eq_true, beq_iff_eq] at h3
                rcases h3 with ⟨⟨rfl, rfl⟩, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                  Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
              · cases hCls
        · cases hCls
      · split at hCls
        · rename_i _ hOp7; have hEqOp : opcode = 0b111#3 := eq_of_beq hOp7; subst hEqOp
          split at hCls
          · rename_i hRn
            split at hCls
            · rename_i h1
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
              rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
            · split at hCls
              · rename_i _ h2
                simp only [Bool.and_eq_true, beq_iff_eq] at h2
                rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                  Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
              · split at hCls
                · rename_i _ _ h3
                  simp only [Bool.and_eq_true, beq_iff_eq] at h3
                  rcases h3 with ⟨⟨rfl, rfl⟩, rfl⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                  simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                    Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                  exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
                · cases hCls
          · split at hCls
            · rename_i h1
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
              rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
            · split at hCls
              · rename_i _ h2
                simp only [Bool.and_eq_true, beq_iff_eq] at h2
                rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                  Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
              · split at hCls
                · rename_i _ _ h3
                  simp only [Bool.and_eq_true, beq_iff_eq] at h3
                  rcases h3 with ⟨⟨rfl, rfl⟩, rfl⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                  simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                    Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                  exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
                · cases hCls
        · split at hCls
          · rename_i _ _ hUcvtf
            have hRmOp : rmode = 0b00#2 ∧ opcode = 0b011#3 := by
              simpa [Bool.and_eq_true, beq_iff_eq] using hUcvtf
            rcases hRmOp with ⟨rfl, rfl⟩
            split at hCls
            · rename_i hRn
              split at hCls
              · rename_i h1
                have h1' : sf = false ∧ ftype = 0b00#2 := by
                  simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h1
                rcases h1' with ⟨rfl, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                  Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?,
                    AtomSep.evalFmovGprVecConvPure?]; rfl⟩,
                  fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
              · split at hCls
                · rename_i _ h2
                  have h2' : sf = true ∧ ftype = 0b00#2 := by
                    simpa [Bool.and_eq_true, beq_iff_eq] using h2
                  rcases h2' with ⟨rfl, rfl⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                  simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                    Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                  exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?,
                      AtomSep.evalFmovGprVecConvPure?]; rfl⟩,
                    fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
                · split at hCls
                  · rename_i _ _ h3
                    have h3' : sf = false ∧ ftype = 0b01#2 := by
                      simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h3
                    rcases h3' with ⟨rfl, rfl⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                    simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                      Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                    exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?,
                        AtomSep.evalFmovGprVecConvPure?]; rfl⟩,
                      fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
                  · split at hCls
                    · rename_i _ _ _ h4
                      have h4' : sf = true ∧ ftype = 0b01#2 := by
                        simpa [Bool.and_eq_true, beq_iff_eq] using h4
                      rcases h4' with ⟨rfl, rfl⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                        Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                      exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?,
                          AtomSep.evalFmovGprVecConvPure?]; rfl⟩,
                        fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
                    · cases hCls
            · cases hCls
          · split at hCls
            · rename_i _ _ _ hScvtf
              have hSc : rmode = 0b00#2 ∧ opcode = 0b010#3 ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hScvtf
              rcases hSc with ⟨rfl, rfl, hFt⟩
              split at hCls
              · rcases hFt with rfl | rfl <;> cases sf <;>
                  (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                     Bool.not_false, Bool.not_true, Bool.false_eq_true,
                     ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
                   rcases hCls with ⟨rfl, _, _⟩;
                   simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                     Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
                   exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?,
                       AtomSep.evalFmovGprVecConvPure?]; rfl⟩,
                     fun _ => rfl, rfl, (fun h => by cases h), rfl⟩)
              · cases hCls
            · split at hCls
              · rename_i _ _ _ _ hFcvt
                have hFc : (opcode = 0b000#3 ∨ opcode = 0b001#3) ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFcvt
                rcases hFc with ⟨hOp01, hFt⟩
                split at hCls
                · rcases hFt with rfl | rfl <;>
                    (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                       Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
                     rcases hCls with ⟨rfl, _, _⟩;
                     simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                       Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
                     rcases hOp01 with rfl | rfl <;> cases sf <;>
                       exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?,
                           AtomSep.evalFmovGprVecConvPure?]; rfl⟩,
                         fun _ => rfl, rfl, (fun h => by cases h), rfl⟩)
                · cases hCls
              · split at hCls
                · rename_i _ _ _ _ _ hFcvta
                  have hFa : rmode = 0b00#2 ∧ (opcode = 0b100#3 ∨ opcode = 0b101#3) ∧
                      (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                    simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFcvta
                  rcases hFa with ⟨rfl, hOp45, hFt⟩
                  split at hCls
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                    simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
                      Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                    rcases hFt with rfl | rfl <;> rcases hOp45 with rfl | rfl <;> cases sf <;>
                      exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFmovGprVecPure?,
                          AtomSep.evalFmovGprVecConvPure?]; rfl⟩,
                        fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
                  · cases hCls
                · cases hCls

private theorem arm64RawSimd_evalPure_props_fpDataProc1 {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc1 ftype opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fpDataProc1 ftype opcode rn rd) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hOp0; have hEq : opcode = 0b000000#6 := eq_of_beq hOp0; subst hEq
        split at hCls
        · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
            Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
            fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
        · split at hCls
          · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
            simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
              Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
            exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
              fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
          · cases hCls
      · split at hCls
        · rename_i _ hOp1; have hEq : opcode = 0b000001#6 := eq_of_beq hOp1; subst hEq
          split at hCls
          · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
            simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
              Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
            exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
              fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
          · split at hCls
            · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
                fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
            · cases hCls
        · split at hCls
          · rename_i _ _ hOp2; have hEq : opcode = 0b000010#6 := eq_of_beq hOp2; subst hEq
            split at hCls
            · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
                fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
            · split at hCls
              · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                  Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
                  fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
              · cases hCls
          · split at hCls
            · rename_i _ _ _ hSqrt
              have hSq : ftype = 0b00#2 ∧ opcode = 0b000011#6 := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hSqrt
              rcases hSq with ⟨rfl, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
                fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
            · split at hCls
              · rename_i _ _ _ _ hCvt3264
                have hC : ftype = 0b00#2 ∧ opcode = 0b000101#6 := by
                  simpa [Bool.and_eq_true, beq_iff_eq] using hCvt3264
                rcases hC with ⟨rfl, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                  Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
                  fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
              · split at hCls
                · rename_i _ _ _ _ _ hCvt6432
                  have hC : ftype = 0b01#2 ∧ opcode = 0b000100#6 := by
                    simpa [Bool.and_eq_true, beq_iff_eq] using hCvt6432
                  rcases hC with ⟨rfl, rfl⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                  simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                    Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                  exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
                    fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
                · split at hCls
                  · rename_i _ _ _ _ _ _ hFrint
                    have hFr : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ opcode.extractLsb' 3 3 = 0b001#3 ∧
                        frintF64Valid (opcode.truncate 3) = true := by
                      simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFrint
                    rcases hFr with ⟨hFt, hHi, hVal⟩
                    rcases hFt with rfl | rfl <;>
                      (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                         Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
                       rcases hCls with ⟨rfl, _, _⟩;
                       simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                         Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
                       rcases frint_opcode_cases hHi hVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                         exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
                           fun _ => rfl, rfl, (fun h => by cases h), rfl⟩)
                  · cases hCls

private theorem arm64RawSimd_evalPure_props_fpDataProc2 {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (rm : VReg) (opcode : BitVec 4) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc2 ftype rm opcode rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fpDataProc2 ftype rm opcode rn rd) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hOp0; have hEq : opcode = 0b0000#4 := eq_of_beq hOp0; subst hEq
        split at hCls
        · rename_i hf0; have hEq : ftype = 0b00#2 := eq_of_beq hf0; subst hEq
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
            Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc2Pure?]; rfl⟩,
            fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
        · split at hCls
          · rename_i _ hf1; have hEq : ftype = 0b01#2 := eq_of_beq hf1; subst hEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
            simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
              Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
            exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc2Pure?]; rfl⟩,
              fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
          · cases hCls
      · split at hCls
        · cases hCls
        · split at hCls
          · rename_i _ _ hAdd
            have hA : ftype = 0b01#2 ∧ opcode = 0b0010#4 := by
              simpa [Bool.and_eq_true, beq_iff_eq] using hAdd
            rcases hA with ⟨rfl, rfl⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
            simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
              Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
            exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc2Pure?]; rfl⟩,
              fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
          · split at hCls
            · rename_i _ _ _ hSub
              have hS : ftype = 0b01#2 ∧ opcode = 0b0011#4 := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hSub
              rcases hS with ⟨rfl, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
              simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
                Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
              exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc2Pure?]; rfl⟩,
                fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
            · split at hCls
              · rename_i _ _ _ _ hFp2
                have h2 : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fp2OpValid opcode = true := by
                  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFp2
                rcases h2 with ⟨hFt, hVal⟩
                have hLe : opcode ≤ 0b1000#4 := of_decide_eq_true hVal
                simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
                simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
                rcases hFt with rfl | rfl <;>
                  exact ⟨⟨_, by
                      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc2Pure?]
                      simp only [hLe, ↓reduceIte]; rfl⟩,
                    fun st => by
                      simp only [execInstPure, hLe, ↓reduceIte, CpuState.advancePC, CpuState.orFpsr,
                        CpuState.writeVReg32, CpuState.writeVReg64, CpuState.writeVReg128]; rfl,
                    rfl, (fun h => by cases h), rfl⟩
              · cases hCls

private theorem arm64RawSimd_evalPure_props_fpDataProc3 {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (o1 : Bool) (rm : VReg) (o0 : Bool) (ra rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc3 ftype o1 rm o0 ra rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fpDataProc3 ftype o1 rm o0 ra rn rd) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFt
        have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hFt
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
          Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        rcases hF with rfl | rfl <;>
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc3Pure?]; rfl⟩,
            fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
      · cases hCls

private theorem arm64RawSimd_evalPure_props_fpImm {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (imm8 : BitVec 8) (rd : VReg)
    (hCls : arm64RawSimdClassify (.fpImm ftype imm8 rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fpImm ftype imm8 rd) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFt
        have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hFt
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
          Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        rcases hF with rfl | rfl <;>
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpImmPure?]; rfl⟩,
            fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
      · cases hCls

private theorem arm64RawSimd_evalPure_props_fpCompare {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (rm : VReg) (op : BitVec 2) (rn : VReg) (opcode2 : BitVec 5)
    (hCls : arm64RawSimdClassify (.fpCompare ftype rm op rn opcode2) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fpCompare ftype rm op rn opcode2) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hCmp
        have hC : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ op = 0b00#2 ∧
            (opcode2 = 0b00000#5 ∨ opcode2 = 0b01000#5 ∨
             opcode2 = 0b10000#5 ∨ opcode2 = 0b11000#5) := by
          simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc, or_assoc] using hCmp
        rcases hC with ⟨hFt, rfl, hOp2⟩
        rcases hFt with rfl | rfl <;>
          (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
             Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
           rcases hCls with ⟨rfl, _, _⟩;
           simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
             Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
           rcases hOp2 with rfl | rfl | rfl | rfl <;>
             exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpComparePure?]; rfl⟩,
               fun _ => rfl, rfl, (fun h => by cases h), rfl⟩)
      · cases hCls

private theorem arm64RawSimd_evalPure_props_fpCondCompare {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4) (rn : VReg) (op : Bool) (nzcv : BitVec 4)
    (hCls : arm64RawSimdClassify (.fpCondCompare ftype rm cond rn op nzcv) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fpCondCompare ftype rm cond rn op nzcv) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFt
        have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hFt
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
          Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        rcases hF with rfl | rfl <;>
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpCondComparePure?]; rfl⟩,
            fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
      · cases hCls

private theorem arm64RawSimd_evalPure_props_fpFixedConv {pc : BitVec 64}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (scale : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpFixedConv sf ftype rmode opcode scale rn rd) = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    Arm64RawSimdEvalPurePost pc (.fpFixedConv sf ftype rmode opcode scale rn rd) timing rb := by
      simp only [arm64RawSimdClassify] at hCls
      split at hCls
      · rename_i hFtSc
        have hFS : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fpFixedConvScaleValid sf scale = true := by
          simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFtSc
        rcases hFS with ⟨hFt, hVal⟩
        have hNotUndef := fpFixedConv_not_undef hVal
        have hPureOk := fpFixedConv_pure_ok hVal
        split at hCls
        · rename_i hToFp
          have hRmOp : rmode = 0b00#2 ∧ (opcode = 0b010#3 ∨ opcode = 0b011#3) := by
            simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToFp
          rcases hRmOp with ⟨rfl, hOp23⟩
          split at hCls
          · rcases hFt with rfl | rfl <;>
              (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                 Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
               rcases hCls with ⟨rfl, _, _⟩;
               simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                 Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
               rcases hOp23 with rfl | rfl <;> cases sf <;>
                 refine ⟨?_, ?_, rfl, (fun h => by cases h), rfl⟩)
            all_goals
              first
              | (dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpFixedConvPure?]
                 rw [hPureOk]; exact ⟨_, rfl⟩)
              | (intro st
                 simp only [execInstPure, hNotUndef, Bool.not_false, Bool.not_true,
                   Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                   CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
                   CpuState.writeVReg64, CpuState.writeVReg128]
                 split <;> rfl)
          · cases hCls
        · split at hCls
          · rename_i _ hToInt
            have hRmOp : rmode = 0b11#2 ∧ (opcode = 0b000#3 ∨ opcode = 0b001#3) := by
              simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToInt
            rcases hRmOp with ⟨rfl, hOp01⟩
            split at hCls
            · rcases hFt with rfl | rfl <;>
                (simp only [beq_self_eq_true, show (0b01#2 == 0b00#2) = false from rfl,
                   Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCls;
                 rcases hCls with ⟨rfl, _, _⟩;
                 simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hVal, ↓reduceIte,
                   Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
                 rcases hOp01 with rfl | rfl <;> cases sf <;>
                   refine ⟨?_, ?_, rfl, (fun h => by cases h), rfl⟩)
              all_goals
                first
                | (dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpFixedConvPure?]
                   rw [hPureOk]; exact ⟨_, rfl⟩)
                | (intro st
                   simp only [execInstPure, hNotUndef, Bool.not_false, Bool.not_true,
                     Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                     CpuState.advancePC, CpuState.orFpsr, CpuState.writeReg32, CpuState.writeReg64]
                   split <;> rfl)
            · cases hCls
          · cases hCls
      · cases hCls

/-- Every classified `Arm64RawSimd` island succeeds under `AtomSep.evalPureInstr?`, preserves
    `PSTATE.DIT`, has zero memory/syscall effects, satisfies `isCtPureNoEff` when `.ditSafe`,
    and matches `Arm64.isDitCovered` with `timing == .ditSafe`. -/
public theorem arm64RawSimd_evalPure_props {pc : BitVec 64} {insn : Instr}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys)) :
    (∃ rb', AtomSep.evalPureInstr? pc insn rb = some (pc + 4#64, rb')) ∧
    (∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) ∧
    AtomSep.Effects.isZeroMemNoSvc insn = true ∧
    (timing = .ditSafe → AtomSep.Effects.isCtPureNoEff insn = true) ∧
    isDitCovered insn = (timing == .ditSafe) := by
  cases insn
  case fmovGprVec sf ftype rmode opcode rn rd =>
      exact arm64RawSimd_evalPure_props_fmovGprVec rb sf ftype rmode opcode rn rd hCls hTbl
  case fpDataProc1 ftype opcode rn rd =>
      exact arm64RawSimd_evalPure_props_fpDataProc1 rb ftype opcode rn rd hCls hTbl
  case fpDataProc2 ftype rm opcode rn rd =>
      exact arm64RawSimd_evalPure_props_fpDataProc2 rb ftype rm opcode rn rd hCls hTbl
  case fpDataProc3 ftype o1 rm o0 ra rn rd =>
      exact arm64RawSimd_evalPure_props_fpDataProc3 rb ftype o1 rm o0 ra rn rd hCls hTbl
  case fpImm ftype imm8 rd =>
      exact arm64RawSimd_evalPure_props_fpImm rb ftype imm8 rd hCls hTbl
  case fpCompare ftype rm op rn opcode2 =>
      exact arm64RawSimd_evalPure_props_fpCompare rb ftype rm op rn opcode2 hCls hTbl
  case fpCondCompare ftype rm cond rn op nzcv =>
      exact arm64RawSimd_evalPure_props_fpCondCompare rb ftype rm cond rn op nzcv hCls hTbl
  case fpFixedConv sf ftype rmode opcode scale rn rd =>
      exact arm64RawSimd_evalPure_props_fpFixedConv rb sf ftype rmode opcode scale rn rd hCls hTbl
  case simdFabdScalar is64 rm rn rd =>
      simp only [arm64RawSimdClassify, Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, _, _⟩
      cases is64 <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
           Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩;
         exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdFabdScalarPure?]; rfl⟩,
           fun _ => rfl, rfl, (fun h => by cases h), rfl⟩)
  case simdIntToFpScalar unsigned is64 rn rd =>
      simp only [arm64RawSimdClassify, Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
        Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
      cases is64 <;>
        exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdIntToFpScalarPure?]; rfl⟩,
          fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
  case simdFpToIntScalar unsigned is64 rn rd =>
      simp only [arm64RawSimdClassify, Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId,
        Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
      cases is64 <;>
        exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdFpToIntScalarPure?]; rfl⟩,
          fun _ => rfl, rfl, (fun h => by cases h), rfl⟩
  all_goals (simp only [arm64RawSimdClassify] at hCls; try simp only [reduceCtorEq] at hCls)
  case simdThreeSame q u size rm opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, rfl, _⟩
        have hDitEq : isDitCovered (.simdThreeSame q u size rm opcode rn rd) =
            (simdThreeSameTiming size opcode == .ditSafe) :=
          simdThreeSame_valid_dit_eq q u size opcode hv
        have hDitPres : ∀ st : _root_.Arm64.State,
            (execInstPure (.simdThreeSame q u size rm opcode rn rd) st).dit = st.dit :=
          fun st => by rcases simdThreeSame_step_aux st hv with ⟨_, _, _, _, _, _, hdit⟩; exact hdit
        have hEval : ∃ rb', AtomSep.evalPureInstr? pc
            (.simdThreeSame q u size rm opcode rn rd) rb = some (pc + 4#64, rb') := by
          rw [evalPureInstr?_simdThreeSame]
          unfold simdThreeSameValid at hv
          by_cases h3 : opcode == 0b00011#5
          · have hEq : opcode = 0b00011#5 := eq_of_beq h3; subst hEq
            cases u <;> induction size using bv2_elim <;> exact ⟨_, rfl⟩
          · by_cases h5 : opcode == 0b00101#5
            · have hEq : opcode = 0b00101#5 := eq_of_beq h5; subst hEq
              have hv' : u = true ∧ size ≠ 0b11#2 := by
                simpa [Bool.and_eq_true, bne_iff_ne] using hv
              rcases hv' with ⟨rfl, hsz⟩
              have hne3 : (size != 0b11#2) = true := bne_iff_ne.mpr hsz
              have hnot3q : (size == 0b11#2 && !q) = false := by simp [hsz]
              exact ⟨_, by
                simp only [AtomSep.evalSimdThreeSamePure?, AtomSep.liftSimdSatResult?,
                  evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, hnot3q, hne3]
                simp; rfl⟩
            · by_cases hCmp : opcode == 0b00110#5 || opcode == 0b00111#5 ||
                  opcode == 0b01000#5 || opcode == 0b10000#5 || opcode == 0b10001#5
              · have hnot3q : (size == 0b11#2 && !q) = false := by
                  simp only [h3, h5, hCmp, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hv
                  exact hv
                rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hCmp :
                    (((opcode = 6#5 ∨ opcode = 7#5) ∨ opcode = 8#5) ∨ opcode = 16#5) ∨ opcode = 17#5) with
                  (((rfl | rfl) | rfl) | rfl) | rfl <;>
                  exact ⟨_, by simp only [AtomSep.evalSimdThreeSamePure?, hnot3q]; simp; rfl⟩
              · by_cases hMm : opcode == 0b01100#5 || opcode == 0b01101#5
                · have hne3 : (size != 0b11#2) = true := by
                    simp only [h3, h5, hCmp, hMm, Bool.false_eq_true, ↓reduceIte] at hv
                    exact hv
                  have hnot3q : (size == 0b11#2 && !q) = false := by simp [bne_iff_ne.mp hne3]
                  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hMm :
                      opcode = 12#5 ∨ opcode = 13#5) with rfl | rfl <;>
                    exact ⟨_, by
                      simp only [AtomSep.evalSimdThreeSamePure?, AtomSep.liftSimdSatResult?,
                        evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, hnot3q, hne3]
                      simp; rfl⟩
                · by_cases hMla : opcode == 0b10010#5 || opcode == 0b10100#5 || opcode == 0b10101#5
                  · have hne3 : (size != 0b11#2) = true := by
                      simp only [h3, h5, hCmp, hMm, hMla, Bool.false_eq_true, ↓reduceIte] at hv
                      exact hv
                    have hnot3q : (size == 0b11#2 && !q) = false := by simp [bne_iff_ne.mp hne3]
                    rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hMla :
                        (opcode = 18#5 ∨ opcode = 20#5) ∨ opcode = 21#5) with (rfl | rfl) | rfl <;>
                      exact ⟨_, by
                        simp only [AtomSep.evalSimdThreeSamePure?, AtomSep.liftSimdSatResult?,
                          evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, hnot3q, hne3]
                        simp; rfl⟩
                  · by_cases h19 : opcode == 0b10011#5
                    · have hEq : opcode = 0b10011#5 := eq_of_beq h19; subst hEq
                      cases u with
                      | false =>
                          have hne3 : (size != 0b11#2) = true := by simpa using hv
                          have hnot3q : (size == 0b11#2 && !q) = false := by simp [bne_iff_ne.mp hne3]
                          exact ⟨_, by
                            simp only [AtomSep.evalSimdThreeSamePure?, AtomSep.liftSimdSatResult?,
                              evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, hnot3q, hne3]
                            simp; rfl⟩
                      | true =>
                          have hsz0 : size = 0b00#2 := by simpa using hv
                          subst hsz0
                          exact ⟨_, by
                            simp only [AtomSep.evalSimdThreeSamePure?, AtomSep.liftSimdSatResult?,
                              evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
                            simp; rfl⟩
                    · by_cases h22 : opcode == 0b10110#5
                      · have hEq : opcode = 0b10110#5 := eq_of_beq h22; subst hEq
                        have hsz12 : (size == 0b01#2 || size == 0b10#2) = true := by
                          simp only [h3, h5, hCmp, hMm, hMla, h19, Bool.false_eq_true,
                            beq_self_eq_true, ↓reduceIte] at hv
                          exact hv
                        have hnot3q : (size == 0b11#2 && !q) = false := by
                          rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hsz12 :
                            size = 1#2 ∨ size = 2#2) with rfl | rfl <;> rfl
                        exact ⟨_, by
                          simp only [AtomSep.evalSimdThreeSamePure?, AtomSep.liftSimdSatResult?,
                            evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, hnot3q, hsz12]
                          simp; rfl⟩
                      · by_cases h23 : opcode == 0b10111#5
                        · have hEq : opcode = 0b10111#5 := eq_of_beq h23; subst hEq
                          have hv' : u = false ∧ (size == 0b11#2 && !q) = false := by
                            simp only [h3, h5, hCmp, hMm, hMla, h19, h22, Bool.false_eq_true,
                              beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
                              Bool.not_eq_true'] at hv
                            exact hv
                          rcases hv' with ⟨rfl, hnot3q⟩
                          exact ⟨_, by simp only [AtomSep.evalSimdThreeSamePure?, hnot3q]; simp; rfl⟩
                        · simp [h3, h5, hCmp, hMm, hMla, h19, h22, h23] at hv
        refine ⟨hEval, hDitPres, rfl,
          fun hT => by rw [isCtPureNoEff_simdThreeSame, hDitEq, hT]; rfl, hDitEq⟩
      · cases hCls
  case simdTwoRegMisc q u size opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, rfl, _⟩
        have hDitEq : isDitCovered (.simdTwoRegMisc q u size opcode rn rd) =
            (simdTwoRegMiscTiming size opcode == .ditSafe) :=
          simdTwoRegMisc_valid_dit_eq q u size opcode hv
        have hEval : ∃ rb', AtomSep.evalPureInstr? pc
            (.simdTwoRegMisc q u size opcode rn rd) rb = some (pc + 4#64, rb') := by
          rw [evalPureInstr?_simdTwoRegMisc]
          unfold simdTwoRegMiscValid at hv
          split at hv
          · rename_i h0; have := eq_of_beq h0; subst this
            cases u with
            | false =>
                have hne3 : (size != 0b11#2) = true := by simpa using hv
                exact ⟨_, by simp only [AtomSep.evalSimdTwoRegMiscPure?, hne3]; simp; rfl⟩
            | true =>
                have hlt2 : size.toNat < 2 := by simpa using hv
                exact ⟨_, by simp only [AtomSep.evalSimdTwoRegMiscPure?, hlt2]; simp; rfl⟩
          · split at hv
            · rename_i h1; have := eq_of_beq h1; subst this
              have hv' : u = false ∧ size = 0b00#2 := by simpa using hv
              rcases hv' with ⟨rfl, rfl⟩
              exact ⟨_, by
                simp only [AtomSep.evalSimdTwoRegMiscPure?, AtomSep.liftSimdSatResult?,
                  evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags]
                simp; rfl⟩
            · split at hv
              · rename_i h5; have := eq_of_beq h5; subst this
                have hsz0 : size = 0b00#2 := (by simpa using hv : size = 0b00#2 ∧ _).1
                subst hsz0
                cases u <;> exact ⟨_, by simp only [AtomSep.evalSimdTwoRegMiscPure?]; simp; rfl⟩
              · split at hv
                · rename_i h89b; simp only [Bool.not_eq_true'] at hv
                  rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using h89b :
                      (opcode = 8#5 ∨ opcode = 9#5) ∨ opcode = 11#5) with (rfl | rfl) | rfl
                  · cases u <;> exact ⟨_, by simp only [AtomSep.evalSimdTwoRegMiscPure?, hv]; simp; rfl⟩
                  · cases u <;> exact ⟨_, by simp only [AtomSep.evalSimdTwoRegMiscPure?, hv]; simp; rfl⟩
                  · exact ⟨_, by
                      simp only [AtomSep.evalSimdTwoRegMiscPure?, AtomSep.liftSimdSatResult?,
                        evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, hv]
                      simp; rfl⟩
                · split at hv
                  · rename_i h10; have := eq_of_beq h10; subst this
                    have hv' : u = false ∧ (size == 0b11#2 && !q) = false := by
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv; exact hv
                    rcases hv' with ⟨rfl, hnot3q⟩
                    exact ⟨_, by simp only [AtomSep.evalSimdTwoRegMiscPure?, hnot3q]; simp; rfl⟩
                  · split at hv
                    · rename_i h15; have := eq_of_beq h15; subst this
                      have hv' : size.getLsbD 1 = true ∧ (size == 0b11#2 && !q) = false := by
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv; exact hv
                      rcases hv' with ⟨hs1, hnot3q⟩
                      exact ⟨_, by
                        simp only [AtomSep.evalSimdTwoRegMiscPure?, AtomSep.liftSimdSatResult?,
                          evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, hs1, hnot3q]
                        simp; rfl⟩
                    · split at hv
                      · rename_i h18; have := eq_of_beq h18; subst this
                        have hv' : u = false ∧ size ≠ 0b11#2 := by
                          simpa [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] using hv
                        rcases hv' with ⟨rfl, hsz⟩
                        have hne3 : (size != 0b11#2) = true := bne_iff_ne.mpr hsz
                        exact ⟨_, by
                          simp only [AtomSep.evalSimdTwoRegMiscPure?, AtomSep.liftSimdSatResult?,
                            evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, hne3]
                          simp; rfl⟩
                      · cases hv
        refine ⟨hEval, fun st => ?_, rfl,
          fun hT => by rw [isCtPureNoEff_simdTwoRegMisc, hDitEq, hT]; rfl, hDitEq⟩
        rcases simdTwoRegMisc_step_aux st hv with ⟨_, _, hexec⟩; rw [hexec]; rfl
      · cases hCls
  case simdAcrossLanes q u size opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, rfl, _⟩
        have hEval : ∃ rb', AtomSep.evalPureInstr? pc
            (.simdAcrossLanes q u size opcode rn rd) rb = some (pc + 4#64, rb') := by
          rw [evalPureInstr?_simdAcrossLanes]
          unfold simdAcrossLanesValid at hv
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
            bne_iff_ne] at hv
          rcases hv with ⟨⟨hsz3, hnot2q⟩, hop⟩
          have hsz3f : (size == 0b11#2) = false := by simp [hsz3]
          have hsz3ne : (size != 0b11#2) = true := bne_iff_ne.mpr hsz3
          rcases hop with ((rfl | rfl) | rfl) | ⟨hu, rfl⟩
          · exact ⟨_, by simp only [AtomSep.evalSimdAcrossLanesPure?, hnot2q, hsz3f]; simp; rfl⟩
          · cases u
            · exact ⟨_, by simp only [AtomSep.evalSimdAcrossLanesPure?, hnot2q, hsz3f]; simp; rfl⟩
            · exact ⟨_, by simp only [AtomSep.evalSimdAcrossLanesPure?, hnot2q, hsz3ne]; simp; rfl⟩
          · exact ⟨_, by simp only [AtomSep.evalSimdAcrossLanesPure?, hnot2q, hsz3f]; simp; rfl⟩
          · subst hu
            exact ⟨_, by simp only [AtomSep.evalSimdAcrossLanesPure?, hnot2q, hsz3f]; simp; rfl⟩
        have hDitCov : isDitCovered (.simdAcrossLanes q u size opcode rn rd) = true :=
          simdAcrossLanes_valid_dit q u size opcode hv
        refine ⟨hEval, fun st => ?_, rfl,
          fun _ => by
            show (isDitCovered (.simdAcrossLanes q u size opcode rn rd) && true) = true
            rw [hDitCov]; rfl,
          hDitCov⟩
        rcases simdAcrossLanes_step_aux st hv with ⟨_, _, hexec⟩; rw [hexec]; rfl
      · cases hCls
  case simdPermute q size rm opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, rfl, _⟩
        have hbad : ((opcode == 0b000#3 || opcode == 0b100#3) || (size == 0b11#2 && !q)) = false := by
          unfold simdPermuteValid at hv
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hv
          rcases hv with ⟨hop, hnot3q⟩
          rw [hnot3q, Bool.or_false]
          rcases hop with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl
        have hDitCov : isDitCovered (.simdPermute q size rm opcode rn rd) = true :=
          simdPermute_valid_dit q size opcode hv
        refine ⟨⟨_, by rw [evalPureInstr?_simdPermute]; simp only [AtomSep.evalSimdPermutePure?, hbad,
            Bool.false_eq_true, ↓reduceIte]; rfl⟩,
          fun st => ?_, rfl,
          fun _ => by
            show (isDitCovered (.simdPermute q size rm opcode rn rd) && true) = true
            rw [hDitCov]; rfl,
          hDitCov⟩
        have hEvalP : AtomSep.evalSimdPermutePure? st.pc q size rm opcode rn rd
            (AtomSep.MachineRegs.ofState st) =
            some (st.pc + 4#64, (AtomSep.MachineRegs.ofState st).writeVReg128 rd
              (AtomSep.evalSimdPermuteVal q size opcode (st.readVReg128 rn) (st.readVReg128 rm))) := by
          simp only [AtomSep.evalSimdPermutePure?, hbad, Bool.false_eq_true, ↓reduceIte,
            readVReg128_ofState]
        rw [AtomSep.evalSimdPermutePure?_sound rfl hEvalP]
        rfl
      · cases hCls
  case simdExt q rm imm4 rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, rfl, _⟩
        have hbad : (!q && imm4.getLsbD 3) = false := by
          unfold simdExtValid at hv; cases q <;> simp_all
        have hDitCov : isDitCovered (.simdExt q rm imm4 rn rd) = true :=
          simdExt_valid_dit q imm4 hv
        cases q
        · exact ⟨⟨_, by rw [evalPureInstr?_simdExt]; simp only [AtomSep.evalSimdExtPure?, hbad]; simp; rfl⟩,
            fun st => by simp only [execInstPure, hbad, CpuState.advancePC, CpuState.writeVReg64,
              CpuState.writeVReg128]; simp,
            rfl,
            fun _ => by
              show (isDitCovered (.simdExt false rm imm4 rn rd) && true) = true
              rw [hDitCov]; rfl,
            hDitCov⟩
        · exact ⟨⟨_, by rw [evalPureInstr?_simdExt]; simp only [AtomSep.evalSimdExtPure?]; simp; rfl⟩,
            fun st => by simp [execInstPure, CpuState.advancePC, CpuState.writeVReg128],
            rfl,
            fun _ => by
              show (isDitCovered (.simdExt true rm imm4 rn rd) && true) = true
              rw [hDitCov]; rfl,
            hDitCov⟩
      · cases hCls
  case simdAddpScalar rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
        Prod.mk.injEq] at hTbl
      rcases hTbl with ⟨_, rfl, _⟩
      exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
  case simdTbl q rm len isTbx rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
        Prod.mk.injEq] at hTbl
      rcases hTbl with ⟨_, rfl, _⟩
      exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
  case simdInsDup q op imm5 imm4 rn rd =>
      cases hkd : simdInsDupKind? q op imm5 imm4 with
      | none => simp [hkd] at hCls
      | some kd =>
          have hDitCov : isDitCovered (.simdInsDup q op imm5 imm4 rn rd) = true :=
            simdInsDup_valid_dit q op imm5 imm4 (by rw [hkd]; rfl)
          rcases simdInsDup_evalPure_aux (pc := pc) (rn := rn) (rd := rd) rb hkd with
            ⟨hEval, hDit⟩
          cases kd <;> simp only [hkd] at hCls <;> (try split at hCls <;> try simp only [reduceCtorEq] at hCls) <;>
            (simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩;
             simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hkd,
               Option.some.injEq, Prod.mk.injEq] at hTbl;
             rcases hTbl with ⟨_, rfl, _⟩;
             exact ⟨hEval, hDit, rfl,
               fun _ => by
                 show (isDitCovered (.simdInsDup q op imm5 imm4 rn rd) && true) = true
                 rw [hDitCov]; rfl,
               hDitCov⟩)
  case simdImmShift q op immh immb opc rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, rfl, _⟩
        have hDitCov : isDitCovered (.simdImmShift q op immh immb opc rn rd) = true :=
          simdImmShift_valid_dit q op immh opc hv
        have hEval : ∃ rb', AtomSep.evalPureInstr? pc
            (.simdImmShift q op immh immb opc rn rd) rb = some (pc + 4#64, rb') := by
          rw [evalPureInstr?_simdImmShift]
          unfold simdImmShiftValid at hv
          split at hv; · cases hv
          rename_i h0
          have h0f : (immh == 0#4) = false := by cases h : (immh == 0#4) <;> simp_all
          split at hv
          · rename_i hShl; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hShl
            rcases hShl with ⟨⟨rfl, rfl⟩, hq⟩
            exact ⟨_, by simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
          · split at hv
            · rename_i hShll; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hShll
              rcases hShll with ⟨rfl, hb3⟩
              cases op <;>
                exact ⟨_, by
                  simp only [AtomSep.evalSimdImmShiftPure?, AtomSep.liftSimdSatResult?,
                    evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags, h0f, hb3]
                  simp; rfl⟩
            · split at hv
              · rename_i hShr
                simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hShr
                rcases hShr with ⟨hopc, hq⟩
                rcases hopc with ((rfl | rfl) | rfl) | rfl
                · cases op <;>
                    exact ⟨_, by
                      simp only [AtomSep.evalSimdImmShiftPure?, AtomSep.liftSimdSatResult?,
                        evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags, h0f, hq]
                      simp; rfl⟩
                · exact ⟨_, by
                    simp only [AtomSep.evalSimdImmShiftPure?, AtomSep.liftSimdSatResult?,
                      evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags, h0f, hq]
                    simp; rfl⟩
                · exact ⟨_, by
                    simp only [AtomSep.evalSimdImmShiftPure?, AtomSep.liftSimdSatResult?,
                      evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags, h0f, hq]
                    simp; rfl⟩
                · exact ⟨_, by
                    simp only [AtomSep.evalSimdImmShiftPure?, AtomSep.liftSimdSatResult?,
                      evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags, h0f, hq]
                    simp; rfl⟩
              · split at hv
                · rename_i hSli
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hSli
                  rcases hSli with ⟨⟨rfl, hopc⟩, hq⟩
                  rcases hopc with rfl | rfl <;>
                    exact ⟨_, by simp only [AtomSep.evalSimdImmShiftPure?, h0f, hq]; simp; rfl⟩
                · split at hv
                  · rename_i hShrn
                    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hShrn
                    rcases hShrn with ⟨⟨rfl, hopc⟩, hb3⟩
                    rcases hopc with rfl | rfl <;>
                      exact ⟨_, by
                        simp only [AtomSep.evalSimdImmShiftPure?, AtomSep.liftSimdSatResult?,
                          evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags, h0f, hb3]
                        simp; rfl⟩
                  · cases hv
        refine ⟨hEval, fun st => ?_, rfl,
          fun _ => by rw [isCtPureNoEff_simdImmShift, hDitCov], hDitCov⟩
        rcases simdImmShift_step_aux st hv with ⟨_, _, hexec⟩; rw [hexec]; rfl
      · split at hCls
        · rename_i hrmw
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hrmw
          rcases hrmw with ⟨⟨rfl, ho2⟩, hv⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hTbl
          rcases hTbl with ⟨_, rfl, _⟩
          have ⟨_, h15, _, _, _⟩ := simdModImmRmw_cmode_props hv
          have hDitCov : isDitCovered (.simdImmShift q op 0#4 immb opc rn rd) = true := by
            simp only [isDitCovered, simdImmShiftOpTiming, ho2, bne, h15]; rfl
          refine ⟨⟨_, by rw [evalPureInstr?_simdImmShift]; exact simdModImmRmw_evalPure rb ho2 hv⟩,
            fun st => by rw [simdModImmRmw_step_aux st ho2 hv]; rfl,
            rfl,
            fun _ => by rw [isCtPureNoEff_simdImmShift, hDitCov],
            hDitCov⟩
        · cases hCls
  case simdDupScalar imm5 rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        have h0f : (imm5.extractLsb' 0 4 == 0#4) = false := by
          simpa [simdDupScalarValid, bne_iff_ne] using hv
        exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdDupScalarPure?]; rw [h0f]; rfl⟩,
          fun st => by simp [execInstPure, h0f]; rfl, rfl, fun _ => rfl, rfl⟩
      · cases hCls
  case cryptoSha2Reg opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        have hEv : ∃ rb', AtomSep.evalPureInstr? pc (.cryptoSha2Reg opcode rn rd) rb =
            some (pc + 4#64, rb') := by
          rcases cryptoSha2RegValid_cases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
        refine ⟨hEv, fun st => ?_, rfl, fun _ => rfl, rfl⟩
        rcases cryptoSha2Reg_step_aux hv (st.readVReg128 rd) (st.readVReg128 rn) with ⟨res, _, hOk⟩
        simp [execInstPure, hOk, applySimdResult]; rfl
      · cases hCls
  case cryptoSha3Reg opcode rm rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        have hEv : ∃ rb', AtomSep.evalPureInstr? pc (.cryptoSha3Reg opcode rm rn rd) rb =
            some (pc + 4#64, rb') := by
          rcases cryptoSha3RegValid_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨_, rfl⟩
        refine ⟨hEv, fun st => ?_, rfl, fun _ => rfl, rfl⟩
        rcases cryptoSha3Reg_step_aux hv (st.readVReg128 rd) (st.readVReg128 rn)
          (st.readVReg128 rm) with ⟨res, hOk⟩
        simp [execInstPure, hOk, applySimdResult]; rfl
      · cases hCls
  case cryptoSha512Reg2 rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
        Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
      exact ⟨⟨_, rfl⟩, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
  case cryptoSha512Reg3 opcode rm rn rd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, Option.some.injEq,
        Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
      have hEv : ∃ rb', AtomSep.evalPureInstr? pc (.cryptoSha512Reg3 opcode rm rn rd) rb =
          some (pc + 4#64, rb') := by
        rcases bv2_cases opcode with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      exact ⟨hEv, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
  case simdThreeDiff q u size rm opcode rn rd =>
      split at hCls
      · rename_i hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls; rcases hCls with ⟨rfl, _, _⟩
        simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hTbl; rcases hTbl with ⟨_, rfl, _⟩
        have hDitCov := validSimdThreeDiff_ditCovered (q := q) (u := u) (rm := rm)
          (rn := rn) (rd := rd) hv
        have hNotBad := validSimdThreeDiff_not_bad hv
        have hEv : ∃ rb', AtomSep.evalPureInstr? pc (.simdThreeDiff q u size rm opcode rn rd) rb =
            some (pc + 4#64, rb') := by
          dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?]
          simp only [hNotBad, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
        exact ⟨hEv,
          fun st => by simp [execInstPure, hv]; rfl,
          rfl,
          fun _ => by rw [isCtPureNoEff_simdThreeDiff, hDitCov],
          hDitCov⟩
      · cases hCls

/-- Every `.ditSafe` classified `Arm64RawSimd` island emits empty per-instruction effects under
    `PSTATE.DIT = 1` and a constant-time-safe trace `[.pc s.pc]`. -/
public theorem arm64RawSimd_ditSafe_ctTrace? {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty}
    (s : State) (hDit : s.dit = true)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .ditSafe, retTys)) :
    instEffects s (execInstPure insn s) insn = [] ∧
    AsmCore.ctTrace? (.pc s.pc :: instEffects s (execInstPure insn s) insn) =
      some [.pc s.pc] := by
  have hCt : AtomSep.Effects.isCtPureNoEff insn = true :=
    (arm64RawSimd_evalPure_props (pc := s.pc) (AtomSep.MachineRegs.ofState s) hCls hTbl).2.2.2.1 rfl
  have hEff : instEffects s (execInstPure insn s) insn = [] :=
    AtomSep.Effects.instEffects_dit_eq_nil_of_isCtPureNoEff hDit hCt
  exact ⟨hEff, by rw [hEff]; rfl⟩

/-- Scalar-to-`v128` bitcast relation (`0x100..0x103`) for SIMD memory rules. -/
public theorem arm64RawSimdRel_scalarToV128 (w : W) (v : BitVec w.bits) :
    arm64RawSimdRel (SimdRawKey.scalarToV128 w).toRawId
      [.int w v] [.v128 (v.zeroExtend 128)] := by
  cases w <;> rfl

/-- `v128`-to-scalar bitcast relation (`0x104..0x107`) for SIMD memory rules. -/
public theorem arm64RawSimdRel_v128ToScalar (w : W) (v : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.v128ToScalar w).toRawId
      [.v128 v] [.int w (v.truncate w.bits)] := by
  cases w <;> rfl

/-- Characterization of `ORR Vd.8B, Vn.8B, Vm.8B` (`0x243`) input-output relation. -/
public theorem arm64RawSimdRel_orr8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame false false 2#2 0b00011#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (((vn ||| vm).truncate 64).zeroExtend 128)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  have hv : simdThreeSameValid false false 2#2 0b00011#5 = true := by decide
  have hr : simdThreeSameReadsRd false 2#2 0b00011#5 = false := by decide
  have h5 : (0b00011#5 == 0b00101#5) = false := by decide
  simp only [SimdRawKey.ofRawId?_toRawId, hv, hr, h5, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn, .v128 vm] =>
      dsimp only at h
      have hev : evalSimdThreeSameVal false false 2#2 0b00011#5 0#128 vn vm =
          some (((vn ||| vm).truncate 64).zeroExtend 128) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, vm, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | [.v128 _] | .int _ _ :: _ :: _ | .bool _ :: _ :: _
    | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _ | .v128 _ :: .v128 _ :: _ :: _ =>
      dsimp only at h; cases h
  · rintro ⟨vn, vm, rfl, rfl⟩
    dsimp only
    have hev : evalSimdThreeSameVal false false 2#2 0b00011#5 0#128 vn vm =
        some (((vn ||| vm).truncate 64).zeroExtend 128) := rfl
    rw [hev]; rfl

/-- Characterization of `CMEQ Vd.8B, Vn.8B, Vm.8B` (`0x291`) input-output relation. -/
public theorem arm64RawSimdRel_cmeq8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame false true 0#2 0b10001#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128))] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  have hv : simdThreeSameValid false true 0#2 0b10001#5 = true := by decide
  have hr : simdThreeSameReadsRd true 0#2 0b10001#5 = false := by decide
  have h5 : (0b10001#5 == 0b00101#5) = false := by decide
  simp only [SimdRawKey.ofRawId?_toRawId, hv, hr, h5, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn, .v128 vm] =>
      dsimp only at h
      have hev : evalSimdThreeSameVal false true 0#2 0b10001#5 0#128 vn vm =
          some (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, vm, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | [.v128 _] | .int _ _ :: _ :: _ | .bool _ :: _ :: _
    | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _ | .v128 _ :: .v128 _ :: _ :: _ =>
      dsimp only at h; cases h
  · rintro ⟨vn, vm, rfl, rfl⟩
    dsimp only
    have hev : evalSimdThreeSameVal false true 0#2 0b10001#5 0#128 vn vm =
        some (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) := rfl
    rw [hev]; rfl

/-- Characterization of `CMLT Vd.8B, Vn.8B, #0` (`0x40a`) input-output relation. -/
public theorem arm64RawSimdRel_cmltZero8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc false false 0#2 0b01010#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128))] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  have hv : simdTwoRegMiscValid false false 0#2 0b01010#5 = true := by decide
  have hr : simdTwoRegMiscReadsRd false 0b01010#5 = false := rfl
  simp only [SimdRawKey.ofRawId?_toRawId, hv, hr, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      have hev : evalSimdTwoRegMiscVal false false 0#2 0b01010#5 0#128 vn =
          some (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only
    have hev : evalSimdTwoRegMiscVal false false 0#2 0b01010#5 0#128 vn =
        some (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
    rw [hev]; rfl

/-- Characterization of `CMGE Vd.8B, Vn.8B, #0` (`0x488`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc false true 0#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128))] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  have hv : simdTwoRegMiscValid false true 0#2 0b01000#5 = true := by decide
  have hr : simdTwoRegMiscReadsRd false 0b01000#5 = false := rfl
  simp only [SimdRawKey.ofRawId?_toRawId, hv, hr, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      have hev : evalSimdTwoRegMiscVal false true 0#2 0b01000#5 0#128 vn =
          some (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only
    have hev : evalSimdTwoRegMiscVal false true 0#2 0b01000#5 0#128 vn =
        some (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) := rfl
    rw [hev]; rfl

/-- Parameterized characterization of `CMGE Vd.<T>, Vn.<T>, #0` (`simdTwoRegMisc`, `u = true`,
    `opc = 0b01000`) for all valid arrangements (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
public theorem arm64RawSimdRel_cmgeZero_iff (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q true size 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          mapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128))] := by
  have hv : simdTwoRegMiscValid q true size 0b01000#5 = true := by
    simp [simdTwoRegMiscValid]; simpa using hValid
  have hr : simdTwoRegMiscReadsRd q 0b01000#5 = false := by
    simp [simdTwoRegMiscReadsRd]
  have hnot : (size == 0b11#2 && !q) = false := by
    cases h : (size == 0b11#2 && !q) <;> simp_all
  have hev : ∀ vn : BitVec 128,
      evalSimdTwoRegMiscVal q true size 0b01000#5 0#128 vn =
        some (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          mapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128)) := by
    intro vn
    unfold evalSimdTwoRegMiscVal
    simp [hnot]
  unfold arm64RawSimdRel arm64RawSimdEval
  simp only [SimdRawKey.ofRawId?_toRawId, hv, hr, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      rw [hev vn] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only; rw [hev vn]; rfl

/-- Characterization of `CMGE Vd.16B, Vn.16B, #0` (`0x588`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero16B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc true true 0#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128))] :=
  arm64RawSimdRel_cmgeZero_iff true 0#2 (by decide) ins outs

/-- Characterization of `CMGE Vd.4S, Vn.4S, #0` (`0x5c8`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero4S_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc true true 2#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 32 vn (fun a => if !a.getLsbD 31 then 0xffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmgeZero_iff true 2#2 (by decide) ins outs

/-- Characterization of `CMGE Vd.2D, Vn.2D, #0` (`0x5e8`, `opc = 0b01000`) input-output relation. -/
public theorem arm64RawSimdRel_cmgeZero2D_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc true true 3#2 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 64 vn (fun a =>
          if !a.getLsbD 63 then 0xffffffffffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmgeZero_iff true 3#2 (by decide) ins outs

/-- Parameterized characterization of 3-register signed `CMGE Vd.<T>, Vn.<T>, Vm.<T>`
    (`simdThreeSame`, `u = false`, `opc = 0b00111`) for all valid arrangements
    (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
public theorem arm64RawSimdRel_cmge_iff (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q false size 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          let signBit : BitVec 128 := 1#128 <<< (esize - 1)
          zipSimdLanes q esize vn vm (fun a b =>
            if BitVec.ule (b ^^^ signBit) (a ^^^ signBit) then laneMask else 0#128))] := by
  have hv : simdThreeSameValid q false size 0b00111#5 = true := by
    simp [simdThreeSameValid]; simpa using hValid
  have hr : simdThreeSameReadsRd false size 0b00111#5 = false := by
    simp [simdThreeSameReadsRd]
  have hne5 : (0b00111#5 == 0b00101#5) = false := rfl
  have hnot : (size == 0b11#2 && !q) = false := by
    cases h : (size == 0b11#2 && !q) <;> simp_all
  have hev : ∀ vn vm : BitVec 128,
      evalSimdThreeSameVal q false size 0b00111#5 0#128 vn vm =
        some (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          let signBit : BitVec 128 := 1#128 <<< (esize - 1)
          zipSimdLanes q esize vn vm (fun a b =>
            if BitVec.ule (b ^^^ signBit) (a ^^^ signBit) then laneMask else 0#128)) := by
    intro vn vm
    unfold evalSimdThreeSameVal
    simp [hnot]
  unfold arm64RawSimdRel arm64RawSimdEval
  simp only [SimdRawKey.ofRawId?_toRawId, hv, hr, hne5, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro h
    match ins with
    | [.v128 vn, .v128 vm] =>
      dsimp only at h
      rw [hev vn vm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, vm, rfl, h.symm⟩
    | [] | [_] | [.int _ _, _] | [.bool _, _] | [.v128 _, .int _ _] | [.v128 _, .bool _]
    | _ :: _ :: _ :: _ => simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩
    dsimp only; rw [hev vn vm]; rfl

/-- Characterization of 3-register signed `CMGE Vd.8B, Vn.8B, Vm.8B` (`0x207`). -/
public theorem arm64RawSimdRel_cmge8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame false false 0#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes false 8 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff false 0#2 (by decide) ins outs

/-- Characterization of 3-register signed `CMGE Vd.16B, Vn.16B, Vm.16B` (`0x307`). -/
public theorem arm64RawSimdRel_cmge16B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 8 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff true 0#2 (by decide) ins outs

/-- Characterization of 3-register signed `CMGE Vd.4S, Vn.4S, Vm.4S` (`0x347`). -/
public theorem arm64RawSimdRel_cmge4S_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame true false 2#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 32 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80000000#128) (a ^^^ 0x80000000#128) then 0xffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff true 2#2 (by decide) ins outs

/-- Characterization of 3-register signed `CMGE Vd.2D, Vn.2D, Vm.2D` (`0x367`). -/
public theorem arm64RawSimdRel_cmge2D_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame true false 3#2 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128, ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 64 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x8000000000000000#128) (a ^^^ 0x8000000000000000#128)
          then 0xffffffffffffffff#128 else 0#128))] :=
  arm64RawSimdRel_cmge_iff true 3#2 (by decide) ins outs

/-- Characterization of `UMAXV Bd, Vn.8B` (`0x68a`) input-output relation. -/
public theorem arm64RawSimdRel_umaxv8B_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.acrossLanes false true 0#2 0b01010#5).toRawId ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧
        outs = [.v128 (Id.run do
          let mut cur : BitVec 128 := 0#128
          for i in [0:8] do
            let lane := (vn >>> (i * 8)) &&& 0xff#128
            if BitVec.ult cur lane then
              cur := lane
          return cur)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  have hv : simdAcrossLanesValid false true 0#2 0b01010#5 = true := by decide
  simp only [SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte]
  constructor
  · intro h
    match ins with
    | [.v128 vn] =>
      dsimp only at h
      have hev : evalSimdAcrossLanesVal false true 0#2 0b01010#5 vn =
          some (Id.run do
            let mut cur : BitVec 128 := 0#128
            for i in [0:8] do
              let lane := (vn >>> (i * 8)) &&& 0xff#128
              if BitVec.ult cur lane then
                cur := lane
            return cur) := rfl
      rw [hev] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => simp at h
  · rintro ⟨vn, rfl, rfl⟩
    dsimp only
    have hev : evalSimdAcrossLanesVal false true 0#2 0b01010#5 vn =
        some (Id.run do
          let mut cur : BitVec 128 := 0#128
          for i in [0:8] do
            let lane := (vn >>> (i * 8)) &&& 0xff#128
            if BitVec.ult cur lane then
              cur := lane
          return cur) := rfl
    rw [hev]; rfl

/-- Characterization of `DUP Vd.8B, Wn` (`0x1011`) input-output relation. -/
public theorem arm64RawSimdRel_dup8BGpr_iff (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup false false 0b00001#5 0b0001#4).toRawId ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧
        outs = [.v128 (mapSimdLanes false 8 0#128 (fun _ => (xn.zeroExtend 128) &&& 0xff#128))] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  have hk : simdInsDupKind? false false 0b00001#5 0b0001#4 = some .dupGpr := by decide
  have he : simdInsDupEsize 0b00001#5 = 8 := by decide
  simp only [SimdRawKey.ofRawId?_toRawId, hk, he]
  cases ins with
  | nil => simp
  | cons a r1 =>
    cases a <;> cases r1 <;> try simp
    rename_i w xn
    cases w <;> simp [eq_comm]

/-- Exact relational characterization of `scalarToV128` (`0x100..0x103`). -/
public theorem arm64RawSimdRel_scalarToV128_iff (w : W) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.scalarToV128 w).toRawId ins outs ↔
      ∃ v : BitVec w.bits, ins = [.int w v] ∧ outs = [.v128 (v.zeroExtend 128)] := by
  constructor
  · intro h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h
    cases w <;> (
      dsimp only at h
      rcases ins with _ | ⟨v0, _ | _⟩
      · simp at h
      · cases v0 with
        | int w0 v =>
          cases w0 <;> first | exact ⟨v, rfl, (Option.some.inj h).symm⟩ | simp at h
        | _ => simp at h
      · simp at h)
  · rintro ⟨v, rfl, rfl⟩
    exact arm64RawSimdRel_scalarToV128 w v

/-- Exact relational characterization of `v128ToScalar` (`0x104..0x107`). -/
public theorem arm64RawSimdRel_v128ToScalar_iff (w : W) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.v128ToScalar w).toRawId ins outs ↔
      ∃ v : BitVec 128, ins = [.v128 v] ∧ outs = [.int w (v.truncate w.bits)] := by
  constructor
  · intro h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h
    cases w <;> (
      dsimp only at h
      rcases ins with _ | ⟨v0, _ | _⟩
      · simp at h
      · cases v0 with
        | v128 v => exact ⟨v, rfl, (Option.some.inj h).symm⟩
        | _ => simp at h
      · simp at h)
  · rintro ⟨v, rfl, rfl⟩
    exact arm64RawSimdRel_v128ToScalar w v

/-- Exact relational characterization of `fmov w, s` (`0x110`). -/
public theorem arm64RawSimdRel_fmovWFromS_iff (ins outs : List Val) :
    arm64RawSimdRel 0x110 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 ((vn.truncate 32).zeroExtend 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovWFromS.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h
    dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov x, d` (`0x111`). -/
public theorem arm64RawSimdRel_fmovXFromD_iff (ins outs : List Val) :
    arm64RawSimdRel 0x111 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 (vn.truncate 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovXFromD.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h
    dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov s, w` (`0x113`). -/
public theorem arm64RawSimdRel_fmovSFromW_iff (ins outs : List Val) :
    arm64RawSimdRel 0x113 ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧ outs = [.v128 ((xn.truncate 32).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovSFromW.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h
    dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov d, x` (`0x114`). -/
public theorem arm64RawSimdRel_fmovDFromX_iff (ins outs : List Val) :
    arm64RawSimdRel 0x114 ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧ outs = [.v128 (xn.zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovDFromX.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h
    dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmul s, s, s` (`0x120`). -/
public theorem arm64RawSimdRel_fmulF32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x120 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmulF32.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h
    · simp at h
    · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmul d, d, d` (`0x121`). -/
public theorem arm64RawSimdRel_fmulF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x121 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmulF64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h
    · simp at h
    · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fneg s, s` (`0x122`). -/
public theorem arm64RawSimdRel_fnegF32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x122 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fnegF32.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fneg d, d` (`0x119`). -/
public theorem arm64RawSimdRel_fnegF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x119 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fnegF64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov s, s` (`0x11a`). -/
public theorem arm64RawSimdRel_fmovF32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11a ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 32).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovF32.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov d, d` (`0x11b`). -/
public theorem arm64RawSimdRel_fmovF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11b ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 64).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovF64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf s, w` (`0x11c`). -/
public theorem arm64RawSimdRel_ucvtfF32U32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11c ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_32 true (xn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF32U32.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf s, x` (`0x11d`). -/
public theorem arm64RawSimdRel_ucvtfF32U64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11d ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_64 true xn).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF32U64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf d, w` (`0x11e`). -/
public theorem arm64RawSimdRel_ucvtfF64U32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11e ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_32 true (xn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF64U32.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ucvtf d, x` (`0x11f`). -/
public theorem arm64RawSimdRel_ucvtfF64U64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x11f ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_64 true xn).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.ucvtfF64U64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fadd d, d, d` (`0x123`). -/
public theorem arm64RawSimdRel_faddF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x123 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.faddF64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h
    · simp at h
    · cases v0 with
      | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj h).symm⟩
          | _ => simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fsub d, d, d` (`0x124`). -/
public theorem arm64RawSimdRel_fsubF64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x124 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fsubF64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h
    · simp at h
    · cases v0 with
      | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj h).symm⟩
          | _ => simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `scvtf d, w` (`0x125`). -/
public theorem arm64RawSimdRel_scvtfF64S32_iff (ins outs : List Val) :
    arm64RawSimdRel 0x125 ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_32 false (xn.truncate 32)).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.scvtfF64S32.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `scvtf d, x` (`0x126`). -/
public theorem arm64RawSimdRel_scvtfF64S64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x126 ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_64 false xn).zeroExtend 128)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.scvtfF64S64.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fcvt{n,p,m,z}{s,u}` scalar `f64` -> GPR (`0x140..0x14f`). -/
public theorem arm64RawSimdRel_fcvtIntF64_iff (sf unsigned : Bool) (rmode : BitVec 2)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcvtIntF64 sf unsigned rmode).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToInt64_64 unsigned rmode (vn.truncate 64)
           else (evalFpToInt32_64 unsigned rmode (vn.truncate 64)).zeroExtend 64)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `frint*` scalar `f64` (`0x150..0x157`, `opc3 ≠ 5`). -/
public theorem arm64RawSimdRel_frintF64_iff (opc3 : BitVec 3) (hv : frintF64Valid opc3 = true)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.frintF64 opc3).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 (0b001000#6 ||| opc3.zeroExtend 6) (vn.truncate 64)).zeroExtend 128)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; simp only [hv, ↓reduceIte]
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fcmp` / `fcmpe` scalar `f64` register compare (`withZero = false`). -/
public theorem arm64RawSimdRel_fcmpF64_reg_iff (signalNaN : Bool) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcmpF64 false signalNaN).toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        let ps := evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h
    · simp at h
    · cases v0 with
      | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj h).symm⟩
          | _ => simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fcmp` / `fcmpe` scalar `f64` against `#0.0` (`withZero = true`). -/
public theorem arm64RawSimdRel_fcmpF64_zero_iff (signalNaN : Bool) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcmpF64 true signalNaN).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        let ps := evalFpCmp64 signalNaN (vn.truncate 64) 0#64
        ins = [.v128 vn] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of fixed-point `scvtf`/`ucvtf` -> `f64` (`0xc00..0xcff`). -/
public theorem arm64RawSimdRel_fpFixedToF64_iff (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fpFixedToF64 sf unsigned scale).toRawId ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128
          ((if sf then evalFixedToFp64_64 unsigned (64 - scale.toNat) xn
            else evalFixedToFp64_32 unsigned (64 - scale.toNat) (xn.truncate 32)).zeroExtend 128)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; simp only [hv, ↓reduceIte]
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of fixed-point `fcvtzs`/`fcvtzu` `f64` -> GPR (`0xd00..0xdff`). -/
public theorem arm64RawSimdRel_fcvtzFixedF64_iff (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.fcvtzFixedF64 sf unsigned scale).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToIntRound64_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)
           else (evalFpToIntRound32_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)).zeroExtend 64)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; simp only [hv, ↓reduceIte]
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with
      | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩
      | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational witness for any valid `SimdPermute` island (`0x800..0x83f`). -/
public theorem arm64RawSimdRel_permute (q : Bool) (size : BitVec 2) (opcode : BitVec 3)
    (vn vm : BitVec 128) (hv : simdPermuteValid q size opcode = true) :
    arm64RawSimdRel (SimdRawKey.permute q size opcode).toRawId [.v128 vn, .v128 vm]
      [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]
  simp [hv]

private theorem ofRawId?_eq_preserveLow64_iff (r : RawId) :
    SimdRawKey.ofRawId? r = some .preserveLow64 ↔ r = 0x118 := by
  have ipos : ∀ {α : Type} {c : Prop} [Decidable c] {a b : α}, c → (if c then a else b) = a :=
    fun h => ite_eq_left_of_eq_true _ _ (eq_true h)
  have ineg : ∀ {α : Type} {c : Prop} [Decidable c] {a b : α}, ¬c → (if c then a else b) = b :=
    fun h => ite_eq_right_of_eq_false _ _ (eq_false h)
  constructor
  · intro h
    unfold SimdRawKey.ofRawId? at h
    by_cases h1 : r < 0x100
    · rw [ipos h1] at h; cases h
    rw [ineg h1] at h
    by_cases h2 : r < 0x200
    · rw [ipos h2] at h
      by_cases h2a : r < 0x140
      · rw [ipos h2a] at h
        split at h <;> first | rfl | cases h
      rw [ineg h2a] at h
      by_cases h2b : r < 0x150; · rw [ipos h2b] at h; cases h
      rw [ineg h2b] at h
      by_cases h2c : r < 0x158; · rw [ipos h2c] at h; cases h
      rw [ineg h2c] at h
      by_cases h2d : r < 0x15c; · rw [ipos h2d] at h; cases h
      rw [ineg h2d] at h
      by_cases h2e : r < 0x160; · rw [ipos h2e] at h; cases h
      rw [ineg h2e] at h
      by_cases h2f : r < 0x180; · rw [ipos h2f] at h; cases h
      rw [ineg h2f] at h
      by_cases h2g : r < 0x188; · rw [ipos h2g] at h; cases h
      rw [ineg h2g] at h
      by_cases h2h : r < 0x190; · rw [ipos h2h] at h; cases h
      rw [ineg h2h] at h
      by_cases h2i : r < 0x1a0; · rw [ipos h2i] at h; cases h
      rw [ineg h2i] at h
      by_cases h2j : r < 0x1a8; · rw [ipos h2j] at h; cases h
      rw [ineg h2j] at h
      by_cases h2k : r < 0x1ac; · rw [ipos h2k] at h; cases h
      rw [ineg h2k] at h
      by_cases h2l : (r == 0x1ac) = true; · rw [ipos h2l] at h; cases h
      rw [ineg h2l] at h
      by_cases h2m : (r == 0x1ad) = true; · rw [ipos h2m] at h; cases h
      rw [ineg h2m] at h
      by_cases h2n : r < 0x1b0; · rw [ipos h2n] at h; cases h
      rw [ineg h2n] at h
      by_cases h2o : r < 0x1b4; · rw [ipos h2o] at h; cases h
      rw [ineg h2o] at h
      by_cases h2p : r < 0x1b8; · rw [ipos h2p] at h; cases h
      rw [ineg h2p] at h; cases h
    rw [ineg h2] at h
    by_cases h3 : r < 0x400; · rw [ipos h3] at h; cases h
    rw [ineg h3] at h
    by_cases h4 : r < 0x600; · rw [ipos h4] at h; cases h
    rw [ineg h4] at h
    by_cases h5 : r < 0x800; · rw [ipos h5] at h; cases h
    rw [ineg h5] at h
    by_cases h6 : r < 0x840; · rw [ipos h6] at h; cases h
    rw [ineg h6] at h
    by_cases h7 : r < 0x860; · rw [ipos h7] at h; cases h
    rw [ineg h7] at h
    by_cases h8 : (r == 0x860) = true; · rw [ipos h8] at h; cases h
    rw [ineg h8] at h
    by_cases h9 : r < 0x880; · rw [ipos h9] at h; cases h
    rw [ineg h9] at h
    by_cases h10 : r < 0x890; · rw [ipos h10] at h; cases h
    rw [ineg h10] at h
    by_cases h10a : r < 0x8a0; · rw [ipos h10a] at h; cases h
    rw [ineg h10a] at h
    by_cases h10b : r < 0x8c0; · rw [ipos h10b] at h; cases h
    rw [ineg h10b] at h
    by_cases h10c : r < 0x8e0; · rw [ipos h10c] at h; cases h
    rw [ineg h10c] at h
    by_cases h10d : r < 0x8e8; · rw [ipos h10d] at h; cases h
    rw [ineg h10d] at h
    by_cases h10e : (r == 0x8e8) = true; · rw [ipos h10e] at h; cases h
    rw [ineg h10e] at h
    by_cases h10f : r < 0x8ec; · rw [ipos h10f] at h; cases h
    rw [ineg h10f] at h
    by_cases h10g : r < 0x8f0; · rw [ipos h10g] at h; cases h
    rw [ineg h10g] at h
    by_cases h10h : r < 0x900; · rw [ipos h10h] at h; cases h
    rw [ineg h10h] at h
    by_cases h10i : r < 0xa00; · rw [ipos h10i] at h; cases h
    rw [ineg h10i] at h
    by_cases h10j : r < 0xa40; · rw [ipos h10j] at h; cases h
    rw [ineg h10j] at h
    by_cases h10k : r < 0xa80; · rw [ipos h10k] at h; cases h
    rw [ineg h10k] at h
    by_cases h10l : r < 0xb00; · rw [ipos h10l] at h; cases h
    rw [ineg h10l] at h
    by_cases h10m : r < 0xb80; · rw [ipos h10m] at h; cases h
    rw [ineg h10m] at h
    by_cases h10n : r < 0xc00; · rw [ipos h10n] at h; cases h
    rw [ineg h10n] at h
    by_cases h10o : r < 0xd00; · rw [ipos h10o] at h; cases h
    rw [ineg h10o] at h
    by_cases h10p : r < 0xe00; · rw [ipos h10p] at h; cases h
    rw [ineg h10p] at h
    by_cases h11 : r < 0x1000; · rw [ipos h11] at h; cases h
    rw [ineg h11] at h
    by_cases h12 : r < 0x1800; · rw [ipos h12] at h; cases h
    rw [ineg h12] at h
    by_cases h12a : r < 0x1900; · rw [ipos h12a] at h; cases h
    rw [ineg h12a] at h
    by_cases h12b : r < 0x1a00; · rw [ipos h12b] at h; cases h
    rw [ineg h12b] at h
    by_cases h12c : r < 0x2000; · rw [ipos h12c] at h; cases h
    rw [ineg h12c] at h
    by_cases h12d : r < 0x2400; · rw [ipos h12d] at h; cases h
    rw [ineg h12d] at h
    by_cases h13 : r < 0x4000; · rw [ipos h13] at h; cases h
    rw [ineg h13] at h
    by_cases h14 : r < 0x8000; · rw [ipos h14] at h; cases h
    rw [ineg h14] at h
    by_cases h15 : r < 0xc000; · rw [ipos h15] at h; cases h
    rw [ineg h15] at h; cases h
  · rintro rfl; rfl

/-- Unfold `arm64RawSimdRel` to its exposed pure evaluator `arm64RawSimdEval` for every
    deterministic SIMD/FP island (`r ≠ 0x118`, i.e., not `preserveLow64`). -/
public theorem arm64RawSimdRel_iff_eval (r : RawId) (ins outs : List Val) (hne : r ≠ 0x118) :
    arm64RawSimdRel r ins outs ↔ arm64RawSimdEval r ins = some outs := by
  unfold arm64RawSimdRel
  cases h : SimdRawKey.ofRawId? r with
  | none => rfl
  | some k =>
      cases k with
      | preserveLow64 => exact False.elim (hne ((ofRawId?_eq_preserveLow64_iff r).mp h))
      | _ => rfl

/-- Every deterministic `arm64RawSimdEval` witness uniquely determines `arm64RawSimdRel` outputs
    (automatic `r ≠ 0x118` since `arm64RawSimdEval 0x118 _ = none`). -/
public theorem arm64RawSimdRel_eq_of_eval {r : RawId} {ins outs outs' : List Val}
    (hRel : arm64RawSimdRel r ins outs') (hEv : arm64RawSimdEval r ins = some outs) :
    outs' = outs := by
  unfold arm64RawSimdRel at hRel
  cases h : SimdRawKey.ofRawId? r with
  | none =>
      rw [h] at hRel
      simp only [arm64RawSimdEval, h] at hEv
      cases hEv
  | some k =>
      cases k with
      | preserveLow64 =>
          simp only [arm64RawSimdEval, h] at hEv
          cases hEv
      | _ =>
          rw [h] at hRel
          dsimp only at hRel
          rw [hEv] at hRel
          exact (Option.some.inj hRel).symm

/-- Exact relational characterization of `fmov x, v.d[1]` (`0x112`). -/
public theorem arm64RawSimdRel_fmovXFromVD1_iff (ins outs : List Val) :
    arm64RawSimdRel 0x112 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 (vn.extractLsb' 64 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovXFromVD1.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `fmov v.d[1], x` (`0x115`). -/
public theorem arm64RawSimdRel_fmovVD1FromX_iff (ins outs : List Val) :
    arm64RawSimdRel 0x115 ins outs ↔
      ∃ (vd : BitVec 128) (xn : BitVec 64),
        ins = [.v128 vd, .int .w64 xn] ∧ outs = [.v128 (xn ++ vd.truncate 64)] := by
  constructor
  · intro h
    change arm64RawSimdRel SimdRawKey.fmovVD1FromX.toRawId ins outs at h
    unfold arm64RawSimdRel arm64RawSimdEval at h
    rw [SimdRawKey.ofRawId?_toRawId] at h; dsimp only at h
    rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at h
    · simp at h
    · cases v0 with
      | v128 vd =>
          cases v1 with
          | int w1 xn => cases w1 <;> first | exact ⟨vd, xn, rfl, (Option.some.inj h).symm⟩ | simp at h
          | _ => simp at h
      | _ => simp at h
    · simp at h
  · rintro ⟨vd, xn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdThreeSame` (`0x200..0x3ff`). -/
public theorem arm64RawSimdRel_threeSame_general_iff
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId ins outs ↔
      simdThreeSameValid q u size opcode = true ∧
      if simdThreeSameReadsRd u size opcode then
        ∃ vd vn vm res : BitVec 128,
          ins = [.v128 vd, .v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode vd vn vm = some res ∧
          outs = [.v128 res]
      else if opcode == 0b00101#5 then
        ∃ vn vm vd res : BitVec 128,
          ins = [.v128 vn, .v128 vm, .v128 vd] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res]
      else
        ∃ vn vm res : BitVec 128,
          ins = [.v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hv : simdThreeSameValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    split
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
              cases v1 with
              | v128 vn =>
                  cases v2 with
                  | v128 vm =>
                      cases he : evalSimdThreeSameVal q u size opcode vd vn vm with
                      | none => simp [he] at h
                      | some res =>
                          simp only [he, Option.map_some, Option.some.injEq] at h
                          exact ⟨vd, vn, vm, res, rfl, he, h.symm⟩
                  | _ => simp at h
              | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, vm, res, rfl, he, rfl⟩
        simp [he]
    · split
      · constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
          · simp at h
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
                cases v1 with
                | v128 vm =>
                    cases v2 with
                    | v128 vd =>
                        cases he : evalSimdThreeSameVal q u size opcode 0#128 vn vm with
                        | none => simp [he] at h
                        | some res =>
                            simp only [he, Option.map_some, Option.some.injEq] at h
                            exact ⟨vn, vm, vd, res, rfl, he, h.symm⟩
                    | _ => simp at h
                | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, vd, res, rfl, he, rfl⟩
          simp [he]
      · constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
                cases v1 with
                | v128 vm =>
                    cases he : evalSimdThreeSameVal q u size opcode 0#128 vn vm with
                    | none => simp [he] at h
                    | some res =>
                        simp only [he, Option.map_some, Option.some.injEq] at h
                        exact ⟨vn, vm, res, rfl, he, h.symm⟩
                | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, res, rfl, he, rfl⟩
          simp [he]

/-- Exact relational characterization of `SimdTwoRegMisc` (`0x400..0x5ff`). -/
public theorem arm64RawSimdRel_twoRegMisc_general_iff
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId ins outs ↔
      simdTwoRegMiscValid q u size opcode = true ∧
      if simdTwoRegMiscReadsRd q opcode then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hv : simdTwoRegMiscValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    split
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
              cases v1 with
              | v128 vn =>
                  cases he : evalSimdTwoRegMiscVal q u size opcode vd vn with
                  | none => simp [he] at h
                  | some res =>
                      simp only [he, Option.map_some, Option.some.injEq] at h
                      exact ⟨vd, vn, res, rfl, he, h.symm⟩
              | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, he, rfl⟩
        simp [he]
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
              cases he : evalSimdTwoRegMiscVal q u size opcode 0#128 vn with
              | none => simp [he] at h
              | some res =>
                  simp only [he, Option.map_some, Option.some.injEq] at h
                  exact ⟨vn, res, rfl, he, h.symm⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, he, rfl⟩
        simp [he]

/-- Exact relational characterization of `SimdAcrossLanes` (`0x600..0x7ff`). -/
public theorem arm64RawSimdRel_acrossLanes_general_iff
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.acrossLanes q u size opcode).toRawId ins outs ↔
      simdAcrossLanesValid q u size opcode = true ∧
      ∃ vn res : BitVec 128,
        ins = [.v128 vn] ∧
        evalSimdAcrossLanesVal q u size opcode vn = some res ∧
        outs = [.v128 res] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hv : simdAcrossLanesValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | _⟩
      · simp at h
      · cases v0 with
        | v128 vn =>
            cases he : evalSimdAcrossLanesVal q u size opcode vn with
            | none => simp [he] at h
            | some res =>
                simp only [he, Option.map_some, Option.some.injEq] at h
                exact ⟨vn, res, rfl, he, h.symm⟩
        | _ => simp at h
      · simp at h
    · rintro ⟨vn, res, rfl, he, rfl⟩
      simp [he]

/-- Exact relational characterization of `SimdPermute` (`0x800..0x83f`). -/
public theorem arm64RawSimdRel_permute_general_iff
    (q : Bool) (size : BitVec 2) (opcode : BitVec 3) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.permute q size opcode).toRawId ins outs ↔
      simdPermuteValid q size opcode = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hv : simdPermuteValid q size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · simp at h
      · simp at h
      · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
      · simp at h
    · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdExt` (`0x840..0x85f`). -/
public theorem arm64RawSimdRel_ext_general_iff
    (q : Bool) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.ext q imm4).toRawId ins outs ↔
      simdExtValid q imm4 = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (evalSimdExtVal q imm4 vn vm)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hv : simdExtValid q imm4
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · simp at h
      · simp at h
      · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
      · simp at h
    · rintro ⟨vn, vm, rfl, rfl⟩; rfl

/-- Exact relational characterization of `ADDP Dd, Vn.2D` (`0x860`). -/
public theorem arm64RawSimdRel_addpScalar_general_iff (ins outs : List Val) :
    arm64RawSimdRel SimdRawKey.addpScalar.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  constructor
  · intro h
    rcases ins with _ | ⟨v0, _ | _⟩
    · simp at h
    · cases v0 <;> first | exact ⟨_, rfl, (Option.some.inj h).symm⟩ | simp at h
    · simp at h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdTbl` (`TBL`/`TBX`, `0x880..0x88f`). -/
public theorem arm64RawSimdRel_tbl_iff
    (q : Bool) (len : BitVec 2) (isTbx : Bool) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.tbl q len isTbx).toRawId ins outs ↔
      if isTbx then
        ∃ (vd : BitVec 128) (rest : List Val),
          ins = .v128 vd :: rest ∧ evalSimdTblArgs q len true vd rest = some outs
      else
        evalSimdTblArgs q len false 0#128 ins = some outs := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases isTbx
  · simp
  · simp only [↓reduceIte]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, rest⟩
      · simp at h
      · cases v0 with
        | v128 vd => exact ⟨vd, rest, rfl, h⟩
        | _ => simp at h
    · rintro ⟨vd, rest, rfl, h⟩; exact h

/-- Exact relational characterization of `SimdInsDup` (`0x1000..0x17ff`). -/
public theorem arm64RawSimdRel_insDup_iff
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId ins outs ↔
      let esize := simdInsDupEsize imm5
      let dstIdx := simdInsDupDstIdx imm5
      let mask : BitVec 128 := (1#128 <<< esize) - 1#128
      match simdInsDupKind? q op imm5 imm4 with
      | some .dupGpr =>
          ∃ xn : BitVec 64,
            ins = [.int .w64 xn] ∧
            outs = [.v128 (mapSimdLanes q esize 0#128 (fun _ => (xn.zeroExtend 128) &&& mask))]
      | some .dupElem =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            outs = [.v128 (mapSimdLanes q esize 0#128 (fun _ => getSimdLane vn esize dstIdx))]
      | some .insGpr =>
          ∃ (vd : BitVec 128) (xn : BitVec 64),
            ins = [.v128 vd, .int .w64 xn] ∧
            outs = [.v128 ((vd &&& ~~~(mask <<< (dstIdx * esize))) |||
              (((xn.zeroExtend 128) &&& mask) <<< (dstIdx * esize)))]
      | some .umov =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            let elem := (getSimdLane vn esize dstIdx).truncate 64
            outs = [.int .w64 (if q then elem else (elem.truncate 32).zeroExtend 64)]
      | some .smov =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            let elem := (getSimdLane vn esize dstIdx).truncate 64
            let signExt :=
              if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
            outs = [.int .w64 (if q then signExt else (signExt.truncate 32).zeroExtend 64)]
      | some .insElem =>
          ∃ vd vn : BitVec 128,
            ins = [.v128 vd, .v128 vn] ∧
            let srcIdx : Nat :=
              if esize == 8 then imm4.toNat
              else if esize == 16 then imm4.toNat >>> 1
              else if esize == 32 then imm4.toNat >>> 2
              else imm4.toNat >>> 3
            outs = [.v128 ((vd &&& ~~~(mask <<< (dstIdx * esize))) |||
              (getSimdLane vn esize srcIdx <<< (dstIdx * esize)))]
      | none => False := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hk : simdInsDupKind? q op imm5 imm4 with
  | none => simp
  | some k =>
      cases k <;> dsimp only
      · -- dupGpr
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with
            | int w0 xn => cases w0 <;> first | exact ⟨xn, rfl, (Option.some.inj h).symm⟩ | simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨xn, rfl, rfl⟩; rfl
      · -- dupElem
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
          · simp at h
        · rintro ⟨vn, rfl, rfl⟩; rfl
      · -- insGpr
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vd =>
                cases v1 with
                | int w1 xn => cases w1 <;> first | exact ⟨vd, xn, rfl, (Option.some.inj h).symm⟩ | simp at h
                | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vd, xn, rfl, rfl⟩; rfl
      · -- umov
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
          · simp at h
        · rintro ⟨vn, rfl, rfl⟩; rfl
      · -- smov
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | _⟩
          · simp at h
          · cases v0 with | v128 vn => exact ⟨vn, rfl, (Option.some.inj h).symm⟩ | _ => simp at h
          · simp at h
        · rintro ⟨vn, rfl, rfl⟩; rfl
      · -- insElem
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 <;> cases v1 <;> first | exact ⟨_, _, rfl, (Option.some.inj h).symm⟩ | simp at h
          · simp at h
        · rintro ⟨vd, vn, rfl, rfl⟩; rfl

/-- Exact relational characterization of `SimdImmShift` (`0x4000..0x7fff`). -/
public theorem arm64RawSimdRel_immShift_general_iff
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId ins outs ↔
      simdImmShiftValid q op immh opc = true ∧
      if simdImmShiftReadsRd q op opc then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hv : simdImmShiftValid q op immh opc
  · simp
  · simp only [↓reduceIte, true_and]
    split
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
              cases v1 with
              | v128 vn =>
                  cases he : evalSimdImmShiftVal q op immh immb opc vd vn with
                  | none => simp [he] at h
                  | some res =>
                      simp only [he, Option.map_some, Option.some.injEq] at h
                      exact ⟨vd, vn, res, rfl, he, h.symm⟩
              | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, he, rfl⟩
        simp [he]
    · constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
              cases he : evalSimdImmShiftVal q op immh immb opc 0#128 vn with
              | none => simp [he] at h
              | some res =>
                  simp only [he, Option.map_some, Option.some.injEq] at h
                  exact ⟨vn, res, rfl, he, h.symm⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, he, rfl⟩
        simp [he]

/-- Exact relational characterization of AdvSIMD read-modify-write modified-immediate
    (`ORR`/`BIC` vector immediate, `0x8000..0xbfff`). -/
public theorem arm64RawSimdRel_modImmRmw_iff
    (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.modImmRmw q op cmode imm8).toRawId ins outs ↔
      simdModImmRmwValid cmode = true ∧
      ∃ vd : BitVec 128,
        ins = [.v128 vd] ∧
        outs = [.v128 (evalSimdModImmRmwVal q op cmode imm8 vd)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]; dsimp only
  cases hv : simdModImmRmwValid cmode
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | _⟩
      · simp at h
      · cases v0 with
        | v128 vd =>
            simp only [Option.some.injEq] at h
            exact ⟨vd, rfl, h.symm⟩
        | _ => simp at h
      · simp at h
    · rintro ⟨vd, rfl, rfl⟩
      rfl

/-- Exact relational characterization of `FMOV Sd, Sn` (`0x116`). -/
public theorem arm64RawSimdRel_fmovSFromS_iff (ins outs : List Val) :
    arm64RawSimdRel 0x116 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 32).zeroExtend 128)] := by
  have hk : SimdRawKey.ofRawId? 0x116 = some .fmovSFromS := rfl
  constructor
  · intro h
    simp only [arm64RawSimdRel, arm64RawSimdEval, hk] at h
    split at h
    · rename_i vn
      simp only [Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩
    rfl

/-- Exact relational characterization of `FMOV Dd, Dn` (`0x117`). -/
public theorem arm64RawSimdRel_fmovDFromD_iff (ins outs : List Val) :
    arm64RawSimdRel 0x117 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 64).zeroExtend 128)] := by
  have hk : SimdRawKey.ofRawId? 0x117 = some .fmovDFromD := rfl
  constructor
  · intro h
    simp only [arm64RawSimdRel, arm64RawSimdEval, hk] at h
    split at h
    · rename_i vn
      simp only [Option.some.injEq] at h
      exact ⟨vn, rfl, h.symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩
    rfl

/-- Exact relational characterization of AAPCS64 low-64-bit `d8..d15` preservation (`0x118`). -/
public theorem arm64RawSimdRel_preserveLow64_iff (ins outs : List Val) :
    arm64RawSimdRel 0x118 ins outs ↔
      ∃ vIn vOut : BitVec 128,
        ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64 := by
  have hk : SimdRawKey.ofRawId? 0x118 = some .preserveLow64 := rfl
  simp [arm64RawSimdRel, hk]

/-- Characterization of two-input `SimdThreeSame` (`!simdThreeSameReadsRd`, `opcode ≠ 0b00101#5`)
    in `arm64RawSimdRel`. -/
public theorem arm64RawSimdRel_threeSame (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hValid : simdThreeSameValid q u size opcode = true)
    (hNoRd : simdThreeSameReadsRd u size opcode = false)
    (hNoSat : (opcode == 0b00101#5) = false)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId ins outs ↔
      ∃ vn vm res : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
        outs = [.v128 res] := by
  constructor
  · intro h
    simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
      hValid, hNoRd, hNoSat, ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · rename_i vn vm
      rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
      exact ⟨vn, vm, res, rfl, hEv, rfl⟩
    · cases h
  · rintro ⟨vn, vm, res, rfl, hEv, rfl⟩
    simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
      hValid, hNoRd, hNoSat, ↓reduceIte, Bool.false_eq_true, hEv, Option.map_some]

/-- Characterization of single-input `SimdTwoRegMisc` (`!simdTwoRegMiscReadsRd`) in
    `arm64RawSimdRel`. -/
public theorem arm64RawSimdRel_twoRegMisc (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (hValid : simdTwoRegMiscValid q u size opcode = true)
    (hNoRd : simdTwoRegMiscReadsRd q opcode = false := by decide) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId ins outs ↔
      ∃ vn res : BitVec 128,
        ins = [.v128 vn] ∧
        evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res ∧
        outs = [.v128 res] := by
  constructor
  · intro h
    simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
      hValid, hNoRd, ↓reduceIte, Bool.false_eq_true] at h
    split at h
    · rename_i vn
      rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
      exact ⟨vn, res, rfl, hEv, rfl⟩
    · cases h
  · rintro ⟨vn, res, rfl, hEv, rfl⟩
    simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
      hValid, hNoRd, ↓reduceIte, Bool.false_eq_true, hEv, Option.map_some]

/-- Exact relational characterization of parameterized `SimdThreeSame` (`0x200..0x3ff`). -/
public theorem arm64RawSimdRel_simdThreeSame_iff (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId ins outs ↔
      simdThreeSameValid q u size opcode = true ∧
      if simdThreeSameReadsRd u size opcode then
        ∃ vd vn vm res : BitVec 128,
          ins = [.v128 vd, .v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode vd vn vm = some res ∧
          outs = [.v128 res]
      else if opcode == 0b00101#5 then
        ∃ vn vm vd res : BitVec 128,
          ins = [.v128 vn, .v128 vm, .v128 vd] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res]
      else
        ∃ vn vm res : BitVec 128,
          ins = [.v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]
  dsimp only
  cases hv : simdThreeSameValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    cases hr : simdThreeSameReadsRd u size opcode
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ho : (opcode == 0b00101#5)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
              cases v1 with
              | v128 vm =>
                rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
                exact ⟨vn, vm, res, rfl, hEv, rfl⟩
              | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, res, rfl, hEv, rfl⟩
          simp [hEv]
      · simp only [↓reduceIte]
        constructor
        · intro h
          rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
          · simp at h
          · simp at h
          · simp at h
          · cases v0 with
            | v128 vn =>
              cases v1 with
              | v128 vm =>
                cases v2 with
                | v128 vd =>
                  rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
                  exact ⟨vn, vm, vd, res, rfl, hEv, rfl⟩
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          · simp at h
        · rintro ⟨vn, vm, vd, res, rfl, hEv, rfl⟩
          simp [hEv]
    · simp only [↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 vn =>
              cases v2 with
              | v128 vm =>
                rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
                exact ⟨vd, vn, vm, res, rfl, hEv, rfl⟩
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, vm, res, rfl, hEv, rfl⟩
        simp [hEv]

/-- Exact relational characterization of parameterized `SimdTwoRegMisc` (`0x400..0x5ff`). -/
public theorem arm64RawSimdRel_simdTwoRegMisc_iff (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId ins outs ↔
      simdTwoRegMiscValid q u size opcode = true ∧
      if simdTwoRegMiscReadsRd q opcode then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]
  dsimp only
  cases hv : simdTwoRegMiscValid q u size opcode
  · simp
  · simp only [↓reduceIte, true_and]
    cases hr : simdTwoRegMiscReadsRd q opcode
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
            rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
            exact ⟨vn, res, rfl, hEv, rfl⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, hEv, rfl⟩
        simp [hEv]
    · simp only [↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 vn =>
              rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
              exact ⟨vd, vn, res, rfl, hEv, rfl⟩
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, hEv, rfl⟩
        simp [hEv]

/-- Exact relational characterization of parameterized `SimdExt` (`0x840..0x85f`). -/
public theorem arm64RawSimdRel_simdExt_iff (q : Bool) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.ext q imm4).toRawId ins outs ↔
      simdExtValid q imm4 = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (evalSimdExtVal q imm4 vn vm)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]
  dsimp only
  cases hv : simdExtValid q imm4
  · simp
  · simp only [↓reduceIte, true_and]
    constructor
    · intro h
      rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · simp at h
      · simp at h
      · cases v0 with
        | v128 vn =>
          cases v1 with
          | v128 vm => exact ⟨vn, vm, rfl, (Option.some.inj h).symm⟩
          | _ => simp at h
        | _ => simp at h
      · simp at h
    · rintro ⟨vn, vm, rfl, rfl⟩
      rfl

/-- Exact relational characterization of parameterized `SimdTbl` (`0x880..0x88f`). -/
public theorem arm64RawSimdRel_simdTbl_iff (q : Bool) (len : BitVec 2) (isTbx : Bool)
    (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.tbl q len isTbx).toRawId ins outs ↔
      if isTbx then
        if len == 0#2 then
          ∃ vd t0 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 0#2 true t0 0#128 0#128 0#128 idxV vd)]
        else if len == 1#2 then
          ∃ vd t0 t1 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 t1, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 1#2 true t0 t1 0#128 0#128 idxV vd)]
        else if len == 2#2 then
          ∃ vd t0 t1 t2 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 t1, .v128 t2, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 2#2 true t0 t1 t2 0#128 idxV vd)]
        else
          ∃ vd t0 t1 t2 t3 idxV : BitVec 128,
            ins = [.v128 vd, .v128 t0, .v128 t1, .v128 t2, .v128 t3, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 3#2 true t0 t1 t2 t3 idxV vd)]
      else
        if len == 0#2 then
          ∃ t0 idxV : BitVec 128,
            ins = [.v128 t0, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 0#2 false t0 0#128 0#128 0#128 idxV 0#128)]
        else if len == 1#2 then
          ∃ t0 t1 idxV : BitVec 128,
            ins = [.v128 t0, .v128 t1, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 1#2 false t0 t1 0#128 0#128 idxV 0#128)]
        else if len == 2#2 then
          ∃ t0 t1 t2 idxV : BitVec 128,
            ins = [.v128 t0, .v128 t1, .v128 t2, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 2#2 false t0 t1 t2 0#128 idxV 0#128)]
        else
          ∃ t0 t1 t2 t3 idxV : BitVec 128,
            ins = [.v128 t0, .v128 t1, .v128 t2, .v128 t3, .v128 idxV] ∧
            outs = [.v128 (AtomSep.evalSimdTblVal q 3#2 false t0 t1 t2 t3 idxV 0#128)] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]
  dsimp only [evalSimdTblArgs]
  cases isTbx
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction len using bv2_elim
    · simp only [beq_self_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 t0 =>
            cases v1 with
            | v128 idxV => exact ⟨t0, idxV, rfl, (Option.some.inj h).symm⟩
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨t0, idxV, rfl, rfl⟩; rfl
    · simp only [show (1#2 == 0#2) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · cases v0 with
          | v128 t0 =>
            cases v1 with
            | v128 t1 =>
              cases v2 with
              | v128 idxV => exact ⟨t0, t1, idxV, rfl, (Option.some.inj h).symm⟩
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨t0, t1, idxV, rfl, rfl⟩; rfl
    · simp only [show (2#2 == 0#2) = false by decide, show (2#2 == 1#2) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · simp at h
        · cases v0 with
          | v128 t0 =>
            cases v1 with
            | v128 t1 =>
              cases v2 with
              | v128 t2 =>
                cases v3 with
                | v128 idxV => exact ⟨t0, t1, t2, idxV, rfl, (Option.some.inj h).symm⟩
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨t0, t1, t2, idxV, rfl, rfl⟩; rfl
    · simp only [show (3#2 == 0#2) = false by decide, show (3#2 == 1#2) = false by decide,
        show (3#2 == 2#2) = false by decide, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · simp at h
        · simp at h
        · cases v0 with
          | v128 t0 =>
            cases v1 with
            | v128 t1 =>
              cases v2 with
              | v128 t2 =>
                cases v3 with
                | v128 t3 =>
                  cases v4 with
                  | v128 idxV => exact ⟨t0, t1, t2, t3, idxV, rfl, (Option.some.inj h).symm⟩
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨t0, t1, t2, t3, idxV, rfl, rfl⟩; rfl
  · simp only [↓reduceIte]
    induction len using bv2_elim
    · simp only [beq_self_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
        · simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 t0 =>
              cases v2 with
              | v128 idxV => exact ⟨vd, t0, idxV, rfl, (Option.some.inj h).symm⟩
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · cases v0 <;> simp at h
      · rintro ⟨vd, t0, idxV, rfl, rfl⟩; rfl
    · simp only [show (1#2 == 0#2) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
        · simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 t0 =>
              cases v2 with
              | v128 t1 =>
                cases v3 with
                | v128 idxV => exact ⟨vd, t0, t1, idxV, rfl, (Option.some.inj h).symm⟩
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · cases v0 <;> simp at h
      · rintro ⟨vd, t0, t1, idxV, rfl, rfl⟩; rfl
    · simp only [show (2#2 == 0#2) = false by decide, show (2#2 == 1#2) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩
        · simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 t0 =>
              cases v2 with
              | v128 t1 =>
                cases v3 with
                | v128 t2 =>
                  cases v4 with
                  | v128 idxV => exact ⟨vd, t0, t1, t2, idxV, rfl, (Option.some.inj h).symm⟩
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · cases v0 <;> simp at h
      · rintro ⟨vd, t0, t1, t2, idxV, rfl, rfl⟩; rfl
    · simp only [show (3#2 == 0#2) = false by decide, show (3#2 == 1#2) = false by decide,
        show (3#2 == 2#2) = false by decide, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩
        · simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 <;> simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 t0 =>
              cases v2 with
              | v128 t1 =>
                cases v3 with
                | v128 t2 =>
                  cases v4 with
                  | v128 t3 =>
                    cases v5 with
                    | v128 idxV => exact ⟨vd, t0, t1, t2, t3, idxV, rfl, (Option.some.inj h).symm⟩
                    | _ => simp at h
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        · cases v0 <;> simp at h
      · rintro ⟨vd, t0, t1, t2, t3, idxV, rfl, rfl⟩; rfl

/-- Exact relational characterization of parameterized `SimdImmShift` (`0x4000..0x7fff`). -/
public theorem arm64RawSimdRel_simdImmShift_iff (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (ins outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId ins outs ↔
      simdImmShiftValid q op immh opc = true ∧
      if simdImmShiftReadsRd q op opc then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res ∧
          outs = [.v128 res] := by
  unfold arm64RawSimdRel arm64RawSimdEval
  rw [SimdRawKey.ofRawId?_toRawId]
  dsimp only
  cases hv : simdImmShiftValid q op immh opc
  · simp
  · simp only [↓reduceIte, true_and]
    cases hr : simdImmShiftReadsRd q op opc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | _⟩
        · simp at h
        · cases v0 with
          | v128 vn =>
            rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
            exact ⟨vn, res, rfl, hEv, rfl⟩
          | _ => simp at h
        · simp at h
      · rintro ⟨vn, res, rfl, hEv, rfl⟩
        simp [hEv]
    · simp only [↓reduceIte]
      constructor
      · intro h
        rcases ins with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases v0 with
          | v128 vd =>
            cases v1 with
            | v128 vn =>
              rcases Option.map_eq_some_iff.mp h with ⟨res, hEv, rfl⟩
              exact ⟨vd, vn, res, rfl, hEv, rfl⟩
            | _ => simp at h
          | _ => simp at h
        · simp at h
      · rintro ⟨vd, vn, res, rfl, hEv, rfl⟩
        simp [hEv]

/-- Every `.leakInputs` classified `Arm64RawSimd` island is a non-DIT `simdThreeSame` instruction. -/
public theorem arm64RawSimd_leakInputs_is_simdThreeSame {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .leakInputs, retTys)) :
    ∃ q u size rm opcode rn rd,
      insn = .simdThreeSame q u size rm opcode rn rd ∧
      isDitCovered insn = false := by
  have hDit : isDitCovered insn = false :=
    (arm64RawSimd_evalPure_props (pc := 0#64) default hCls hTbl).2.2.2.2.trans (by decide)
  cases insn <;> simp only [arm64RawSimdClassify] at hCls <;> try simp only [reduceCtorEq] at hCls
  case simdThreeSame q u size rm opcode rn rd =>
    exact ⟨q, u, size, rm, opcode, rn, rd, rfl, hDit⟩
  case simdTwoRegMisc q u size opcode rn rd =>
    split at hCls
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq, simdTwoRegMiscTiming] at hTbl
      have hT := hTbl.2.1
      split at hT <;> cases hT
    · cases hCls
  all_goals
    repeat' (first | (simp only [reduceCtorEq] at hCls) | (split at hCls))
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, _, _⟩
      simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId] at hTbl
      try (split at hTbl <;> simp at hTbl)
      try simp at hTbl

/-- Every non-saturating `.ditSafe` classified `Arm64RawSimd` island preserves `s.fpsr`
    unconditionally (all `.ditSafe` islands except `SQDMULH`/`SQRDMULH`, `opcode = 22`). -/
public theorem arm64RawSimd_ditSafe_preserves_fpsr {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty} (s : State)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .ditSafe, retTys))
    (hFpsr : arm64RawSimdPreservesFpsr r = true := by decide) :
    (execInstPure insn s).fpsr = s.fpsr := by
  rcases (arm64RawSimd_evalPure_props (pc := s.pc) (AtomSep.MachineRegs.ofState s) hCls hTbl).1
    with ⟨rb', hEval⟩
  let s0 : State := { s with status := .Running }
  have hS := AtomSep.evalPureInstr?_sound (s := s) rfl hEval
  have hS0 := AtomSep.evalPureInstr?_sound (s := s0) rfl (by exact hEval)
  rcases arm64RawSimd_step_sound s0 rfl hCls hTbl with ⟨_, _, _, _, _, _, hFpsr0, _⟩
  have hF0 := hFpsr0 rfl hFpsr
  have hEq : (execInstPure insn s).fpsr = (execInstPure insn s0).fpsr := by
    rw [hS, hS0]
    rfl
  exact hEq.trans hF0

/-! ## 7. `IslandMachineBridge` & `Arm64.ExecAtEff` Bridge Lemmas -/

private theorem ofState_writeLoc (s : State) (loc : Arm64Loc) (v : Val) :
    AtomSep.MachineRegs.ofState (Arm64Loc.writeLoc s loc v) =
      Arm64Loc.writeMachineRegs (AtomSep.MachineRegs.ofState s) loc v := by
  cases loc with
  | x n =>
      have hne : (BitVec.ofNat 5 n.val == 31#5) = false := by
        have hlt : (BitVec.ofNat 5 n.val).toNat < 31 := by
          simp [BitVec.toNat_ofNat]; omega
        exact bv5_ne_31 hlt
      have hw : Arm64Loc.writeLoc s (.x n) v =
          s.writeReg64 (.gpr (BitVec.ofNat 5 n.val)) v.as64 := by
        simp [Arm64Loc.writeLoc, CpuState.writeReg64, hne]
      rw [hw, AtomSep.MachineRegs.ofState_writeReg64]
      rfl
  | sp => rfl
  | v n =>
      have hw : Arm64Loc.writeLoc s (.v n) v =
          s.writeVReg128 (BitVec.ofNat 5 n.val) v.as128 := rfl
      rw [hw, AtomSep.MachineRegs.ofState_writeVReg128]
      rfl
  | flagN | flagZ | flagC | flagV => rfl

private theorem ofState_writeLocs (s : State) (updates : List (Arm64Loc × Val)) :
    AtomSep.MachineRegs.ofState (Arm64Loc.writeLocs s updates) =
      Arm64Loc.writeMachineRegsList (AtomSep.MachineRegs.ofState s) updates := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨loc, val⟩
      simp only [Arm64Loc.writeLocs_cons, Arm64Loc.writeMachineRegsList, List.foldl_cons]
      rw [ih, ofState_writeLoc]
      rfl

private theorem writeLocs_setFpsr (s : State) (fpsr : BitVec 32)
    (updates : List (Arm64Loc × Val)) :
    Arm64Loc.writeLocs { s with fpsr := fpsr } updates =
      { Arm64Loc.writeLocs s updates with fpsr := fpsr } := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨loc, val⟩
      simp only [Arm64Loc.writeLocs_cons]
      have h1 : Arm64Loc.writeLoc { s with fpsr := fpsr } loc val =
          { Arm64Loc.writeLoc s loc val with fpsr := fpsr } := by
        cases loc <;> rfl
      rw [h1, ih]

private theorem readLoc_setFpsr (s : State) (fpsr : BitVec 32) (loc : Arm64Loc) :
    Arm64Loc.readLoc { s with fpsr := fpsr } loc = Arm64Loc.readLoc s loc := by
  cases loc <;> rfl

private theorem readLoc_eq_of_ofState_eq {s₁ s₂ : State}
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) (loc : Arm64Loc) :
    Arm64Loc.readLoc s₁ loc = Arm64Loc.readLoc s₂ loc := by
  rw [← Arm64Loc.readMachineRegs_ofState, ← Arm64Loc.readMachineRegs_ofState, hRegs]

private theorem vregs_read_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (v : VReg) :
    s₁.vregs.read v = s₂.vregs.read v := by
  have h := hLoc (Arm64Loc.ofVReg v)
  rw [readLoc_ofVReg, readLoc_ofVReg] at h
  exact Val.v128.inj h

private theorem vregWords_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (v : VReg) :
    vregWords s₁ v = vregWords s₂ v := by
  simp [vregWords, vregs_read_eq_of_readLoc_eq hLoc v]

private theorem readReg64_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (reg : Reg) :
    s₁.readReg64 reg = s₂.readReg64 reg := by
  cases reg with
  | xzr => rfl
  | sp =>
      have h := hLoc .sp
      simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h
      exact h
  | gpr idx =>
      by_cases hlt : idx.toNat < 31
      · have h := hLoc (.x ⟨idx.toNat, hlt⟩)
        have h1 : Arm64Loc.readLoc s₁ (.x ⟨idx.toNat, hlt⟩) = .int .w64 (s₁.readReg64 (.gpr idx)) := by
          simp [Arm64Loc.readLoc, CpuState.readReg64, bv5_ne_31 hlt]
        have h2 : Arm64Loc.readLoc s₂ (.x ⟨idx.toNat, hlt⟩) = .int .w64 (s₂.readReg64 (.gpr idx)) := by
          simp [Arm64Loc.readLoc, CpuState.readReg64, bv5_ne_31 hlt]
        rw [h1, h2] at h
        simpa using h
      · have h31 : idx = 31#5 := by
          apply BitVec.eq_of_toNat_eq
          have := idx.isLt
          simp only [BitVec.toNat_ofNat]
          omega
        subst h31
        rfl

private theorem arm64RawSimd_leakInputs_opcode5 {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .leakInputs, retTys)) :
    ∃ q size rm rn rd,
      insn = .simdThreeSame q true size rm 0b00101#5 rn rd ∧
      size ≠ 0b11#2 ∧
      inLocs = [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd] ∧
      isDitCovered insn = false := by
  rcases arm64RawSimd_leakInputs_is_simdThreeSame hCls hTbl with
    ⟨q, u, size, rm, opcode, rn, rd, rfl, hDit⟩
  simp only [arm64RawSimdClassify] at hCls
  split at hCls
  · rename_i hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hCls
    rcases hCls with ⟨rfl, rfl, rfl⟩
    simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at hTbl
    rcases hTbl with ⟨_, hTim, _⟩
    have hop5 : opcode = 0b00101#5 := by
      unfold simdThreeSameValid at hv
      by_cases h3 : opcode == 0b00011#5
      · have := eq_of_beq h3; subst this; simp [simdThreeSameTiming] at hTim
      · by_cases h5 : opcode == 0b00101#5
        · exact eq_of_beq h5
        · by_cases hCmp : opcode == 0b00110#5 || opcode == 0b00111#5 ||
              opcode == 0b01000#5 || opcode == 0b10000#5 || opcode == 0b10001#5
          · rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hCmp :
                (((opcode = 6#5 ∨ opcode = 7#5) ∨ opcode = 8#5) ∨ opcode = 16#5) ∨ opcode = 17#5) with
              (((rfl | rfl) | rfl) | rfl) | rfl <;> simp [simdThreeSameTiming] at hTim
          · by_cases hMm : opcode == 0b01100#5 || opcode == 0b01101#5
            · rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hMm :
                  opcode = 12#5 ∨ opcode = 13#5) with rfl | rfl <;>
                simp [simdThreeSameTiming] at hTim
            · by_cases hMla : opcode == 0b10010#5 || opcode == 0b10100#5 || opcode == 0b10101#5
              · rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hMla :
                    (opcode = 18#5 ∨ opcode = 20#5) ∨ opcode = 21#5) with (rfl | rfl) | rfl <;>
                  simp [simdThreeSameTiming] at hTim
              · by_cases h19 : opcode == 0b10011#5
                · have := eq_of_beq h19; subst this; simp [simdThreeSameTiming] at hTim
                · by_cases h22 : opcode == 0b10110#5
                  · have := eq_of_beq h22; subst this; simp [simdThreeSameTiming] at hTim
                  · by_cases h23 : opcode == 0b10111#5
                    · have := eq_of_beq h23; subst this; simp [simdThreeSameTiming] at hTim
                    · simp [h3, h5, hCmp, hMm, hMla, h19, h22, h23] at hv
    subst hop5
    have hv' : u = true ∧ size ≠ 0b11#2 := by
      simpa [simdThreeSameValid, Bool.and_eq_true, bne_iff_ne] using hv
    rcases hv' with ⟨rfl, hsz⟩
    exact ⟨q, size, rm, rn, rd, rfl, hsz, by simp [simdThreeSameReadsRd], hDit⟩
  · cases hCls

private theorem machineRegs_with_fpsr_self (rb : AtomSep.MachineRegs) :
    { rb with fpsr := rb.fpsr } = rb := by
  cases rb; rfl

private theorem fmovGprVec_preserves_fpsr (sf : Bool) (ftype rmode : BitVec 2)
    (opcode : BitVec 3) (rn rd : BitVec 5) (s : State)
    (hOp : opcode = 0b110#3 ∨ opcode = 0b111#3) :
    (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s).fpsr = s.fpsr := by
  rcases hOp with rfl | rfl <;>
    (simp [execInstPure, CpuState.advancePC, CpuState.writeReg32, CpuState.writeReg64,
       CpuState.writeVReg32, CpuState.writeVReg64, CpuState.writeVReg128];
     repeat' (split <;> try rfl))

private theorem arm64RawSimd_fpsr_eq_ditSafe_or_leakInputs {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {s₁ s₂ : State}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, timing, retTys))
    (hNotVar : timing ≠ .varTime)
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) :
    (execInstPure insn s₁).fpsr = (execInstPure insn s₂).fpsr := by
  have hFpsrIn : s₁.fpsr = s₂.fpsr := congrArg AtomSep.MachineRegs.fpsr hRegs
  cases timing with
  | varTime => exact absurd rfl hNotVar
  | ditSafe =>
      cases hFpsr : arm64RawSimdPreservesFpsr r with
      | true =>
          rw [arm64RawSimd_ditSafe_preserves_fpsr s₁ hCls hTbl hFpsr,
              arm64RawSimd_ditSafe_preserves_fpsr s₂ hCls hTbl hFpsr, hFpsrIn]
      | false =>
          have hV128 : ∀ v : VReg, s₁.readVReg128 v = s₂.readVReg128 v := fun v => by
            rw [← AtomSep.MachineRegs.readVReg128_ofState, ← AtomSep.MachineRegs.readVReg128_ofState, hRegs]
          cases insn <;> simp only [arm64RawSimdClassify] at hCls <;> try simp only [reduceCtorEq] at hCls
          case simdThreeSame q u size rm opcode rn rd =>
            split at hCls
            · rename_i hv
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, _, _⟩
              have hop22 : opcode = 0b10110#5 := by
                simpa [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] using hFpsr
              subst hop22
              have hsz12 : (size == 0b01#2 || size == 0b10#2) = true := by
                simpa [simdThreeSameValid] using hv
              have hnot3q : (size == 0b11#2 && !q) = false := by
                rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hsz12 :
                  size = 1#2 ∨ size = 2#2) with rfl | rfl <;> rfl
              have hExec : ∀ st : State,
                  execInstPure (.simdThreeSame q u size rm 0b10110#5 rn rd) st =
                    applySimdSatResult st rd
                      (evalSimdThreeSameExt q u size 0b10110#5
                        (st.readVReg128 rd) (st.readVReg128 rn) (st.readVReg128 rm))
                      (evalSimdThreeSameExtSatFlags q u size 0b10110#5
                        (st.readVReg128 rn) (st.readVReg128 rm)) := by
                intro st; simp [execInstPure, hnot3q]
              rw [hExec s₁, hExec s₂, hV128 rd, hV128 rn, hV128 rm]
              cases evalSimdThreeSameExt q u size 0b10110#5
                  (s₂.readVReg128 rd) (s₂.readVReg128 rn) (s₂.readVReg128 rm) <;>
                cases evalSimdThreeSameExtSatFlags q u size 0b10110#5
                  (s₂.readVReg128 rn) (s₂.readVReg128 rm) <;>
                simp [applySimdSatResult, CpuState.advancePC, CpuState.orFpsr,
                  CpuState.writeVReg128, hFpsrIn]
            · cases hCls
          all_goals
            repeat' (first | (simp only [reduceCtorEq] at hCls) | (split at hCls))
            all_goals
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, _, _⟩
              simp [arm64RawSimdPreservesFpsr, SimdRawKey.ofRawId?_toRawId] at hFpsr
  | leakInputs =>
      rcases arm64RawSimd_leakInputs_opcode5 hCls hTbl with
        ⟨q, size, rm, rn, rd, rfl, hsz, _, _⟩
      have hnot3q : (size == 0b11#2 && !q) = false := by simp [hsz]
      have hV128 : ∀ v : VReg, s₁.readVReg128 v = s₂.readVReg128 v := fun v => by
        rw [← AtomSep.MachineRegs.readVReg128_ofState, ← AtomSep.MachineRegs.readVReg128_ofState, hRegs]
      have hExec : ∀ st : State,
          execInstPure (.simdThreeSame q true size rm 0b00101#5 rn rd) st =
            applySimdSatResult st rd
              (evalSimdThreeSameExt q true size 0b00101#5
                (st.readVReg128 rd) (st.readVReg128 rn) (st.readVReg128 rm))
              (evalSimdThreeSameExtSatFlags q true size 0b00101#5
                (st.readVReg128 rn) (st.readVReg128 rm)) := by
        intro st
        simp [execInstPure, hnot3q]
      rw [hExec s₁, hExec s₂, hV128 rd, hV128 rn, hV128 rm]
      cases evalSimdThreeSameExt q true size 0b00101#5
          (s₂.readVReg128 rd) (s₂.readVReg128 rn) (s₂.readVReg128 rm) <;>
        cases evalSimdThreeSameExtSatFlags q true size 0b00101#5
          (s₂.readVReg128 rn) (s₂.readVReg128 rm) <;>
        simp [applySimdSatResult, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128, hFpsrIn]

private theorem arm64RawSimd_fpsr_eq_fmovGprVec {r : RawId}
    {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fmovGprVec sf ftype rmode opcode rn rd) = some (r, inLocs, outLocs))
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) :
    (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₁).fpsr =
      (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₂).fpsr := by
        have hFpsrIn : s₁.fpsr = s₂.fpsr := congrArg AtomSep.MachineRegs.fpsr hRegs
        have hV128 : ∀ v : VReg, s₁.readVReg128 v = s₂.readVReg128 v := fun v => by
          rw [← AtomSep.MachineRegs.readVReg128_ofState, ← AtomSep.MachineRegs.readVReg128_ofState, hRegs]
        have hR64 : ∀ r : Reg, s₁.readReg64 r = s₂.readReg64 r := fun r => by
          rw [← AtomSep.MachineRegs.readReg64_ofState, ← AtomSep.MachineRegs.readReg64_ofState, hRegs]
        simp only [arm64RawSimdClassify] at hCls
        split at hCls
        · have hOp : opcode = 0b110#3 := eq_of_beq ‹_›
          rw [fmovGprVec_preserves_fpsr sf ftype rmode opcode rn rd s₁ (Or.inl hOp),
              fmovGprVec_preserves_fpsr sf ftype rmode opcode rn rd s₂ (Or.inl hOp), hFpsrIn]
        · split at hCls
          · have hOp : opcode = 0b111#3 := eq_of_beq ‹_›
            rw [fmovGprVec_preserves_fpsr sf ftype rmode opcode rn rd s₁ (Or.inr hOp),
                fmovGprVec_preserves_fpsr sf ftype rmode opcode rn rd s₂ (Or.inr hOp), hFpsrIn]
          · split at hCls
            · rename_i _ _ hUcvtf
              have hRmOp : rmode = 0b00#2 ∧ opcode = 0b011#3 := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hUcvtf
              rcases hRmOp with ⟨rfl, rfl⟩
              have hR32 : s₁.readReg32 (Reg.fromZRBits rn) = s₂.readReg32 (Reg.fromZRBits rn) := by
                simp only [CpuState.readReg32, hR64]
              split at hCls
              · split at hCls
                · rename_i h1
                  rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h1 :
                    sf = false ∧ ftype = 0b00#2) with ⟨rfl, rfl⟩
                  simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
                    CpuState.writeVReg128, hFpsrIn, hR32]
                · split at hCls
                  · rename_i _ h2
                    rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h2 :
                      sf = true ∧ ftype = 0b00#2) with ⟨rfl, rfl⟩
                    simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
                      CpuState.writeVReg128, hFpsrIn, hR64]
                  · split at hCls
                    · rename_i _ _ h3
                      rcases (by simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h3 :
                        sf = false ∧ ftype = 0b01#2) with ⟨rfl, rfl⟩
                      simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
                        CpuState.writeVReg128, hFpsrIn, hR32]
                    · split at hCls
                      · rename_i _ _ _ h4
                        rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h4 :
                          sf = true ∧ ftype = 0b01#2) with ⟨rfl, rfl⟩
                        simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
                          CpuState.writeVReg128, hFpsrIn, hR64]
                      · cases hCls
              · cases hCls
            · split at hCls
              · rename_i _ _ _ hScvtf
                have hSc : rmode = 0b00#2 ∧ opcode = 0b010#3 ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hScvtf
                rcases hSc with ⟨rfl, rfl, hFt⟩
                have hR32 : s₁.readReg32 (Reg.fromZRBits rn) = s₂.readReg32 (Reg.fromZRBits rn) := by
                  simp only [CpuState.readReg32, hR64]
                rcases hFt with rfl | rfl <;> cases sf <;>
                  simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
                    CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn, hR32, hR64]
              · split at hCls
                · rename_i _ _ _ _ hFcvt
                  have hFc : (opcode = 0b000#3 ∨ opcode = 0b001#3) ∧ (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                    simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFcvt
                  rcases hFc with ⟨hOp01, hFt⟩
                  have hV32 : s₁.readVReg32 rn = s₂.readVReg32 rn := by
                    simp only [CpuState.readVReg32, hV128]
                  have hV64 : s₁.readVReg64 rn = s₂.readVReg64 rn := by
                    simp only [CpuState.readVReg64, hV128]
                  rcases hFt with rfl | rfl <;> rcases hOp01 with rfl | rfl <;> cases sf <;>
                    simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeReg32,
                      CpuState.writeReg64, hFpsrIn, hV32, hV64]
                · split at hCls
                  · rename_i _ _ _ _ _ hFcvta
                    have hFa : rmode = 0b00#2 ∧ (opcode = 0b100#3 ∨ opcode = 0b101#3) ∧
                        (ftype = 0b00#2 ∨ ftype = 0b01#2) := by
                      simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFcvta
                    rcases hFa with ⟨rfl, hOp45, hFt⟩
                    have hV32 : s₁.readVReg32 rn = s₂.readVReg32 rn := by
                      simp only [CpuState.readVReg32, hV128]
                    have hV64 : s₁.readVReg64 rn = s₂.readVReg64 rn := by
                      simp only [CpuState.readVReg64, hV128]
                    rcases hFt with rfl | rfl <;> rcases hOp45 with rfl | rfl <;> cases sf <;>
                      simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeReg32,
                        CpuState.writeReg64, hFpsrIn, hV32, hV64]
                  · cases hCls

private theorem arm64RawSimd_fpsr_eq_fpDataProc1 {r : RawId}
    {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : VReg)
    (hCls : arm64RawSimdClassify (.fpDataProc1 ftype opcode rn rd) = some (r, inLocs, outLocs))
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) :
    (execInstPure (.fpDataProc1 ftype opcode rn rd) s₁).fpsr =
      (execInstPure (.fpDataProc1 ftype opcode rn rd) s₂).fpsr := by
        have hFpsrIn : s₁.fpsr = s₂.fpsr := congrArg AtomSep.MachineRegs.fpsr hRegs
        have hV128 : ∀ v : VReg, s₁.readVReg128 v = s₂.readVReg128 v := fun v => by
          rw [← AtomSep.MachineRegs.readVReg128_ofState, ← AtomSep.MachineRegs.readVReg128_ofState, hRegs]
        simp only [arm64RawSimdClassify] at hCls
        have hV32 : s₁.readVReg32 rn = s₂.readVReg32 rn := by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : s₁.readVReg64 rn = s₂.readVReg64 rn := by
          simp only [CpuState.readVReg64, hV128]
        split at hCls
        · have hEq : opcode = 0b000000#6 := eq_of_beq ‹_›; subst hEq
          split at hCls
          · have hEq : ftype = 0b00#2 := eq_of_beq ‹_›; subst hEq
            simp [execInstPure, CpuState.advancePC, CpuState.writeVReg32, CpuState.writeVReg128, hFpsrIn]
          · split at hCls
            · have hEq : ftype = 0b01#2 := eq_of_beq ‹_›; subst hEq
              simp [execInstPure, CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn]
            · cases hCls
        · split at hCls
          · have hEq : opcode = 0b000001#6 := eq_of_beq ‹_›; subst hEq
            split at hCls
            · have hEq : ftype = 0b00#2 := eq_of_beq ‹_›; subst hEq
              simp [execInstPure, CpuState.advancePC, CpuState.writeVReg32, CpuState.writeVReg128, hFpsrIn]
            · split at hCls
              · have hEq : ftype = 0b01#2 := eq_of_beq ‹_›; subst hEq
                simp [execInstPure, CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn]
              · cases hCls
          · split at hCls
            · have hEq : opcode = 0b000010#6 := eq_of_beq ‹_›; subst hEq
              split at hCls
              · have hEq : ftype = 0b00#2 := eq_of_beq ‹_›; subst hEq
                simp [execInstPure, CpuState.advancePC, CpuState.writeVReg32, CpuState.writeVReg128, hFpsrIn]
              · split at hCls
                · have hEq : ftype = 0b01#2 := eq_of_beq ‹_›; subst hEq
                  simp [execInstPure, CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn]
                · cases hCls
            · split at hCls
              · rename_i _ _ _ hSqrt
                have hSq : ftype = 0b00#2 ∧ opcode = 0b000011#6 := by
                  simpa [Bool.and_eq_true, beq_iff_eq] using hSqrt
                rcases hSq with ⟨rfl, rfl⟩
                simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
                  CpuState.writeVReg128, hFpsrIn, hV32]
              · split at hCls
                · rename_i _ _ _ _ hCvt3264
                  have hC : ftype = 0b00#2 ∧ opcode = 0b000101#6 := by
                    simpa [Bool.and_eq_true, beq_iff_eq] using hCvt3264
                  rcases hC with ⟨rfl, rfl⟩
                  simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
                    CpuState.writeVReg128, hFpsrIn, hV32]
                · split at hCls
                  · rename_i _ _ _ _ _ hCvt6432
                    have hC : ftype = 0b01#2 ∧ opcode = 0b000100#6 := by
                      simpa [Bool.and_eq_true, beq_iff_eq] using hCvt6432
                    rcases hC with ⟨rfl, rfl⟩
                    simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
                      CpuState.writeVReg128, hFpsrIn, hV64]
                  · split at hCls
                    · rename_i _ _ _ _ _ _ hFrint
                      have hFr : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ opcode.extractLsb' 3 3 = 0b001#3 ∧
                          frintF64Valid (opcode.truncate 3) = true := by
                        simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using hFrint
                      rcases hFr with ⟨hFt, hHi, hVal⟩
                      rcases hFt with rfl | rfl <;>
                        (rcases frint_opcode_cases hHi hVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
                            CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn, hV32, hV64])
                    · cases hCls

private theorem arm64RawSimd_fpsr_eq_varTime {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {retTys : List Ty}
    {s₁ s₂ : State}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .varTime, retTys))
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) :
    (execInstPure insn s₁).fpsr = (execInstPure insn s₂).fpsr := by
      have hFpsrIn : s₁.fpsr = s₂.fpsr := congrArg AtomSep.MachineRegs.fpsr hRegs
      have hV128 : ∀ v : VReg, s₁.readVReg128 v = s₂.readVReg128 v := fun v => by
        rw [← AtomSep.MachineRegs.readVReg128_ofState, ← AtomSep.MachineRegs.readVReg128_ofState, hRegs]
      have hR64 : ∀ r : Reg, s₁.readReg64 r = s₂.readReg64 r := fun r => by
        rw [← AtomSep.MachineRegs.readReg64_ofState, ← AtomSep.MachineRegs.readReg64_ofState, hRegs]
      cases insn
      case fmovGprVec sf ftype rmode opcode rn rd =>
        exact arm64RawSimd_fpsr_eq_fmovGprVec sf ftype rmode opcode rn rd hCls hRegs
      case fpDataProc1 ftype opcode rn rd =>
        exact arm64RawSimd_fpsr_eq_fpDataProc1 ftype opcode rn rd hCls hRegs
      all_goals (simp only [arm64RawSimdClassify] at hCls; try simp only [reduceCtorEq] at hCls)
      case fpDataProc2 ftype rm opcode rn rd =>
        have hV32 : ∀ v : VReg, s₁.readVReg32 v = s₂.readVReg32 v := fun v => by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
          simp only [CpuState.readVReg64, hV128]
        split at hCls
        · have hEq : opcode = 0b0000#4 := eq_of_beq ‹_›; subst hEq
          split at hCls
          · have hEq : ftype = 0b00#2 := eq_of_beq ‹_›; subst hEq
            simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
              CpuState.writeVReg128, hFpsrIn, hV32]
          · split at hCls
            · have hEq : ftype = 0b01#2 := eq_of_beq ‹_›; subst hEq
              simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
                CpuState.writeVReg128, hFpsrIn, hV64]
            · cases hCls
        · split at hCls
          · cases hCls
          · split at hCls
            · rename_i _ _ hAdd
              have hA : ftype = 0b01#2 ∧ opcode = 0b0010#4 := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hAdd
              rcases hA with ⟨rfl, rfl⟩
              simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
                CpuState.writeVReg128, hFpsrIn, hV64]
            · split at hCls
              · rename_i _ _ _ hSub
                have hS : ftype = 0b01#2 ∧ opcode = 0b0011#4 := by
                  simpa [Bool.and_eq_true, beq_iff_eq] using hSub
                rcases hS with ⟨rfl, rfl⟩
                simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
                  CpuState.writeVReg128, hFpsrIn, hV64]
              · split at hCls
                · rename_i _ _ _ _ hFp2
                  have h2 : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fp2OpValid opcode = true := by
                    simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFp2
                  rcases h2 with ⟨hFt, hVal⟩
                  have hLe : opcode ≤ 0b1000#4 := of_decide_eq_true hVal
                  rcases hFt with rfl | rfl <;>
                    simp [execInstPure, hLe, CpuState.advancePC, CpuState.orFpsr,
                      CpuState.writeVReg32, CpuState.writeVReg64, CpuState.writeVReg128,
                      hFpsrIn, hV32, hV64]
                · cases hCls
      case fpDataProc3 ftype o1 rm o0 ra rn rd =>
        have hV32 : ∀ v : VReg, s₁.readVReg32 v = s₂.readVReg32 v := fun v => by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
          simp only [CpuState.readVReg64, hV128]
        split at hCls
        · rename_i hFt
          have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
            simpa [Bool.or_eq_true, beq_iff_eq] using hFt
          rcases hF with rfl | rfl <;>
            simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
              CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn, hV32, hV64]
        · cases hCls
      case fpImm ftype imm8 rd =>
        split at hCls
        · rename_i hFt
          have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
            simpa [Bool.or_eq_true, beq_iff_eq] using hFt
          rcases hF with rfl | rfl <;>
            simp [execInstPure, CpuState.advancePC, CpuState.writeVReg32, CpuState.writeVReg64,
              CpuState.writeVReg128, hFpsrIn]
        · cases hCls
      case fpCompare ftype rm op rn opcode2 =>
        have hV32 : ∀ v : VReg, s₁.readVReg32 v = s₂.readVReg32 v := fun v => by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
          simp only [CpuState.readVReg64, hV128]
        split at hCls
        · rename_i hCmp
          have hC : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ op = 0b00#2 ∧
              (opcode2 = 0b00000#5 ∨ opcode2 = 0b01000#5 ∨
               opcode2 = 0b10000#5 ∨ opcode2 = 0b11000#5) := by
            simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc, or_assoc] using hCmp
          rcases hC with ⟨hFt, rfl, hOp2⟩
          rcases hFt with rfl | rfl <;> rcases hOp2 with rfl | rfl | rfl | rfl <;>
            simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.setPState,
              hFpsrIn, hV32, hV64]
        · cases hCls
      case fpCondCompare ftype rm cond rn op nzcv =>
        have hV32 : ∀ v : VReg, s₁.readVReg32 v = s₂.readVReg32 v := fun v => by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
          simp only [CpuState.readVReg64, hV128]
        have hPs : s₁.pstate = s₂.pstate := congrArg AtomSep.MachineRegs.pstate hRegs
        split at hCls
        · rename_i hFt
          have hF : ftype = 0b00#2 ∨ ftype = 0b01#2 := by
            simpa [Bool.or_eq_true, beq_iff_eq] using hFt
          rcases hF with rfl | rfl <;>
            simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.setPState,
              hFpsrIn, hV32, hV64, hPs]
        · cases hCls
      case fpFixedConv sf ftype rmode opcode scale rn rd =>
        have hV32 : s₁.readVReg32 rn = s₂.readVReg32 rn := by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : s₁.readVReg64 rn = s₂.readVReg64 rn := by
          simp only [CpuState.readVReg64, hV128]
        have hR32 : s₁.readReg32 (Reg.fromZRBits rn) = s₂.readReg32 (Reg.fromZRBits rn) := by
          simp only [CpuState.readReg32, hR64]
        split at hCls
        · rename_i hFtSc
          have hFS : (ftype = 0b00#2 ∨ ftype = 0b01#2) ∧ fpFixedConvScaleValid sf scale = true := by
            simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hFtSc
          rcases hFS with ⟨hFt, hVal⟩
          have hNotUndef := fpFixedConv_not_undef hVal
          split at hCls
          · rename_i hToFp
            have hRmOp : rmode = 0b00#2 ∧ (opcode = 0b010#3 ∨ opcode = 0b011#3) := by
              simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToFp
            rcases hRmOp with ⟨rfl, hOp23⟩
            rcases hFt with rfl | rfl <;> rcases hOp23 with rfl | rfl <;> cases sf <;>
              simp [execInstPure, hNotUndef, CpuState.advancePC, CpuState.orFpsr,
                CpuState.writeVReg32, CpuState.writeVReg64, CpuState.writeVReg128,
                hFpsrIn, hR32, hR64]
          · split at hCls
            · rename_i _ hToInt
              have hRmOp : rmode = 0b11#2 ∧ (opcode = 0b000#3 ∨ opcode = 0b001#3) := by
                simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hToInt
              rcases hRmOp with ⟨rfl, hOp01⟩
              rcases hFt with rfl | rfl <;> rcases hOp01 with rfl | rfl <;> cases sf <;>
                simp [execInstPure, hNotUndef, CpuState.advancePC, CpuState.orFpsr,
                  CpuState.writeReg32, CpuState.writeReg64, hFpsrIn, hV32, hV64]
            · cases hCls
        · cases hCls
      case simdFabdScalar is64 rm rn rd =>
        have hV32 : ∀ v : VReg, s₁.readVReg32 v = s₂.readVReg32 v := fun v => by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
          simp only [CpuState.readVReg64, hV128]
        cases is64 <;>
          simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
            CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn, hV32, hV64]
      case simdIntToFpScalar unsigned is64 rn rd =>
        have hV32 : ∀ v : VReg, s₁.readVReg32 v = s₂.readVReg32 v := fun v => by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
          simp only [CpuState.readVReg64, hV128]
        cases is64 <;>
          simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
            CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn, hV32, hV64]
      case simdFpToIntScalar unsigned is64 rn rd =>
        have hV32 : ∀ v : VReg, s₁.readVReg32 v = s₂.readVReg32 v := fun v => by
          simp only [CpuState.readVReg32, hV128]
        have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
          simp only [CpuState.readVReg64, hV128]
        cases is64 <;>
          simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg32,
            CpuState.writeVReg64, CpuState.writeVReg128, hFpsrIn, hV32, hV64]
      case simdThreeSame q u size rm opcode rn rd =>
        split at hCls
        · rename_i hv
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq, simdThreeSameTiming] at hTbl
          have hT := hTbl.2.1
          split at hT <;> cases hT
        · cases hCls
      case simdTwoRegMisc q u size opcode rn rd =>
        split at hCls
        · rename_i hv
          rcases simdTwoRegMisc_step_aux (rn := rn) (rd := rd) s₁ hv with ⟨_, _, hex1⟩
          rcases simdTwoRegMisc_step_aux (rn := rn) (rd := rd) s₂ hv with ⟨_, _, hex2⟩
          rw [hex1, hex2]
          exact hFpsrIn
        · cases hCls
      all_goals
        repeat' (first | (simp only [reduceCtorEq] at hCls) | (split at hCls))
        all_goals
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp only [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId] at hTbl
          try (split at hTbl <;> simp at hTbl)
          try simp at hTbl

private theorem arm64RawSimd_fpsr_eq {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) :
    (execInstPure insn s₁).fpsr = (execInstPure insn s₂).fpsr := by
  rcases arm64RawSimd_table_ok insn r inLocs outLocs hCls with ⟨eff, timing, retTys, hTbl, _⟩
  cases timing with
  | varTime => exact arm64RawSimd_fpsr_eq_varTime hCls hTbl hRegs
  | ditSafe => exact arm64RawSimd_fpsr_eq_ditSafe_or_leakInputs hCls hTbl (by decide) hRegs
  | leakInputs => exact arm64RawSimd_fpsr_eq_ditSafe_or_leakInputs hCls hTbl (by decide) hRegs

/-- Every classified `Arm64RawSimd` island advances `pc` by `4`, keeps status `.Running`, and
    preserves memory, TLS, OS state, exclusive-failure schedule, and `PSTATE.DIT` under
    `execInstPure`. -/
public theorem arm64RawSimd_execInstPure_env
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} (s : State)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hRun : s.status = .Running) :
    let s' := execInstPure insn s
    s'.status = .Running ∧
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧
    s'.brkStart = s.brkStart ∧
    s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧
    s'.fs = s.fs ∧
    s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧
    s'.sigAltStack = s.sigAltStack ∧
    s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧
    s'.exclFails = s.exclFails ∧
    s'.dit = s.dit := by
  rcases arm64RawSimd_table_ok insn r inLocs outLocs hCls with ⟨eff, timing, retTys, hTbl, _⟩
  rcases arm64RawSimd_evalPure_props (pc := s.pc) (AtomSep.MachineRegs.ofState s) hCls hTbl with
    ⟨⟨rb', hEval⟩, hDit, _, _, _⟩
  have hS := AtomSep.evalPureInstr?_sound (s := s) rfl hEval
  rw [hS, hDit s]
  simp [AtomSep.MachineRegs.applyToState, CpuState.setDit, CpuState.setPC,
    CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs, CpuState.trace,
    CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending, hRun]

private theorem arm64RawSimdClassify_ne_preserveLow64 {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    SimdRawKey.ofRawId? r ≠ some .preserveLow64 := by
  cases insn <;> simp only [arm64RawSimdClassify] at hCls <;> try simp only [reduceCtorEq] at hCls
  all_goals
    repeat' (first | (simp only [reduceCtorEq] at hCls) | (split at hCls))
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, _, _⟩
      rw [SimdRawKey.ofRawId?_toRawId]
      intro hEq
      cases hEq

private theorem arm64RawSimdRel_eq_eval_of_classify {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc} {ins outs : List Val}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    arm64RawSimdRel r ins outs ↔ arm64RawSimdEval r ins = some outs := by
  have hNe := arm64RawSimdClassify_ne_preserveLow64 hCls
  unfold arm64RawSimdRel
  cases hk : SimdRawKey.ofRawId? r with
  | none => rfl
  | some k =>
      cases k with
      | preserveLow64 => exact absurd hk hNe
      | _ => rfl

/-- Register-bank determinism for classified `Arm64RawSimd` islands: `execInstPure` depends only
    on `AtomSep.MachineRegs.ofState`. -/
public theorem arm64RawSimd_machineRegs_eq
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hRun₁ : s₁.status = .Running) (hRun₂ : s₂.status = .Running)
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) :
    AtomSep.MachineRegs.ofState (execInstPure insn s₁) =
      AtomSep.MachineRegs.ofState (execInstPure insn s₂) := by
  rcases arm64RawSimd_table_ok insn r inLocs outLocs hCls with ⟨eff, timing, retTys, hTbl, _⟩
  rcases arm64RawSimd_step_sound s₁ hRun₁ hCls hTbl with ⟨outs₁, hRel₁, hProj₁, _, _, _, _, _⟩
  rcases arm64RawSimd_step_sound s₂ hRun₂ hCls hTbl with ⟨outs₂, hRel₂, hProj₂, _, _, _, _, _⟩
  have hIns : inLocs.map (Arm64Loc.readLoc s₁) = inLocs.map (Arm64Loc.readLoc s₂) :=
    List.map_congr_left fun l _ => readLoc_eq_of_ofState_eq hRegs l
  rw [hIns] at hRel₁
  have hOuts : outs₁ = outs₂ := by
    rw [arm64RawSimdRel_eq_eval_of_classify hCls] at hRel₁ hRel₂
    rw [hRel₁] at hRel₂
    exact Option.some.inj hRel₂
  subst hOuts
  have hProjOf₁ := congrArg AtomSep.MachineRegs.ofState hProj₁
  have hProjOf₂ := congrArg AtomSep.MachineRegs.ofState hProj₂
  rw [ofState_writeLocs, hRegs, ← ofState_writeLocs] at hProjOf₁
  have hSameNoFpsr :
      { AtomSep.MachineRegs.ofState (execInstPure insn s₁) with fpsr := s₁.fpsr } =
      { AtomSep.MachineRegs.ofState (execInstPure insn s₂) with fpsr := s₂.fpsr } :=
    hProjOf₁.trans hProjOf₂.symm
  have hFpsr := arm64RawSimd_fpsr_eq hCls hRegs
  have hSet := congrArg (fun rb : AtomSep.MachineRegs =>
    { rb with fpsr := (execInstPure insn s₁).fpsr }) hSameNoFpsr
  have hL : { { AtomSep.MachineRegs.ofState (execInstPure insn s₁) with fpsr := s₁.fpsr } with
      fpsr := (execInstPure insn s₁).fpsr } =
      AtomSep.MachineRegs.ofState (execInstPure insn s₁) :=
    machineRegs_with_fpsr_self (AtomSep.MachineRegs.ofState (execInstPure insn s₁))
  have hR : { { AtomSep.MachineRegs.ofState (execInstPure insn s₂) with fpsr := s₂.fpsr } with
      fpsr := (execInstPure insn s₁).fpsr } =
      AtomSep.MachineRegs.ofState (execInstPure insn s₂) := by
    rw [hFpsr]
    exact machineRegs_with_fpsr_self (AtomSep.MachineRegs.ofState (execInstPure insn s₂))
  exact hL.symm.trans (hSet.trans hR)

/-- Architectural effect-trace determinism for classified `Arm64RawSimd` islands: `instEffects`
    depends only on `PSTATE.DIT` and the tracked `Arm64Loc` values. -/
public theorem arm64RawSimd_instEffects_eq
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (_hRun₁ : s₁.status = .Running) (_hRun₂ : s₂.status = .Running)
    (hDit : s₁.dit = s₂.dit)
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) :
    instEffects s₁ (execInstPure insn s₁) insn =
      instEffects s₂ (execInstPure insn s₂) insn := by
  have hVW : vregWords s₁ = vregWords s₂ := funext (vregWords_eq_of_readLoc_eq hLoc)
  have hVR : ∀ v, s₁.vregs.read v = s₂.vregs.read v := fun v => by
    have hv := hLoc (Arm64Loc.ofVReg v)
    simp only [readLoc_ofVReg, CpuState.readVReg128, Val.v128.injEq] at hv
    exact hv
  cases insn <;> simp only [arm64RawSimdClassify] at hCls <;> try simp only [reduceCtorEq] at hCls
  all_goals
    simp only [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, hDit, hVW,
      CpuState.readVReg32, CpuState.readVReg64, CpuState.readVReg128, hVR,
      CpuState.readReg32, readReg64_eq_of_readLoc_eq hLoc]
    try rfl

/-- Sticky `FPSR` independence for classified `Arm64RawSimd` islands: changing `s.fpsr` prior to
    `execInstPure` leaves all non-`fpsr` fields of `AtomSep.MachineRegs.ofState` identical. -/
public theorem arm64RawSimd_execInstPure_setFpsr
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    (s : State) (fpsr : BitVec 32)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs)) :
    AtomSep.MachineRegs.ofState (execInstPure insn { s with fpsr := fpsr }) =
      { AtomSep.MachineRegs.ofState (execInstPure insn s) with
        fpsr := (execInstPure insn { s with fpsr := fpsr }).fpsr } := by
  rcases arm64RawSimd_table_ok insn r inLocs outLocs hCls with ⟨eff, timing, retTys, hTbl, _⟩
  let s0 : State := { s with status := .Running }
  let s1 : State := { s0 with fpsr := fpsr }
  have hOf0 : AtomSep.MachineRegs.ofState (execInstPure insn s) =
      AtomSep.MachineRegs.ofState (execInstPure insn s0) := by
    rcases (arm64RawSimd_evalPure_props (pc := s.pc) (AtomSep.MachineRegs.ofState s) hCls hTbl).1
      with ⟨rb', hEval⟩
    have hS := AtomSep.evalPureInstr?_sound (s := s) rfl hEval
    have hS0 := AtomSep.evalPureInstr?_sound (s := s0) rfl (by exact hEval)
    rw [hS, hS0]
    simp [AtomSep.MachineRegs.ofState_applyToState]
  have hOf1 : AtomSep.MachineRegs.ofState (execInstPure insn { s with fpsr := fpsr }) =
      AtomSep.MachineRegs.ofState (execInstPure insn s1) := by
    rcases (arm64RawSimd_evalPure_props (pc := s.pc)
      (AtomSep.MachineRegs.ofState { s with fpsr := fpsr }) hCls hTbl).1 with ⟨rb', hEval⟩
    have hS := AtomSep.evalPureInstr?_sound (s := { s with fpsr := fpsr }) rfl hEval
    have hS1 := AtomSep.evalPureInstr?_sound (s := s1) rfl (by exact hEval)
    rw [hS, hS1]
    simp [AtomSep.MachineRegs.ofState_applyToState]
  rcases arm64RawSimd_step_sound s0 rfl hCls hTbl with ⟨outs0, hRel0, hProj0, _, _, _, _, _⟩
  rcases arm64RawSimd_step_sound s1 rfl hCls hTbl with ⟨outs1, hRel1, hProj1, _, _, _, _, _⟩
  have hIns : inLocs.map (Arm64Loc.readLoc s1) = inLocs.map (Arm64Loc.readLoc s0) :=
    List.map_congr_left fun l _ => readLoc_setFpsr s0 fpsr l
  rw [hIns] at hRel1
  have hOuts : outs1 = outs0 := by
    rw [arm64RawSimdRel_eq_eval_of_classify hCls] at hRel0 hRel1
    rw [hRel0] at hRel1
    exact (Option.some.inj hRel1).symm
  rw [hOuts] at hProj1
  have hProj1' : { execInstPure insn s1 with pc := s.pc, fpsr := fpsr } =
      { execInstPure insn s0 with pc := s.pc, fpsr := fpsr } := by
    have h1 : { execInstPure insn s1 with pc := s.pc, fpsr := fpsr } =
        Arm64Loc.writeLocs s1 (outLocs.zip outs0) := hProj1
    rw [h1, show s1 = { s0 with fpsr := fpsr } from rfl, writeLocs_setFpsr, ← hProj0]
  have hOfEq := congrArg AtomSep.MachineRegs.ofState hProj1'
  have hSet := congrArg (fun rb : AtomSep.MachineRegs =>
    { rb with fpsr := (execInstPure insn s1).fpsr }) hOfEq
  have hMain : AtomSep.MachineRegs.ofState (execInstPure insn s1) =
      { AtomSep.MachineRegs.ofState (execInstPure insn s0) with
        fpsr := (execInstPure insn s1).fpsr } :=
    (machineRegs_with_fpsr_self (AtomSep.MachineRegs.ofState (execInstPure insn s1))).symm.trans hSet
  rw [hOf1, hOf0, hMain]
  have hFpsrEq : (execInstPure insn { s with fpsr := fpsr }).fpsr = (execInstPure insn s1).fpsr :=
    congrArg AtomSep.MachineRegs.fpsr hOf1
  rw [hFpsrEq]

/-- Every `.leakInputs` classified `Arm64RawSimd` island emits `.nonDit` over the flattened 64-bit
    words of its classified input locations (`[rn, rm, rd]`). -/
public theorem arm64RawSimd_leakInputs_effs
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    {eff : RawEffect} {retTys : List Ty} (s : State)
    (hCls : arm64RawSimdClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawSimdTable r = some (eff, .leakInputs, retTys)) :
    instEffects s (execInstPure insn s) insn =
      [.nonDit ((inLocs.map (Arm64Loc.readLoc s)).flatMap fun
        | .int _ v => [v.zeroExtend 64]
        | .v128 v => [v.truncate 64, (v >>> 64).truncate 64]
        | .bool b => [if b then 1#64 else 0#64])] := by
  rcases arm64RawSimd_leakInputs_opcode5 hCls hTbl with
    ⟨q, size, rm, rn, rd, rfl, hSz, rfl, hDitCov⟩
  simp [instEffects, instEffectsBase, simdThreeSameOpTiming, hSz, hDitCov, nonDitDataVals, vregWords,
    readLoc_ofVReg, CpuState.readVReg128]
  rfl

/-- Characterization of `arm64RawSimdRel` for `DUP Vd.<T>, Rn` (`SimdInsDupKind.dupGpr`). -/
public theorem arm64RawSimdRel_insDup_dupGpr {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupGpr)
    (xn : BitVec 64) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.int .w64 xn] outs ↔
      outs = [.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128)))] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `UMOV Rd, Vn.<T>[idx]` (`SimdInsDupKind.umov`). -/
public theorem arm64RawSimdRel_insDup_umov {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .umov)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.int .w64 (let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64
                         if q then elem else (elem.truncate 32).zeroExtend 64)] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hKind,
    Option.some.injEq, eq_comm]

/-! ## 9. General Parameterized `arm64RawSimdRel` Characterizations -/

/-- General characterization of 2-input `SimdThreeSame` (`!simdThreeSameReadsRd`, `opcode ≠ 5`). -/
public theorem arm64RawSimdRel_threeSame_iff {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    (hValid : simdThreeSameValid q u size opcode = true)
    (hNoRd : simdThreeSameReadsRd u size opcode = false)
    (hNo5 : (opcode == 0b00101#5) = false)
    (vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId [.v128 vn, .v128 vm] outs ↔
      ∃ v : BitVec 128, evalSimdThreeSameVal q u size opcode 0#128 vn vm = some v ∧
        outs = [.v128 v] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid, hNoRd, hNo5,
    ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of 3-input `SimdThreeSame` (`simdThreeSameReadsRd = true`,
    inputs `[vd, vn, vm]`). -/
public theorem arm64RawSimdRel_threeSame_readsRd_iff {q u : Bool} {size : BitVec 2}
    {opcode : BitVec 5}
    (hValid : simdThreeSameValid q u size opcode = true)
    (hRd : simdThreeSameReadsRd u size opcode = true)
    (vd vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size opcode).toRawId
      [.v128 vd, .v128 vn, .v128 vm] outs ↔
      ∃ v : BitVec 128, evalSimdThreeSameVal q u size opcode vd vn vm = some v ∧
        outs = [.v128 v] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid, hRd,
    ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `opcode = 0b00101#5` (`SQSUB`/`UQSUB`) `SimdThreeSame`
    (inputs `[vn, vm, vd]`). -/
public theorem arm64RawSimdRel_threeSame_op5_iff {q u : Bool} {size : BitVec 2}
    (hValid : simdThreeSameValid q u size 0b00101#5 = true)
    (vn vm vd : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.threeSame q u size 0b00101#5).toRawId
      [.v128 vn, .v128 vm, .v128 vd] outs ↔
      ∃ v : BitVec 128, evalSimdThreeSameVal q u size 0b00101#5 0#128 vn vm = some v ∧
        outs = [.v128 v] := by
  have hNoRd : simdThreeSameReadsRd u size 0b00101#5 = false := by
    cases u <;> cases size <;> rfl
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid, hNoRd,
    beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `SimdTwoRegMisc` (`0x400..0x5ff`) for 1-input opcodes (`simdTwoRegMiscReadsRd = false`). -/
public theorem arm64RawSimdRel_twoRegMisc_iff {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    (hValid : simdTwoRegMiscValid q u size opcode = true)
    (vn : BitVec 128) (outs : List Val)
    (hNoRd : simdTwoRegMiscReadsRd q opcode = false := by decide) :
    arm64RawSimdRel (SimdRawKey.twoRegMisc q u size opcode).toRawId [.v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some v ∧
        outs = [.v128 v] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid, hNoRd,
    ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `SimdAcrossLanes` (`0x600..0x7ff`). -/
public theorem arm64RawSimdRel_acrossLanes_iff {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    (hValid : simdAcrossLanesValid q u size opcode = true)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.acrossLanes q u size opcode).toRawId [.v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdAcrossLanesVal q u size opcode vn = some v ∧
        outs = [.v128 v] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid,
    ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of `SimdPermute` (`UZP1/2`, `TRN1/2`, `ZIP1/2`, `0x800..0x83f`). -/
public theorem arm64RawSimdRel_permute_iff {q : Bool} {size : BitVec 2} {opcode : BitVec 3}
    (hValid : simdPermuteValid q size opcode = true)
    (vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.permute q size opcode).toRawId [.v128 vn, .v128 vm] outs ↔
      outs = [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid,
    ↓reduceIte, Option.some.injEq, eq_comm]

/-- General characterization of `SimdExt` (`EXT`, `0x840..0x85f`). -/
public theorem arm64RawSimdRel_ext_iff {q : Bool} {imm4 : BitVec 4}
    (hValid : simdExtValid q imm4 = true)
    (vn vm : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.ext q imm4).toRawId [.v128 vn, .v128 vm] outs ↔
      outs = [.v128 (evalSimdExtVal q imm4 vn vm)] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid,
    ↓reduceIte, Option.some.injEq, eq_comm]

/-- General characterization of scalar `ADDP Dd, Vn.2D` (`0x860`). -/
public theorem arm64RawSimdRel_addpScalar_iff (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel SimdRawKey.addpScalar.toRawId [.v128 vn] outs ↔
      outs = [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `DUP Vd.<T>, Rn` (`SimdInsDupKind.dupGpr`). -/
public theorem arm64RawSimdRel_insDup_dupGpr_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupGpr)
    (xn : BitVec 64) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.int .w64 xn] outs ↔
      outs = [.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128)))] :=
  arm64RawSimdRel_insDup_dupGpr hKind xn outs

/-- Characterization of `arm64RawSimdRel` for `DUP Vd.<T>, Vn.<Ts>[idx]` (`SimdInsDupKind.dupElem`). -/
public theorem arm64RawSimdRel_insDup_dupElem_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupElem)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)))] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `INS Vd.<Ts>[idx], Rn` (`SimdInsDupKind.insGpr`). -/
public theorem arm64RawSimdRel_insDup_insGpr_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .insGpr)
    (vd : BitVec 128) (xn : BitVec 64) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vd, .int .w64 xn] outs ↔
      outs = [.v128 (let esize := simdInsDupEsize imm5
                     let dstIdx := simdInsDupDstIdx imm5
                     let mask : BitVec 128 := (1#128 <<< esize) - 1#128
                     let elem := (xn.zeroExtend 128) &&& mask
                     let clearMask := ~~~(mask <<< (dstIdx * esize))
                     (vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `UMOV Rd, Vn.<T>[idx]` (`SimdInsDupKind.umov`). -/
public theorem arm64RawSimdRel_insDup_umov_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .umov)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.int .w64 (let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64
                         if q then elem else (elem.truncate 32).zeroExtend 64)] :=
  arm64RawSimdRel_insDup_umov hKind vn outs

/-- Characterization of `arm64RawSimdRel` for `SMOV Rd, Vn.<T>[idx]` (`SimdInsDupKind.smov`). -/
public theorem arm64RawSimdRel_insDup_smov_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .smov)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vn] outs ↔
      outs = [.int .w64 (let esize := simdInsDupEsize imm5
                         let elem := (getSimdLane vn esize (simdInsDupDstIdx imm5)).truncate 64
                         let signExt :=
                           if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
                         if q then signExt else (signExt.truncate 32).zeroExtend 64)] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hKind,
    Option.some.injEq, eq_comm]

/-- Characterization of `arm64RawSimdRel` for `INS Vd.<Ts>[dst], Vn.<Ts>[src]` (`SimdInsDupKind.insElem`). -/
public theorem arm64RawSimdRel_insDup_insElem_iff {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .insElem)
    (vd vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.insDup q op imm5 imm4).toRawId [.v128 vd, .v128 vn] outs ↔
      outs = [.v128 (let esize := simdInsDupEsize imm5
                     let dstIdx := simdInsDupDstIdx imm5
                     let mask : BitVec 128 := (1#128 <<< esize) - 1#128
                     let srcIdx : Nat :=
                       if esize == 8 then imm4.toNat
                       else if esize == 16 then imm4.toNat >>> 1
                       else if esize == 32 then imm4.toNat >>> 2
                       else imm4.toNat >>> 3
                     let elem := getSimdLane vn esize srcIdx
                     let clearMask := ~~~(mask <<< (dstIdx * esize))
                     (vd &&& clearMask) ||| (elem <<< (dstIdx * esize)))] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hKind,
    Option.some.injEq, eq_comm]

/-- General characterization of 1-input `SimdImmShift` (`!simdImmShiftReadsRd`, `0x4000..0x7fff`). -/
public theorem arm64RawSimdRel_immShift_iff {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc : BitVec 5}
    (hValid : simdImmShiftValid q op immh opc = true)
    (hNoRd : simdImmShiftReadsRd q op opc = false)
    (vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId [.v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdImmShiftVal q op immh immb opc 0#128 vn = some v ∧
        outs = [.v128 v] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid, hNoRd,
    ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- General characterization of 2-input `SimdImmShift` (`simdImmShiftReadsRd = true`,
    inputs `[vd, vn]`, e.g. `SLI`/`SRI`/`USRA`/`SSRA`). -/
public theorem arm64RawSimdRel_immShift_readsRd_iff {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc : BitVec 5}
    (hValid : simdImmShiftValid q op immh opc = true)
    (hRd : simdImmShiftReadsRd q op opc = true)
    (vd vn : BitVec 128) (outs : List Val) :
    arm64RawSimdRel (SimdRawKey.immShift q op immh immb opc).toRawId [.v128 vd, .v128 vn] outs ↔
      ∃ v : BitVec 128, evalSimdImmShiftVal q op immh immb opc vd vn = some v ∧
        outs = [.v128 v] := by
  simp only [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid, hRd,
    ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩
  · rintro ⟨v, hv, hEq⟩; exact ⟨v, hv, hEq.symm⟩

/-- `LD1R` scalar-to-vector lane replication relation (`0x130..0x137`). -/
public theorem arm64RawSimdRel_simdReplicate (q : Bool) (size : BitVec 2)
    (v : BitVec (simdSizeToW size).bits) :
    arm64RawSimdRel (SimdRawKey.simdReplicate q size).toRawId
      [.int (simdSizeToW size) v] [.v128 (simdReplicateVal q size (v.zeroExtend 128))] := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;>
    (simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdSizeToW,
      wOfNat, simdReplicateVal]; rfl)

/-- Single-lane insert relation (`0xa00..0xa3f`) for `LD1` single-structure lane loads. -/
public theorem arm64RawSimdRel_simdLaneInsert (w : W) (idx : BitVec 4)
    (vt : BitVec 128) (v : BitVec w.bits) :
    arm64RawSimdRel (SimdRawKey.simdLaneInsert w idx).toRawId
      [.v128 vt, .int w v] [.v128 (setSimdLane vt w.bits idx.toNat (v.zeroExtend 128))] := by
  cases w <;> simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, W.bits]

/-- Single-lane extract relation (`0xa40..0xa7f`) for `ST1` single-structure lane stores. -/
public theorem arm64RawSimdRel_simdLaneExtract (w : W) (idx : BitVec 4) (vt : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdLaneExtract w idx).toRawId
      [.v128 vt] [.int w ((getSimdLane vt w.bits idx.toNat).truncate w.bits)] := by
  cases w <;> simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, W.bits]

/-- Multi-structure deinterleave relations (`0xb00..0xb7f`) for `LD2`/`LD3`/`LD4`. -/
public theorem arm64RawSimdRel_simdDeinterleave2 (q : Bool) (size : BitVec 2) (regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 0#2 regIdx = true) (c0 c1 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdDeinterleave q size 0#2 regIdx).toRawId
      [.v128 c0, .v128 c1] [.v128 (simdDeinterleaveReg q size 2 regIdx.toNat c0 c1 0#128 0#128)] := by
  simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid]

public theorem arm64RawSimdRel_simdDeinterleave3 (q : Bool) (size : BitVec 2) (regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 1#2 regIdx = true) (c0 c1 c2 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdDeinterleave q size 1#2 regIdx).toRawId
      [.v128 c0, .v128 c1, .v128 c2]
      [.v128 (simdDeinterleaveReg q size 3 regIdx.toNat c0 c1 c2 0#128)] := by
  simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid]

public theorem arm64RawSimdRel_simdDeinterleave4 (q : Bool) (size : BitVec 2) (regIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 2#2 regIdx = true) (c0 c1 c2 c3 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdDeinterleave q size 2#2 regIdx).toRawId
      [.v128 c0, .v128 c1, .v128 c2, .v128 c3]
      [.v128 (simdDeinterleaveReg q size 4 regIdx.toNat c0 c1 c2 c3)] := by
  simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid]

/-- Multi-structure interleave relations (`0xb80..0xbff`) for `ST2`/`ST3`/`ST4`. -/
public theorem arm64RawSimdRel_simdInterleave2 (q : Bool) (size : BitVec 2) (chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 0#2 chunkIdx = true) (v0 v1 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdInterleave q size 0#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1]
      [.v128 (simdInterleaveChunkVals q size 2 v0 v1 0#128 0#128 chunkIdx.toNat)] := by
  simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid]

public theorem arm64RawSimdRel_simdInterleave3 (q : Bool) (size : BitVec 2) (chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 1#2 chunkIdx = true) (v0 v1 v2 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdInterleave q size 1#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1, .v128 v2]
      [.v128 (simdInterleaveChunkVals q size 3 v0 v1 v2 0#128 chunkIdx.toNat)] := by
  simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid]

public theorem arm64RawSimdRel_simdInterleave4 (q : Bool) (size : BitVec 2) (chunkIdx : BitVec 2)
    (hValid : simdMultiStructValid q size 2#2 chunkIdx = true) (v0 v1 v2 v3 : BitVec 128) :
    arm64RawSimdRel (SimdRawKey.simdInterleave q size 2#2 chunkIdx).toRawId
      [.v128 v0, .v128 v1, .v128 v2, .v128 v3]
      [.v128 (simdInterleaveChunkVals q size 4 v0 v1 v2 v3 chunkIdx.toNat)] := by
  simp [arm64RawSimdRel, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hValid]

end ProofLib.Arm64.V4
