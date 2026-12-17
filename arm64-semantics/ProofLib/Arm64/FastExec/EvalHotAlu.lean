/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State

/-!
# Tier 1 Hot AArch64 Scalar ALU, Branch, & System Partial Evaluator (`ProofLib.Arm64.FastExec.EvalHotAlu`)

- **Layer / Role**: AArch64 fast-execution hot-path evaluator (`ProofLibFastExecArm64`,
  `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Partial Register & Flag Helpers (`getRegTagByWidth`, `setRegByWidthChecked`,
     `setRegByWidthConc`, `applyOptPState`, `isActiveMmapId`, `isActiveRelPtrInBounds`,
     `byteTagIsConcVal`, `regTagBitConc`, `regTagBitRangeConc`, `byteWiseAndMask`, `byteWiseOrr`,
     `byteWiseEor`, `partialShiftTag`, `partialBitfieldTag`)**:
     Width-aware tag projection (collapsing concrete low 32 bits with unknown upper 32 bits to
     `.conc`), `SP`-checked writes, canonicalized `PState` updates, active relocatable-region
     alignment/bounds queries, page-aligned `.relByte` low-12-bit concreteness checks, and
     byte-granular logical/shift/bitfield tag transfers.
  2. **Scalar ALU, Bitfield, Conditional Select, & GPR↔SIMD Move Evaluators**:
     Direct partial evaluators for `ADR`/`ADRP`, `MOVZ`/`MOVN`/`MOVK` (including partially-known
     `MOVK` preserving the untouched 6 bytes), `ADD`/`ADDS`/`SUB`/`SUBS` (immediate, shifted
     register with general byte-aligned `LSL`/`LSR`, extended register — including `.relPtr ± .conc`,
     same-region pointer subtraction/comparison, and pointer-vs-zero comparison), `AND`/`BIC`/`ORR`/
     `ORN`/`EOR`/`EON`/`ANDS`/`BICS` (including tag-preserving `MOV`, low-12-bit `.relPtr`
     masking/OR/XOR, `TST` on `.relPtr`, 32-bit half reassembly, and 32/64-bit byte-wise `.bytes`
     propagation), `UBFM`/`SBFM`/`BFM` (general byte-aligned shifts/extractions/insertions and
     concrete bit-range `UBFX`/`SBFX`/`BFI`/`BFXIL`), `CSEL`/`CSINC`/`CSINV`/`CSNEG`, and `FMOV`
     between GPRs and SIMD registers.
  3. **Control-Flow & System Evaluators + Master Soundness Theorem (`evalHotAluPartial`,
     `evalHotAluPartial_sound`)**:
     Handles `B`, `BL`, `B.cond`, `BR`, `BLR`, `RET`, `CBZ`/`CBNZ` (concrete, 32-bit concrete
     low half, page-aligned `.bytes`, and in-bounds `.relPtr`), `TBZ`/`TBNZ` (concrete, concrete
     byte, and low-12-bit `.relPtr`/`.relByte`), `NOP`, `HINT`, `BARRIER`, `MRS`/`MSR`
     (`TPIDR_EL0`, `NZCV`, `FPCR`, `FPSR`, `DCZID_EL0`, `DIT`), and `MSR DIT, #imm`, proving full
     `Agrees`, `KeepsFrozen`, and non-`SVC` preservation against `Arm64.execInstPure`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec
open AsmCore (PAGE_SIZE MMAP_MIN_ADDR)

/-! ## 1. Width-Aware Register, Flag, & Relocatable-Region Helpers -/

/-- Test whether a register operand denotes `SP` (`Arm64.Reg.sp`). -/
@[expose, inline] def isSpReg : Arm64.Reg → Bool
  | .sp => true
  | _ => false

/-- Branch on `Arm64.Width` without an inline `match` expression. -/
@[expose, inline] def widthCases {α : Type} (v32 v64 : α) : Arm64.Width → α
  | .W32 => v32
  | .W64 => v64

/-- Test whether a 64-bit value is zero at width `w`. -/
@[expose, inline] def isZeroAtWidth : Arm64.Width → BitVec 64 → Bool
  | .W32, v => v.truncate 32 == 0#32
  | .W64, v => v == 0#64

/-- Test whether a 64-bit value is all-ones at width `w`. -/
@[expose, inline] def isAllOnesAtWidth : Arm64.Width → BitVec 64 → Bool
  | .W32, v => v.truncate 32 == 0xffffffff#32
  | .W64, v => v == 0xffffffffffffffff#64

/-- All-ones 64-bit constant at width `w` (zero-extended for `W32`). -/
@[expose, inline] def allOnesAtWidth : Arm64.Width → BitVec 64
  | .W32 => 0xffffffff#64
  | .W64 => 0xffffffffffffffff#64

/-- Width-aware `RegTag` read: `W32` truncates to the low 32 bits (collapsing concrete low 32 bits
    with unknown high 32 bits to `.conc`). -/
@[expose] def getRegTagByWidth (ps : Arm64PartialFastState) :
    Arm64.Width → Arm64.Reg → RegTag
  | .W32, r => (ps.getGprTag r).trunc32
  | .W64, r => ps.getGprTag r

/-- Write a concrete value to `rd` at width `w` (`.conc` tag; valid for `SP` as well). -/
@[expose] def setRegByWidthConc (ps : Arm64PartialFastState) :
    Arm64.Width → Arm64.Reg → BitVec 64 → Arm64PartialFastState
  | .W32, rd, val => ps.setReg64Conc rd ((val.truncate 32).zeroExtend 64)
  | .W64, rd, val => ps.setReg64Conc rd val

/-- Write `(val, tag)` to `rd` at width `w`, returning `none` if `rd = .sp` and the resulting
    tag is not `.conc`. -/
@[expose] def setRegByWidthChecked (ps : Arm64PartialFastState) :
    Arm64.Width → Arm64.Reg → BitVec 64 → RegTag → Option Arm64PartialFastState
  | .W32, rd, val, tag =>
    let t32 := tag.trunc32
    if isSpReg rd && !t32.isConc then none
    else some (ps.setReg64 rd ((val.truncate 32).zeroExtend 64) t32)
  | .W64, rd, val, tag =>
    if isSpReg rd && !tag.isConc then none
    else some (ps.setReg64 rd val tag)

/-- Apply an optional concrete `PState` update, canonicalizing all 4 flag bits to WHNF. -/
@[expose] def applyOptPState (ps : Arm64PartialFastState) :
    Option Arm64.PState → Arm64PartialFastState
  | none => ps
  | some p => ps.setPState (canonPState p)

/-- Update `tpidrEl0` with WHNF forcing. -/
@[expose, inline] def setTpidrEl0 (ps : Arm64PartialFastState) (val : BitVec 64) :
    Arm64PartialFastState :=
  forceBv64 val fun v' => { ps with fs := { ps.fs with tpidrEl0 := v' } }

/-- Test whether `id` refers to an active relocatable `mmap` region in `ps.mmaps`. -/
@[expose] def isActiveMmapId (ps : Arm64PartialFastState) (id : Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (lookupMmapRegion ps.mmaps id) false
    fun r => r.active

/-- Test whether `(id, off)` refers to an in-bounds or one-past-the-end offset (`off ≤ r.len`)
    in an active relocatable `mmap` region (guaranteeing `MMAP_MIN_ADDR ≤ ρ id + off ≤ USER_VA_LIMIT`). -/
@[expose] def isActiveRelPtrInBounds (ps : Arm64PartialFastState) (id : Nat)
    (off : BitVec 64) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (lookupMmapRegion ps.mmaps id) false
    fun r => r.active && decide (off.toNat ≤ r.len)

/-- Test whether `AddSubOp` is a subtraction (`SUB` or `SUBS`). -/
@[expose, inline] def addSubIsSub : Arm64.AddSubOp → Bool
  | .SUB | .SUBS => true
  | .ADD | .ADDS => false

/-- Test whether `AddSubOp` updates `PState` flags (`ADDS` or `SUBS`). -/
@[expose, inline] def addSubSetsFlags : Arm64.AddSubOp → Bool
  | .ADDS | .SUBS => true
  | .ADD | .SUB => false

/-- Test whether `LogicalOp` bitwise-inverts its second operand (`BIC`, `ORN`, `EON`, `BICS`). -/
@[expose, inline] def logicalIsNegY : Arm64.LogicalOp → Bool
  | .BIC | .ORN | .EON | .BICS => true
  | .AND | .ORR | .EOR | .ANDS => false

/-- Test whether `LogicalOp` updates `PState` flags (`ANDS` or `BICS`). -/
@[expose, inline] def logicalSetsFlags : Arm64.LogicalOp → Bool
  | .ANDS | .BICS => true
  | .AND | .BIC | .ORR | .ORN | .EOR | .EON => false

/-- Test whether `LogicalOp` is an AND-family operation (`AND`, `BIC`, `ANDS`, `BICS`). -/
@[expose, inline] def logicalIsAnd : Arm64.LogicalOp → Bool
  | .AND | .BIC | .ANDS | .BICS => true
  | .ORR | .ORN | .EOR | .EON => false

/-- Test whether `LogicalOp` is an OR-family operation (`ORR`, `ORN`). -/
@[expose, inline] def logicalIsOr : Arm64.LogicalOp → Bool
  | .ORR | .ORN => true
  | _ => false

/-- Test whether `LogicalOp` is an XOR-family operation (`EOR`, `EON`). -/
@[expose, inline] def logicalIsXor : Arm64.LogicalOp → Bool
  | .EOR | .EON => true
  | _ => false

/-- Test whether a `CondCode` holds unconditionally (`AL` or `NV`). -/
@[expose, inline] def condIsAlways : Arm64.CondCode → Bool
  | .AL | .NV => true
  | _ => false

/-- Test whether the upper 32 bits (bytes `4..7`) of `t` are concrete. -/
@[expose, inline] def regTagHi32Conc (t : RegTag) : Bool :=
  (t.byteTag 4).isConc && (t.byteTag 5).isConc && (t.byteTag 6).isConc && (t.byteTag 7).isConc

/-- Test whether bytes `0..1` of `t` are concrete. -/
@[expose, inline] def regTagLo16Conc (t : RegTag) : Bool :=
  (t.byteTag 0).isConc && (t.byteTag 1).isConc

/-- Test whether a `ShiftType` is `LSL`. -/
@[expose, inline] def shiftIsLsl : Arm64.ShiftType → Bool
  | .LSL => true
  | _ => false

/-- Test whether a `ShiftType` is `LSR`. -/
@[expose, inline] def shiftIsLsr : Arm64.ShiftType → Bool
  | .LSR => true
  | _ => false

/-- Test whether a `BitfieldOp` is `UBFM`. -/
@[expose, inline] def bitfieldIsUbfm : Arm64.BitfieldOp → Bool
  | .UBFM => true
  | _ => false

/-- Test whether a `BitfieldOp` is `SBFM`. -/
@[expose, inline] def bitfieldIsSbfm : Arm64.BitfieldOp → Bool
  | .SBFM => true
  | _ => false

/-- Test whether a `BitfieldOp` is `BFM`. -/
@[expose, inline] def bitfieldIsBfm : Arm64.BitfieldOp → Bool
  | .BFM => true
  | _ => false

/-- Canonicalize 8 per-byte tags given by `f : Nat → ByteTag` into a compact `RegTag`. -/
@[expose, inline] def regTagOfFn (f : Nat → ByteTag) : RegTag :=
  RegTag.ofByteTag8 ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

/-- True iff byte `t` is guaranteed to hold identical 8-bit shadow and actual values
    (`.conc`, or byte 0 of an active 4096-byte page-aligned relocatable pointer). -/
@[expose] def byteTagIsConcVal (ps : Arm64PartialFastState) : ByteTag → Bool
  | .conc => true
  | .relByte id 0 _ => isActiveMmapId ps id
  | _ => false

/-- True iff all 8 byte tags of `bs` are concrete-valued under `ps`. -/
@[expose, inline] def byteTag8AllConcVal (ps : Arm64PartialFastState) (bs : ByteTag8) : Bool :=
  byteTagIsConcVal ps bs.b0 && byteTagIsConcVal ps bs.b1 &&
  byteTagIsConcVal ps bs.b2 && byteTagIsConcVal ps bs.b3 &&
  byteTagIsConcVal ps bs.b4 && byteTagIsConcVal ps bs.b5 &&
  byteTagIsConcVal ps bs.b6 && byteTagIsConcVal ps bs.b7

/-- Canonicalize `bs` to a compact `RegTag`, collapsing to `.conc` whenever every byte is
    concrete-valued (including active page-aligned `.relByte _ 0 _`). -/
@[expose] def regTagOfByteTag8ConcVal (ps : Arm64PartialFastState) (bs : ByteTag8) : RegTag :=
  if byteTag8AllConcVal ps bs then .conc else RegTag.ofByteTag8 bs

/-- True iff bit `bitInByte` (`< 8`) of a byte tagged `t` is guaranteed equal in shadow and actual
    states (all bits for `.conc` or active `.relByte id 0 _`; low 4 bits for active
    `.relByte id 1 _`). -/
@[expose] def byteTagBitConc (ps : Arm64PartialFastState) (bitInByte : Nat) : ByteTag → Bool
  | .conc => true
  | .unknown => false
  | .relByte id 0 _ => isActiveMmapId ps id
  | .relByte id 1 _ => decide (bitInByte < 4) && isActiveMmapId ps id
  | .relByte _ _ _ => false

/-- True iff bit `k` of a register with tag `t` is guaranteed equal in shadow and actual states
    (including out-of-range `64 ≤ k`, concrete bytes, and the low 12 bits of active page-aligned
    `.relPtr` / `.relByte` values). -/
@[expose] def regTagBitConc (ps : Arm64PartialFastState) (t : RegTag) (k : Nat) : Bool :=
  if decide (64 ≤ k) then true
  else
    RegTag.casesOn (motive := fun _ => Bool) t
      true
      false
      (fun id _ => decide (k < 12) && isActiveMmapId ps id)
      (fun _ _ => false)
      (fun bt => byteTagBitConc ps (k % 8) (bt.get (k / 8)))

/-- True iff every bit `k ∈ [lo, lo + len)` of a register with tag `t` is guaranteed equal in
    shadow and actual states. -/
@[expose] def regTagBitRangeConc (ps : Arm64PartialFastState) (t : RegTag) (lo : Nat) :
    Nat → Bool
  | 0 => true
  | len + 1 => regTagBitConc ps t lo && regTagBitRangeConc ps t (lo + 1) len

/-- Single-byte transfer for bitwise `NOT`: concrete-valued bytes remain `.conc`; all other bytes
    become `.unknown`. -/
@[expose, inline] def byteNotTag (ps : Arm64PartialFastState) (t : ByteTag) : ByteTag :=
  if byteTagIsConcVal ps t then .conc else .unknown

/-- Compute byte-wise `NOT` tag of `bs` (at width 64). -/
@[expose] def byteWiseNot (ps : Arm64PartialFastState) (bs : ByteTag8) : ByteTag8 :=
  ⟨byteNotTag ps bs.b0, byteNotTag ps bs.b1, byteNotTag ps bs.b2, byteNotTag ps bs.b3,
   byteNotTag ps bs.b4, byteNotTag ps bs.b5, byteNotTag ps bs.b6, byteNotTag ps bs.b7⟩

/-- Single-byte transfer for bitwise `AND` of tagged byte `t` against concrete mask byte `mj`. -/
@[expose] def byteAndMaskTag (ps : Arm64PartialFastState) (mj : BitVec 8) (t : ByteTag) :
    ByteTag :=
  if mj == 0#8 then .conc
  else if mj == 0xff#8 then t
  else
    ByteTag.casesOn (motive := fun _ => ByteTag) t
      .conc
      .unknown
      (fun id idx _ =>
        if idx == 0 then
          if isActiveMmapId ps id then .conc else .unknown
        else if idx == 1 && (mj &&& 0xf0#8) == 0#8 then
          if isActiveMmapId ps id then .conc else .unknown
        else .unknown)

/-- Compute byte-wise `AND` tag of `bs` against concrete 64-bit `mask` (at width 64). -/
@[expose] def byteWiseAndMask (ps : Arm64PartialFastState) (bs : ByteTag8) (mask : BitVec 64) :
    ByteTag8 :=
  ⟨byteAndMaskTag ps (mask.extractLsb' 0 8) bs.b0,
   byteAndMaskTag ps (mask.extractLsb' 8 8) bs.b1,
   byteAndMaskTag ps (mask.extractLsb' 16 8) bs.b2,
   byteAndMaskTag ps (mask.extractLsb' 24 8) bs.b3,
   byteAndMaskTag ps (mask.extractLsb' 32 8) bs.b4,
   byteAndMaskTag ps (mask.extractLsb' 40 8) bs.b5,
   byteAndMaskTag ps (mask.extractLsb' 48 8) bs.b6,
   byteAndMaskTag ps (mask.extractLsb' 56 8) bs.b7⟩

/-- Single-byte transfer for bitwise `AND` of `(t1, b1)` and `(t2, b2)`. -/
@[expose] def byteAndTag (ps : Arm64PartialFastState) (b1 b2 : BitVec 8)
    (t1 t2 : ByteTag) : ByteTag :=
  if byteTagIsConcVal ps t2 then byteAndMaskTag ps b2 t1
  else if byteTagIsConcVal ps t1 then byteAndMaskTag ps b1 t2
  else .unknown

/-- Compute byte-wise `AND` tag of `(bs1, v1)` and `(bs2, v2)` (at width 64). -/
@[expose] def byteWiseAnd (ps : Arm64PartialFastState) (bs1 : ByteTag8) (v1 : BitVec 64)
    (bs2 : ByteTag8) (v2 : BitVec 64) : ByteTag8 :=
  ⟨byteAndTag ps (v1.extractLsb' 0 8) (v2.extractLsb' 0 8) bs1.b0 bs2.b0,
   byteAndTag ps (v1.extractLsb' 8 8) (v2.extractLsb' 8 8) bs1.b1 bs2.b1,
   byteAndTag ps (v1.extractLsb' 16 8) (v2.extractLsb' 16 8) bs1.b2 bs2.b2,
   byteAndTag ps (v1.extractLsb' 24 8) (v2.extractLsb' 24 8) bs1.b3 bs2.b3,
   byteAndTag ps (v1.extractLsb' 32 8) (v2.extractLsb' 32 8) bs1.b4 bs2.b4,
   byteAndTag ps (v1.extractLsb' 40 8) (v2.extractLsb' 40 8) bs1.b5 bs2.b5,
   byteAndTag ps (v1.extractLsb' 48 8) (v2.extractLsb' 48 8) bs1.b6 bs2.b6,
   byteAndTag ps (v1.extractLsb' 56 8) (v2.extractLsb' 56 8) bs1.b7 bs2.b7⟩

/-- Single-byte transfer for bitwise `ORR` of `(t1, b1)` and `(t2, b2)`. -/
@[expose] def byteOrrTag (ps : Arm64PartialFastState) (b1 b2 : BitVec 8)
    (t1 t2 : ByteTag) : ByteTag :=
  let c1 := byteTagIsConcVal ps t1
  if c1 && b1 == 0#8 then t2
  else
    let c2 := byteTagIsConcVal ps t2
    if c2 && b2 == 0#8 then t1
    else if (c1 && b1 == 0xff#8) || (c2 && b2 == 0xff#8) then .conc
    else if c1 && c2 then .conc
    else .unknown

/-- Compute byte-wise `ORR` tag of `(bs1, v1)` and `(bs2, v2)` (at width 64). -/
@[expose] def byteWiseOrr (ps : Arm64PartialFastState) (bs1 : ByteTag8) (v1 : BitVec 64)
    (bs2 : ByteTag8) (v2 : BitVec 64) : ByteTag8 :=
  ⟨byteOrrTag ps (v1.extractLsb' 0 8) (v2.extractLsb' 0 8) bs1.b0 bs2.b0,
   byteOrrTag ps (v1.extractLsb' 8 8) (v2.extractLsb' 8 8) bs1.b1 bs2.b1,
   byteOrrTag ps (v1.extractLsb' 16 8) (v2.extractLsb' 16 8) bs1.b2 bs2.b2,
   byteOrrTag ps (v1.extractLsb' 24 8) (v2.extractLsb' 24 8) bs1.b3 bs2.b3,
   byteOrrTag ps (v1.extractLsb' 32 8) (v2.extractLsb' 32 8) bs1.b4 bs2.b4,
   byteOrrTag ps (v1.extractLsb' 40 8) (v2.extractLsb' 40 8) bs1.b5 bs2.b5,
   byteOrrTag ps (v1.extractLsb' 48 8) (v2.extractLsb' 48 8) bs1.b6 bs2.b6,
   byteOrrTag ps (v1.extractLsb' 56 8) (v2.extractLsb' 56 8) bs1.b7 bs2.b7⟩

/-- Single-byte transfer for bitwise `EOR` of `(t1, b1)` and `(t2, b2)`. -/
@[expose] def byteEorTag (ps : Arm64PartialFastState) (b1 b2 : BitVec 8)
    (t1 t2 : ByteTag) : ByteTag :=
  let c1 := byteTagIsConcVal ps t1
  if c1 && b1 == 0#8 then t2
  else
    let c2 := byteTagIsConcVal ps t2
    if c2 && b2 == 0#8 then t1
    else if c1 && c2 then .conc
    else .unknown

/-- Compute byte-wise `EOR` tag of `(bs1, v1)` and `(bs2, v2)` (at width 64). -/
@[expose] def byteWiseEor (ps : Arm64PartialFastState) (bs1 : ByteTag8) (v1 : BitVec 64)
    (bs2 : ByteTag8) (v2 : BitVec 64) : ByteTag8 :=
  ⟨byteEorTag ps (v1.extractLsb' 0 8) (v2.extractLsb' 0 8) bs1.b0 bs2.b0,
   byteEorTag ps (v1.extractLsb' 8 8) (v2.extractLsb' 8 8) bs1.b1 bs2.b1,
   byteEorTag ps (v1.extractLsb' 16 8) (v2.extractLsb' 16 8) bs1.b2 bs2.b2,
   byteEorTag ps (v1.extractLsb' 24 8) (v2.extractLsb' 24 8) bs1.b3 bs2.b3,
   byteEorTag ps (v1.extractLsb' 32 8) (v2.extractLsb' 32 8) bs1.b4 bs2.b4,
   byteEorTag ps (v1.extractLsb' 40 8) (v2.extractLsb' 40 8) bs1.b5 bs2.b5,
   byteEorTag ps (v1.extractLsb' 48 8) (v2.extractLsb' 48 8) bs1.b6 bs2.b6,
   byteEorTag ps (v1.extractLsb' 56 8) (v2.extractLsb' 56 8) bs1.b7 bs2.b7⟩

/-! ## 2. Per-Instruction Partial Evaluators -/

/-! ### 2.1 PC-Relative & Move Wide -/

/-- Partial evaluator for `ADR` / `ADRP` (always concrete). -/
@[expose] def evalAdrPartial (ps : Arm64PartialFastState) (page : Bool)
    (rd : Arm64.Reg) (offset : BitVec 64) : Option Arm64PartialFastState :=
  let base := if page then ps.fs.pc &&& 0xfffffffffffff000#64 else ps.fs.pc
  forceBv64 (base + offset) fun res =>
    some (ps.setReg64Conc rd res).advancePc

/-- Partial evaluator for `MOVZ` / `MOVN` / `MOVK`, preserving untouched byte tags when executing
    `MOVK` on a partially-known destination register. -/
@[expose] def evalMoveWidePartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (rd : Arm64.Reg) (imm16 : BitVec 16) (hw : Nat) :
    Arm64.MoveWideOp → Option Arm64PartialFastState
  | .MOVZ =>
    let shifted : BitVec 64 := (imm16.zeroExtend 64) <<< hw
    forceBv64 shifted fun res => some (setRegByWidthConc ps w rd res).advancePc
  | .MOVN =>
    let shifted : BitVec 64 := (imm16.zeroExtend 64) <<< hw
    forceBv64 (~~~shifted) fun res => some (setRegByWidthConc ps w rd res).advancePc
  | .MOVK =>
    let shifted : BitVec 64 := (imm16.zeroExtend 64) <<< hw
    let tn := getRegTagByWidth ps w rd
    if tn.isConc then
      let old := ps.fs.readReg w rd
      let clearMask := ~~~(0xffff#64 <<< hw)
      forceBv64 ((old &&& clearMask) ||| shifted) fun res =>
        some (setRegByWidthConc ps w rd res).advancePc
    else if hw == 0 || hw == 16 || hw == 32 || hw == 48 then
      let old := ps.fs.readReg w rd
      let clearMask := ~~~(0xffff#64 <<< hw)
      let bs := tn.toByteTag8
      let byteIdx := hw / 8
      let tag' := regTagOfFn fun i =>
        if i == byteIdx || i == byteIdx + 1 then .conc else bs.get i
      forceBv64 ((old &&& clearMask) ||| shifted) fun res =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (setRegByWidthChecked ps w rd res tag') none fun ps1 =>
            some ps1.advancePc
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (setRegByWidthChecked ps w rd 0#64 .unknown) none fun ps1 =>
          some ps1.advancePc

/-! ### 2.2 Add / Subtract (`ADD`, `ADDS`, `SUB`, `SUBS`) -/

/-- 64-bit relocatable-pointer branch of `SUB`/`SUBS`, covering `NEG`/`CMP` against zero,
    `relPtr - conc`, same-region `relPtr - relPtr`, `negRelPtr - conc`, and same-region
    `negRelPtr - negRelPtr`. -/
@[expose] def evalAddSubRelPtr64Sub (ps : Arm64PartialFastState) (op : Arm64.AddSubOp)
    (rd : Arm64.Reg) (x : BitVec 64) (tx : RegTag) (y : BitVec 64) (ty : RegTag) :
    Option Arm64PartialFastState :=
  RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) tx
    -- tx = .conc
    (if x == 0#64 then
       RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
         none none
         -- 0 - relPtr id off => negRelPtr id (-off)
         (fun id off =>
           forceBv64 (0#64 - y) fun res =>
             forceBv64 (-off) fun off' =>
               Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                 (setRegByWidthChecked ps .W64 rd res (.negRelPtr id off')) none fun ps1 =>
                   let ps2 :=
                     if addSubSetsFlags op then
                       if isActiveRelPtrInBounds ps id off then
                         ps1.setPState ⟨true, false, false, false⟩
                       else ps1.poisonPState
                     else ps1
                   some ps2.advancePc)
         -- 0 - negRelPtr id off => relPtr id (-off)
         (fun id off =>
           forceBv64 (0#64 - y) fun res =>
             forceBv64 (-off) fun off' =>
               Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                 (setRegByWidthChecked ps .W64 rd res (.relPtr id off')) none fun ps1 =>
                   let ps2 := if addSubSetsFlags op then ps1.poisonPState else ps1
                   some ps2.advancePc)
         (fun _ => none)
     else none)
    -- tx = .unknown
    none
    -- tx = .relPtr id1 off1
    (fun id1 off1 =>
      RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
        -- ty = .conc: relPtr - conc
        (forceBv64 (x - y) fun res =>
          forceBv64 (off1 - y) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.relPtr id1 off')) none fun ps1 =>
                let ps2 :=
                  if addSubSetsFlags op then
                    if decide (y.toNat < MMAP_MIN_ADDR) && isActiveRelPtrInBounds ps id1 off1 then
                      ps1.setPState ⟨false, false, true, false⟩
                    else ps1.poisonPState
                  else ps1
                some ps2.advancePc)
        -- ty = .unknown
        none
        -- ty = .relPtr id2 off2
        (fun id2 off2 =>
          if id1 == id2 then
            forceBv64 (off1 - off2) fun diff =>
              let ps1 := setRegByWidthConc ps .W64 rd diff
              let ps2 :=
                if addSubSetsFlags op then
                  if isActiveRelPtrInBounds ps id1 off1 && isActiveRelPtrInBounds ps id1 off2 then
                    let flags := (Arm64.AddWithCarry64 off1 (~~~off2) true).2
                    ps1.setPState (canonPState flags)
                  else ps1.poisonPState
                else ps1
              some ps2.advancePc
          else none)
        -- ty = .negRelPtr
        (fun _ _ => none)
        -- ty = .bytes
        (fun _ => none))
    -- tx = .negRelPtr id1 off1
    (fun id1 off1 =>
      RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
        -- ty = .conc: negRelPtr - conc
        (forceBv64 (x - y) fun res =>
          forceBv64 (off1 - y) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.negRelPtr id1 off')) none fun ps1 =>
                let ps2 := if addSubSetsFlags op then ps1.poisonPState else ps1
                some ps2.advancePc)
        -- ty = .unknown
        none
        -- ty = .relPtr
        (fun _ _ => none)
        -- ty = .negRelPtr id2 off2: (off1 - ρ id) - (off2 - ρ id) = off1 - off2
        (fun id2 off2 =>
          if id1 == id2 then
            forceBv64 (off1 - off2) fun diff =>
              let ps1 := setRegByWidthConc ps .W64 rd diff
              let ps2 := if addSubSetsFlags op then ps1.poisonPState else ps1
              some ps2.advancePc
          else none)
        -- ty = .bytes
        (fun _ => none))
    -- tx = .bytes
    (fun _ => none)

/-- 64-bit relocatable-pointer branch of `ADD`/`ADDS`, covering `relPtr + conc` (with exact
    `ADDS`/`CMN` flags for small immediates), `negRelPtr + conc`, and same-region
    `negRelPtr + relPtr` cancellation to `.conc`. -/
@[expose] def evalAddSubRelPtr64Add (ps : Arm64PartialFastState) (op : Arm64.AddSubOp)
    (rd : Arm64.Reg) (x : BitVec 64) (tx : RegTag) (y : BitVec 64) (ty : RegTag) :
    Option Arm64PartialFastState :=
  RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) tx
    -- tx = .conc
    (RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
      none none
      -- conc + relPtr id off
      (fun id off =>
        forceBv64 (x + y) fun res =>
          forceBv64 (off + x) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.relPtr id off')) none fun ps1 =>
                let ps2 :=
                  if addSubSetsFlags op then
                    if decide (x.toNat < 2 ^ 63 - Arm64.USER_VA_LIMIT) &&
                        isActiveRelPtrInBounds ps id off then
                      ps1.setPState ⟨false, false, false, false⟩
                    else ps1.poisonPState
                  else ps1
                some ps2.advancePc)
      -- conc + negRelPtr id off
      (fun id off =>
        forceBv64 (x + y) fun res =>
          forceBv64 (off + x) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.negRelPtr id off')) none fun ps1 =>
                let ps2 := if addSubSetsFlags op then ps1.poisonPState else ps1
                some ps2.advancePc)
      (fun _ => none))
    -- tx = .unknown
    none
    -- tx = .relPtr id1 off1
    (fun id1 off1 =>
      RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
        -- relPtr + conc
        (forceBv64 (x + y) fun res =>
          forceBv64 (off1 + y) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.relPtr id1 off')) none fun ps1 =>
                let ps2 :=
                  if addSubSetsFlags op then
                    if decide (y.toNat < 2 ^ 63 - Arm64.USER_VA_LIMIT) &&
                        isActiveRelPtrInBounds ps id1 off1 then
                      ps1.setPState ⟨false, false, false, false⟩
                    else ps1.poisonPState
                  else ps1
                some ps2.advancePc)
        -- unknown
        none
        -- relPtr + relPtr
        (fun _ _ => none)
        -- relPtr id1 off1 + negRelPtr id2 off2 => conc (off1 + off2)
        (fun id2 off2 =>
          if id1 == id2 then
            forceBv64 (off1 + off2) fun sum =>
              let ps1 := setRegByWidthConc ps .W64 rd sum
              let ps2 :=
                if addSubSetsFlags op then
                  if isActiveRelPtrInBounds ps id1 off1 &&
                      decide (2 ^ 63 + Arm64.USER_VA_LIMIT ≤ off2.toNat) then
                    let flags := (Arm64.AddWithCarry64 off2 off1 false).2
                    ps1.setPState (canonPState flags)
                  else if isActiveRelPtrInBounds ps id1 off1 && off2 == 0#64 then
                    ps1.setPState (canonPState ⟨false, off1 == 0#64, true, false⟩)
                  else ps1.poisonPState
                else ps1
              some ps2.advancePc
          else none)
        -- bytes
        (fun _ => none))
    -- tx = .negRelPtr id1 off1
    (fun id1 off1 =>
      RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
        -- negRelPtr + conc
        (forceBv64 (x + y) fun res =>
          forceBv64 (off1 + y) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.negRelPtr id1 off')) none fun ps1 =>
                let ps2 := if addSubSetsFlags op then ps1.poisonPState else ps1
                some ps2.advancePc)
        -- unknown
        none
        -- negRelPtr id1 off1 + relPtr id2 off2 => conc (off1 + off2)
        (fun id2 off2 =>
          if id1 == id2 then
            forceBv64 (off1 + off2) fun sum =>
              let ps1 := setRegByWidthConc ps .W64 rd sum
              let ps2 :=
                if addSubSetsFlags op then
                  if isActiveRelPtrInBounds ps id1 off2 &&
                      decide (2 ^ 63 + Arm64.USER_VA_LIMIT ≤ off1.toNat) then
                    let flags := (Arm64.AddWithCarry64 off1 off2 false).2
                    ps1.setPState (canonPState flags)
                  else if isActiveRelPtrInBounds ps id1 off2 && off1 == 0#64 then
                    ps1.setPState (canonPState ⟨false, off2 == 0#64, true, false⟩)
                  else ps1.poisonPState
                else ps1
              some ps2.advancePc
          else none)
        -- negRelPtr + negRelPtr
        (fun _ _ => none)
        -- bytes
        (fun _ => none))
    -- tx = .bytes
    (fun _ => none)

/-- 64-bit relocatable-pointer branch of `ADD`/`ADDS`/`SUB`/`SUBS`, returning `none` when no
    relocatable-pointer rule applies. -/
@[expose] def evalAddSubRelPtr64 (ps : Arm64PartialFastState) (op : Arm64.AddSubOp)
    (rd : Arm64.Reg) (x : BitVec 64) (tx : RegTag) (y : BitVec 64) (ty : RegTag) :
    Option Arm64PartialFastState :=
  if addSubIsSub op then
    evalAddSubRelPtr64Sub ps op rd x tx y ty
  else
    evalAddSubRelPtr64Add ps op rd x tx y ty

/-- Shared partial evaluator for `ADD`/`ADDS`/`SUB`/`SUBS` given width-normalized operands
    `(x, tx)` and `(y, ty)`. -/
@[expose] def evalAddSubCore (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.AddSubOp) (rd : Arm64.Reg)
    (x : BitVec 64) (tx : RegTag) (y : BitVec 64) (ty : RegTag)
    (sameSrc : Bool) : Option Arm64PartialFastState :=
  if tx.isConc && ty.isConc then
    let r := Arm64.evalAddSub w op x y none
    forceBv64 r.1 fun res =>
      let ps1 := setRegByWidthConc ps w rd res
      let ps2 := applyOptPState ps1 r.2
      some ps2.advancePc
  else if sameSrc && addSubIsSub op then
    let ps1 := setRegByWidthConc ps w rd 0#64
    let ps2 :=
      if addSubSetsFlags op then ps1.setPState ⟨false, true, true, false⟩ else ps1
    some ps2.advancePc
  else if !addSubSetsFlags op && ty.isConc && isZeroAtWidth w y then
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd x tx) none fun ps1 => some ps1.advancePc
  else if !addSubSetsFlags op && !addSubIsSub op && tx.isConc && isZeroAtWidth w x then
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd y ty) none fun ps1 => some ps1.advancePc
  else
    let relRes : Option Arm64PartialFastState :=
      widthCases none (evalAddSubRelPtr64 ps op rd x tx y ty) w
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState) relRes
      (Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (setRegByWidthChecked ps w rd 0#64 .unknown) none fun ps1 =>
          let ps2 := if addSubSetsFlags op then ps1.poisonPState else ps1
          some ps2.advancePc)
      some

/-- Compute the `RegTag` of `Arm64.shiftVal w rm shift amount` when `rm` has tag `t`, handling
    concrete operands, zero shifts, and any byte-aligned `LSL`/`LSR` (`#8, #16, #24, #32, #40,
    #48, #56`). -/
@[expose] def partialShiftTag (w : Arm64.Width) (t : RegTag) (shift : Arm64.ShiftType)
    (amount : Nat) : Option RegTag :=
  let nBits := widthCases 32 64 w
  let nBytes := widthCases 4 8 w
  let amt := amount % nBits
  if t.isConc then
    some .conc
  else if amt == 0 then
    some (widthCases t.trunc32 t w)
  else if shiftIsLsl shift && amt % 8 == 0 then
    let shB := amt / 8
    some (regTagOfFn fun j =>
      if decide (shB ≤ j) && decide (j < nBytes) then t.byteTag (j - shB) else .conc)
  else if shiftIsLsr shift && amt % 8 == 0 then
    let shB := amt / 8
    some (regTagOfFn fun j =>
      if decide (j + shB < nBytes) then t.byteTag (j + shB) else .conc)
  else
    none

/-- Evaluate a shifted register operand `(y, ty)` for `addSubShift` / `logicalShift`. -/
@[expose] def evalShiftOperand (w : Arm64.Width) (val : BitVec 64) (t : RegTag)
    (shift : Arm64.ShiftType) (amount : Nat) : BitVec 64 × RegTag :=
  Option.casesOn (motive := fun _ => BitVec 64 × RegTag)
    (partialShiftTag w t shift amount)
    (0#64, .unknown)
    (fun tag' => (Arm64.shiftVal w val shift amount, tag'))

/-- Test whether the bits of `rm` read by `extendVal w _ ext amount` are concrete under tag `t`. -/
@[expose] def extendOperandConcrete (w : Arm64.Width) (t : RegTag) : Arm64.ExtendType → Bool
  | .UXTB | .SXTB => (t.byteTag 0).isConc
  | .UXTH | .SXTH => regTagLo16Conc t
  | .UXTW | .SXTW => t.trunc32.isConc
  | .UXTX | .SXTX =>
    widthCases t.trunc32.isConc t.isConc w

/-- Evaluate an extended register operand `(y, ty)` for `addSubExt`. -/
@[expose] def evalExtendOperand (w : Arm64.Width) (val : BitVec 64) (t : RegTag)
    (ext : Arm64.ExtendType) (amount : Nat) : BitVec 64 × RegTag :=
  if extendOperandConcrete w t ext then
    (Arm64.extendVal w val ext amount, .conc)
  else if amount == 0 then
    widthCases
      (if ext == .UXTW || ext == .UXTX || ext == .SXTX then
         ((val.truncate 32).zeroExtend 64, t.trunc32)
       else (0#64, .unknown))
      (if ext == .UXTX || ext == .SXTX then (val, t)
       else if ext == .UXTW then ((val.truncate 32).zeroExtend 64, t.trunc32)
       else (0#64, .unknown)) w
  else
    (0#64, .unknown)

/-- Partial evaluator for `ADD`/`ADDS`/`SUB`/`SUBS` (immediate). -/
@[expose] def evalAddSubImmPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.AddSubOp) (rd rn : Arm64.Reg) (imm12 : BitVec 12) (shift12 : Bool) :
    Option Arm64PartialFastState :=
  let x := ps.fs.readReg w rn
  let tx := getRegTagByWidth ps w rn
  let imm : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
  evalAddSubCore ps w op rd x tx imm .conc false

/-- Partial evaluator for `ADD`/`ADDS`/`SUB`/`SUBS` (shifted register). -/
@[expose] def evalAddSubShiftPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.AddSubOp) (rd rn rm : Arm64.Reg) (shift : Arm64.ShiftType) (amount : Nat) :
    Option Arm64PartialFastState :=
  let x := ps.fs.readReg w rn
  let tx := getRegTagByWidth ps w rn
  let rmVal := ps.fs.readReg w rm
  let tm := getRegTagByWidth ps w rm
  let yPair := evalShiftOperand w rmVal tm shift amount
  let sameSrc := rn == rm && shift == Arm64.ShiftType.LSL && amount == 0
  evalAddSubCore ps w op rd x tx yPair.1 yPair.2 sameSrc

/-- Partial evaluator for `ADD`/`ADDS`/`SUB`/`SUBS` (extended register). -/
@[expose] def evalAddSubExtPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.AddSubOp) (rd rn rm : Arm64.Reg) (ext : Arm64.ExtendType) (amount : Nat) :
    Option Arm64PartialFastState :=
  let x := ps.fs.readReg w rn
  let tx := getRegTagByWidth ps w rn
  let rmVal := ps.fs.readReg64 rm
  let tm := ps.getGprTag rm
  let yPair := evalExtendOperand w rmVal tm ext amount
  let sameSrc :=
    rn == rm && amount == 0 &&
      (ext == .UXTX || ext == .SXTX ||
        (widthCases (ext == .UXTW) false w))
  evalAddSubCore ps w op rd x tx yPair.1 yPair.2 sameSrc

/-! ### 2.3 Logical Operations (`AND`, `BIC`, `ORR`, `ORN`, `EOR`, `EON`, `ANDS`, `BICS`) -/

/-- Apply a 64-bit relocatable-pointer logical operation with concrete right-hand effective mask
    `mask` (already negated for `BIC`/`ORN`/`EON`/`BICS`), returning `none` if inapplicable. -/
@[expose] def evalLogicalRelPtrMask64 (ps : Arm64PartialFastState) (op : Arm64.LogicalOp)
    (rd : Arm64.Reg) (x : BitVec 64) (id : Nat) (off : BitVec 64) (mask : BitVec 64) :
    Option Arm64PartialFastState :=
  if !isActiveMmapId ps id then none
  else if logicalIsAnd op then
    let tag' := (RegTag.relPtr id off).andImm mask
    if tag'.isUnknown then none
    else
      forceBv64 (x &&& mask) fun res =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (setRegByWidthChecked ps .W64 rd res tag') none fun ps1 =>
            let ps2 :=
              if logicalSetsFlags op then
                if tag'.isConc then
                  ps1.setPState (canonPState { n := res.msb, z := res == 0#64, c := false, v := false })
                else if isActiveRelPtrInBounds ps id off then
                  ps1.setPState ⟨false, false, false, false⟩
                else
                  ps1.poisonPState
              else ps1
            some ps2.advancePc
  else if logicalIsOr op then
    let tag' := (RegTag.relPtr id off).orLow12 mask
    if tag'.isUnknown then none
    else
      forceBv64 (x ||| mask) fun res =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (setRegByWidthChecked ps .W64 rd res tag') none fun ps1 =>
            some ps1.advancePc
  else
    let tag' := (RegTag.relPtr id off).xorLow12 mask
    if tag'.isUnknown then none
    else
      forceBv64 (x ^^^ mask) fun res =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (setRegByWidthChecked ps .W64 rd res tag') none fun ps1 =>
            some ps1.advancePc

/-- 64-bit relocatable-pointer branch of `evalLogicalCore`, covering low-12-bit masks on
    `.relPtr` as well as `MVN` (`ORN rd, xzr, rm`) converting `.relPtr` ↔ `.negRelPtr`. -/
@[expose] def evalLogicalRelPtr64 (ps : Arm64PartialFastState) (op : Arm64.LogicalOp)
    (rd : Arm64.Reg) (x : BitVec 64) (tx : RegTag) (y : BitVec 64) (ty : RegTag) :
    Option Arm64PartialFastState :=
  if ty.isConc then
    let mask := if logicalIsNegY op then ~~~y else y
    RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) tx
      none none
      (fun id off => evalLogicalRelPtrMask64 ps op rd x id off mask)
      (fun _ _ => none)
      (fun _ => none)
  else if tx.isConc && !logicalIsNegY op then
    RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
      none none
      (fun id off => evalLogicalRelPtrMask64 ps op rd y id off x)
      (fun _ _ => none)
      (fun _ => none)
  else if op == .ORN && tx.isConc && x == 0#64 then
    RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) ty
      none none
      (fun id off =>
        forceBv64 (~~~y) fun res =>
          forceBv64 (~~~off) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.negRelPtr id off')) none fun ps1 =>
                some ps1.advancePc)
      (fun id off =>
        forceBv64 (~~~y) fun res =>
          forceBv64 (~~~off) fun off' =>
            Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
              (setRegByWidthChecked ps .W64 rd res (.relPtr id off')) none fun ps1 =>
                some ps1.advancePc)
      (fun _ => none)
  else none

/-- Byte-wise partial evaluator for 32-bit and 64-bit logical operations
    (`AND`/`BIC`/`ORR`/`ORN`/`EOR`/`EON`/`ANDS`/`BICS`), propagating per-byte `.bytes`/`.relByte`
    provenance and setting concrete `PState` flags when `ANDS`/`BICS` collapses to `.conc`. -/
@[expose] def evalLogicalByteWise (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.LogicalOp) (rd : Arm64.Reg)
    (x : BitVec 64) (tx : RegTag) (y : BitVec 64) (ty : RegTag) :
    Option Arm64PartialFastState :=
  let xW := widthCases ((x.truncate 32).zeroExtend 64) x w
  let yRaw := if logicalIsNegY op then ~~~y else y
  let yEff := widthCases ((yRaw.truncate 32).zeroExtend 64) yRaw w
  let txW := widthCases tx.trunc32 tx w
  let tyW := widthCases ty.trunc32 ty w
  let bs1 := txW.toByteTag8
  let bs2 :=
    if logicalIsNegY op then
      if tyW.isConc then ByteTag8.conc
      else widthCases (byteWiseNot ps tyW.toByteTag8).trunc32 (byteWiseNot ps tyW.toByteTag8) w
    else tyW.toByteTag8
  let res : BitVec 64 :=
    if logicalIsAnd op then xW &&& yEff
    else if logicalIsOr op then xW ||| yEff
    else xW ^^^ yEff
  let bsOut : ByteTag8 :=
    if logicalIsAnd op then
      if tyW.isConc then byteWiseAndMask ps bs1 yEff
      else if !logicalIsNegY op && txW.isConc then byteWiseAndMask ps bs2 xW
      else byteWiseAnd ps bs1 xW bs2 yEff
    else if logicalIsOr op then
      byteWiseOrr ps bs1 xW bs2 yEff
    else
      byteWiseEor ps bs1 xW bs2 yEff
  let tag' := regTagOfByteTag8ConcVal ps bsOut
  forceBv64 res fun res' =>
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd res' tag') none fun ps1 =>
        let ps2 :=
          if logicalSetsFlags op then
            if tag'.isConc then
              let flags : Arm64.PState :=
                widthCases
                  (let r32 := res'.truncate 32
                   { n := r32.msb, z := r32 == 0#32, c := false, v := false })
                  { n := res'.msb, z := res' == 0#64, c := false, v := false } w
              ps1.setPState (canonPState flags)
            else ps1.poisonPState
          else ps1
        some ps2.advancePc

/-- Shared partial evaluator for `AND`/`BIC`/`ORR`/`ORN`/`EOR`/`EON`/`ANDS`/`BICS`. -/
@[expose] def evalLogicalCore (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.LogicalOp) (rd : Arm64.Reg)
    (x : BitVec 64) (tx : RegTag) (y : BitVec 64) (ty : RegTag)
    (sameSrc : Bool) : Option Arm64PartialFastState :=
  if tx.isConc && ty.isConc then
    let r := Arm64.evalLogical w op x y ps.fs.pstate
    forceBv64 r.1 fun res =>
      let ps1 := setRegByWidthConc ps w rd res
      let ps2 := applyOptPState ps1 r.2
      some ps2.advancePc
  else if logicalIsOr op && !logicalIsNegY op && tx.isConc && isZeroAtWidth w x then
    -- `MOV rd, rm` (`ORR rd, xzr, rm`)
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd y ty) none fun ps1 => some ps1.advancePc
  else if logicalIsOr op && !logicalIsNegY op && ty.isConc && isZeroAtWidth w y then
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd x tx) none fun ps1 => some ps1.advancePc
  else if logicalIsXor op && !logicalIsNegY op && tx.isConc && isZeroAtWidth w x then
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd y ty) none fun ps1 => some ps1.advancePc
  else if logicalIsXor op && !logicalIsNegY op && ty.isConc && isZeroAtWidth w y then
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd x tx) none fun ps1 => some ps1.advancePc
  else if logicalIsAnd op &&
      ((tx.isConc && isZeroAtWidth w x) ||
       (ty.isConc && isZeroAtWidth w (if logicalIsNegY op then ~~~y else y))) then
    let ps1 := setRegByWidthConc ps w rd 0#64
    let ps2 :=
      if logicalSetsFlags op then ps1.setPState ⟨false, true, false, false⟩ else ps1
    some ps2.advancePc
  else if logicalIsAnd op && !logicalSetsFlags op &&
      ty.isConc && isAllOnesAtWidth w (if logicalIsNegY op then ~~~y else y) then
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd x tx) none fun ps1 => some ps1.advancePc
  else if logicalIsOr op &&
      ((tx.isConc && isAllOnesAtWidth w x) ||
       (ty.isConc && isAllOnesAtWidth w (if logicalIsNegY op then ~~~y else y))) then
    some (setRegByWidthConc ps w rd (allOnesAtWidth w)).advancePc
  else if sameSrc &&
      ((logicalIsXor op && !logicalIsNegY op) || (logicalIsAnd op && logicalIsNegY op)) then
    -- `EOR rd, rn, rn` / `BIC(S) rd, rn, rn` → 0
    let ps1 := setRegByWidthConc ps w rd 0#64
    let ps2 :=
      if logicalSetsFlags op then ps1.setPState ⟨false, true, false, false⟩ else ps1
    some ps2.advancePc
  else if sameSrc &&
      ((logicalIsXor op && logicalIsNegY op) || (logicalIsOr op && logicalIsNegY op)) then
    -- `EON rd, rn, rn` / `ORN rd, rn, rn` → all-ones
    some (setRegByWidthConc ps w rd (allOnesAtWidth w)).advancePc
  else if sameSrc && !logicalIsNegY op && !logicalSetsFlags op &&
      (logicalIsAnd op || logicalIsOr op) then
    -- `AND rd, rn, rn` / `ORR rd, rn, rn` → rn
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd x tx) none fun ps1 => some ps1.advancePc
  else
    let relRes : Option Arm64PartialFastState :=
      widthCases none (evalLogicalRelPtr64 ps op rd x tx y ty) w
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState) relRes
      (evalLogicalByteWise ps w op rd x tx y ty)
      some

/-- Partial evaluator for `AND`/`ORR`/`EOR`/`ANDS` (immediate). -/
@[expose] def evalLogicalImmPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.LogicalOp) (rd rn : Arm64.Reg) (mask : BitVec 64) :
    Option Arm64PartialFastState :=
  let x := ps.fs.readReg w rn
  let tx := getRegTagByWidth ps w rn
  evalLogicalCore ps w op rd x tx mask .conc false

/-- Partial evaluator for `AND`/`BIC`/`ORR`/`ORN`/`EOR`/`EON`/`ANDS`/`BICS` (shifted register),
    including 64-bit split-pointer reassembly (`ORR rd, rn, rm, LSL #32`). -/
@[expose] def evalLogicalShiftPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.LogicalOp) (rd rn rm : Arm64.Reg) (shift : Arm64.ShiftType) (amount : Nat) :
    Option Arm64PartialFastState :=
  let x := ps.fs.readReg w rn
  let tx := getRegTagByWidth ps w rn
  let rmVal := ps.fs.readReg w rm
  let tm := getRegTagByWidth ps w rm
  -- Fast recognition of 64-bit pointer reassembly: `ORR rd, lo, hi, LSL #32`
  if widthCases false
      (op == .ORR && shift == Arm64.ShiftType.LSL && amount == 32 &&
       regTagHi32Conc tx && x >>> 32 == 0#64 && !(tx.isConc && tm.isConc)) w then
    forceBv64 (x ||| (rmVal <<< 32)) fun res =>
      let tag' := RegTag.combineLoHi32 tx tm
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (setRegByWidthChecked ps .W64 rd res tag') none fun ps1 => some ps1.advancePc
  else
    let yPair := evalShiftOperand w rmVal tm shift amount
    let sameSrc := rn == rm && shift == Arm64.ShiftType.LSL && amount == 0
    evalLogicalCore ps w op rd x tx yPair.1 yPair.2 sameSrc

/-! ### 2.4 Bitfield (`SBFM`, `BFM`, `UBFM`) -/

/-- Per-byte tag transfer for non-byte-aligned `BFXIL` (`BFM` with `r ≤ s`, `len = s - r + 1`). -/
@[expose] def bfmExtractByteTag (ps : Arm64PartialFastState) (nBytes r len : Nat)
    (td tn : RegTag) (j : Nat) : ByteTag :=
  if decide (nBytes ≤ j) then .conc
  else if decide (8 * (j + 1) ≤ len) then
    if regTagBitRangeConc ps tn (r + 8 * j) 8 then .conc else .unknown
  else if decide (len ≤ 8 * j) then
    td.byteTag j
  else if regTagBitRangeConc ps tn (r + 8 * j) (len - 8 * j) &&
          regTagBitRangeConc ps td len (8 * (j + 1) - len) then
    .conc
  else .unknown

/-- Single-bit concreteness test for bit `8 * j + b` of non-byte-aligned `BFI`
    (`BFM` with `r > s`, `pos = N - r`, `len = s + 1`). -/
@[expose, inline] def bfmInsertBitOk (ps : Arm64PartialFastState) (pos len : Nat)
    (td tn : RegTag) (j b : Nat) : Bool :=
  let k := 8 * j + b
  if decide (pos ≤ k) && decide (k < pos + len) then
    regTagBitConc ps tn (k - pos)
  else
    regTagBitConc ps td k

/-- Per-byte tag transfer for non-byte-aligned `BFI` (`BFM` with `r > s`). -/
@[expose] def bfmInsertByteTag (ps : Arm64PartialFastState) (nBytes pos len : Nat)
    (td tn : RegTag) (j : Nat) : ByteTag :=
  if decide (nBytes ≤ j) then .conc
  else if decide (8 * (j + 1) ≤ pos) || decide (pos + len ≤ 8 * j) then
    td.byteTag j
  else if bfmInsertBitOk ps pos len td tn j 0 && bfmInsertBitOk ps pos len td tn j 1 &&
          bfmInsertBitOk ps pos len td tn j 2 && bfmInsertBitOk ps pos len td tn j 3 &&
          bfmInsertBitOk ps pos len td tn j 4 && bfmInsertBitOk ps pos len td tn j 5 &&
          bfmInsertBitOk ps pos len td tn j 6 && bfmInsertBitOk ps pos len td tn j 7 then
    .conc
  else .unknown

/-- Compute output `RegTag` for non-concrete `bitfield` (`UBFM`/`SBFM`/`BFM`) instructions,
    handling general byte-aligned `LSR`/`LSL`/`UBFX`/`UBFIZ`/`BFI`/`BFXIL` tag propagation and
    concrete bit-range extractions/insertions (such as `BFXIL w3, w1, #0, #5`). -/
@[expose] def partialBitfieldTag (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.BitfieldOp) (td tn : RegTag) (immr imms : Nat) : Option RegTag :=
  let nBits : Nat := widthCases 32 64 w
  let nBytes : Nat := widthCases 4 8 w
  let r := immr % nBits
  let s := imms % nBits
  if bitfieldIsUbfm op && s + 1 == nBits then
    if r % 8 == 0 then
      let sh := r / 8
      some (regTagOfFn fun j => if decide (j + sh < nBytes) then tn.byteTag (j + sh) else .conc)
    else if regTagBitRangeConc ps tn r (nBits - r) then
      some .conc
    else none
  else if bitfieldIsUbfm op && decide (r > s) then
    let pos := nBits - r
    let len := s + 1
    if pos % 8 == 0 && len % 8 == 0 then
      let posB := pos / 8
      let lenB := len / 8
      some (regTagOfFn fun j =>
        if decide (posB ≤ j) && decide (j < posB + lenB) then tn.byteTag (j - posB) else .conc)
    else if regTagBitRangeConc ps tn 0 len then
      some .conc
    else none
  else if bitfieldIsSbfm op && decide (r > s) then
    if regTagBitRangeConc ps tn 0 (s + 1) then
      some .conc
    else none
  else if (bitfieldIsUbfm op || bitfieldIsSbfm op) && decide (r ≤ s) then
    if regTagBitRangeConc ps tn r (s - r + 1) then
      some .conc
    else if bitfieldIsUbfm op && r % 8 == 0 && (s + 1) % 8 == 0 then
      let rB := r / 8
      let lenB := (s - r + 1) / 8
      some (regTagOfFn fun j => if decide (j < lenB) then tn.byteTag (rB + j) else .conc)
    else none
  else if bitfieldIsBfm op then
    if decide (r ≤ s) then
      let len := s - r + 1
      if regTagBitRangeConc ps tn r len && regTagBitRangeConc ps td len (nBits - len) then
        some .conc
      else if r % 8 == 0 && (s + 1) % 8 == 0 then
        let rB := r / 8
        let lenB := len / 8
        some (regTagOfFn fun j =>
          if decide (j < lenB) then tn.byteTag (rB + j)
          else if decide (j < nBytes) then td.byteTag j
          else .conc)
      else
        some (regTagOfFn (bfmExtractByteTag ps nBytes r len td tn))
    else
      let len := s + 1
      let pos := nBits - r
      if pos % 8 == 0 && len % 8 == 0 then
        let posB := pos / 8
        let lenB := len / 8
        some (regTagOfFn fun j =>
          if decide (posB ≤ j) && decide (j < posB + lenB) then tn.byteTag (j - posB)
          else if decide (j < nBytes) then td.byteTag j
          else .conc)
      else
        some (regTagOfFn (bfmInsertByteTag ps nBytes pos len td tn))
  else none

/-- Partial evaluator for `SBFM` / `BFM` / `UBFM` (`LSL`, `LSR`, `ASR`, `UXTB`, `UXTH`, `UXTW`,
    `SXTB`, `SXTH`, `SXTW`, `BFI`, `BFXIL`, `UBFX`, `SBFX`, `UBFIZ`, `SBFIZ`). -/
@[expose] def evalBitfieldPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.BitfieldOp) (rd rn : Arm64.Reg) (immr imms : Nat) :
    Option Arm64PartialFastState :=
  let src := ps.fs.readReg w rn
  let tn := getRegTagByWidth ps w rn
  let dst := ps.fs.readReg w rd
  let td := getRegTagByWidth ps w rd
  -- Concrete path: `UBFM`/`SBFM` do not read `dst`; `BFM` reads both `dst` and `src`.
  if tn.isConc && (!bitfieldIsBfm op || td.isConc) then
    forceBv64 (Arm64.evalBitfield w op dst src immr imms) fun res =>
      some (setRegByWidthConc ps w rd res).advancePc
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (partialBitfieldTag ps w op td tn immr imms)
      (Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (setRegByWidthChecked ps w rd 0#64 .unknown) none fun ps1 => some ps1.advancePc)
      (fun tag' =>
        forceBv64 (Arm64.evalBitfield w op dst src immr imms) fun res =>
          Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
            (setRegByWidthChecked ps w rd res tag') none fun ps1 => some ps1.advancePc)

/-! ### 2.5 Conditional Select (`CSEL`, `CSINC`, `CSINV`, `CSNEG`) -/

/-- Compute the `else`-branch value and tag for `condSelect`. -/
@[expose] def evalCondSelectElse (w : Arm64.Width) (op : Arm64.CondSelectOp)
    (mVal : BitVec 64) (tm : RegTag) : BitVec 64 × RegTag :=
  Arm64.CondSelectOp.casesOn (motive := fun _ => BitVec 64 × RegTag) op
    -- CSEL
    (mVal, tm)
    -- CSINC
    (if tm.isConc then (mVal + 1#64, .conc)
     else widthCases (0#64, .unknown) (mVal + 1#64, tm.addOff 1#64) w)
    -- CSINV
    (if tm.isConc then (~~~mVal, .conc) else (0#64, .unknown))
    -- CSNEG
    (if tm.isConc then (0#64 - mVal, .conc) else (0#64, .unknown))

/-- Partial evaluator for `CSEL` / `CSINC` / `CSINV` / `CSNEG`. Requires `!ps.pstatePoison`
    (except for unconditional `AL`/`NV`) and preserves arbitrary tags on the selected branch. -/
@[expose] def evalCondSelectPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.CondSelectOp) (rd rn rm : Arm64.Reg) (cond : Arm64.CondCode) :
    Option Arm64PartialFastState :=
  if ps.pstatePoison && !condIsAlways cond then none
  else
    let holds := Arm64.ConditionHolds cond ps.fs.pstate
    if holds then
      let nVal := ps.fs.readReg w rn
      let tn := getRegTagByWidth ps w rn
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (setRegByWidthChecked ps w rd nVal tn) none fun ps1 => some ps1.advancePc
    else
      let mVal := ps.fs.readReg w rm
      let tm := getRegTagByWidth ps w rm
      let resPair := evalCondSelectElse w op mVal tm
      forceBv64 resPair.1 fun res =>
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (setRegByWidthChecked ps w rd res resPair.2) none fun ps1 => some ps1.advancePc

/-! ### 2.6 GPR ↔ SIMD Register Move (`FMOV`) -/

/-- Partial evaluator for GPR↔SIMD `FMOV` encodings (`opcode = 0b110` or `0b111`). Returns `none`
    for FP↔Int conversions and unsupported encodings so Tier 2 handles them. -/
@[expose] def evalFmovGprVecPartial (ps : Arm64PartialFastState) (sf : Bool)
    (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : BitVec 5) :
    Option Arm64PartialFastState :=
  if opcode == 0b110#3 then
    let dstReg := Arm64.Reg.fromZRBits rd
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      let v32 := ps.fs.readVReg32 rn
      let tag := (ps.getVRegTag rn).toLoRegTag
      some (ps.setReg32 dstReg v32 tag).advancePc
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      let v64 := ps.fs.readVReg64 rn
      let tag := (ps.getVRegTag rn).toLoRegTag
      some (ps.setReg64 dstReg v64 tag).advancePc
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      let hi64 := (ps.fs.readVReg rn).extractLsb' 64 64
      let tag := (ps.getVRegTag rn).toHiRegTag
      some (ps.setReg64 dstReg hi64 tag).advancePc
    else none
  else if opcode == 0b111#3 then
    let srcReg := Arm64.Reg.fromZRBits rn
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      let v128 := (ps.fs.readReg32 srcReg).zeroExtend 128
      let vtag := VRegTag.ofLo64 (ps.getGprTag srcReg).trunc32
      some (ps.setVReg rd v128 vtag).advancePc
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      let v128 := (ps.fs.readReg64 srcReg).zeroExtend 128
      let vtag := VRegTag.ofLo64 (ps.getGprTag srcReg)
      some (ps.setVReg rd v128 vtag).advancePc
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      let lo64 := (ps.fs.readVReg rd).truncate 64
      let hi64 := ps.fs.readReg64 srcReg
      let vtag := VRegTag.ofByteTag8s (ps.getVRegTag rd).lo8 (ps.getGprTag srcReg).toByteTag8
      some (ps.setVReg rd (hi64 ++ lo64) vtag).advancePc
    else none
  else none

/-! ### 2.7 Branches & Control Flow -/

/-- Partial evaluator for `CBZ` / `CBNZ` (concrete, 32-bit concrete low half, concrete-valued
    `.bytes` including page-aligned `.relByte _ 0 _`, and active in-bounds `.relPtr` which is
    guaranteed nonzero by `MMAP_MIN_ADDR > 0`). -/
@[expose] def evalCbzPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (isNonZero : Bool) (rt : Arm64.Reg) (offset : BitVec 64) : Option Arm64PartialFastState :=
  let tw := getRegTagByWidth ps w rt
  if tw.isConc then
    let val := ps.fs.readReg w rt
    let taken := if isNonZero then (val == 0#64) != true else val == 0#64
    if taken then
      forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
    else
      some ps.advancePc
  else
    widthCases
      (RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) (ps.getGprTag rt)
        none none (fun _ _ => none) (fun _ _ => none)
        (fun bs =>
          if byteTagIsConcVal ps bs.b0 && byteTagIsConcVal ps bs.b1 &&
             byteTagIsConcVal ps bs.b2 && byteTagIsConcVal ps bs.b3 then
            let val := ps.fs.readReg .W32 rt
            let taken := if isNonZero then (val == 0#64) != true else val == 0#64
            if taken then
              forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
            else
              some ps.advancePc
          else none))
      (RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) (ps.getGprTag rt)
        none none
        (fun id off =>
          if isActiveRelPtrInBounds ps id off then
            if isNonZero then
              forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
            else
              some ps.advancePc
          else none)
        (fun _ _ => none)
        (fun bs =>
          if byteTag8AllConcVal ps bs then
            let val := ps.fs.readReg .W64 rt
            let taken := if isNonZero then (val == 0#64) != true else val == 0#64
            if taken then
              forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
            else
              some ps.advancePc
          else none)) w

/-- Test whether bit `bitPos` of `rt` is guaranteed concrete (equal to its shadow bit),
    using `regTagBitConc` for concrete bytes and page-aligned `.relPtr`/`.relByte` low-12 bits. -/
@[expose, inline] def canResolveBit (ps : Arm64PartialFastState) (t : RegTag) (bitPos : Nat) :
    Bool :=
  regTagBitConc ps t bitPos

/-- Partial evaluator for `TBZ` / `TBNZ` (concrete register, concrete containing byte, or
    low-12-bit test on an active `.relPtr` / `.relByte`). -/
@[expose] def evalTbzPartial (ps : Arm64PartialFastState) (isNonZero : Bool)
    (rt : Arm64.Reg) (bitPos : Nat) (offset : BitVec 64) : Option Arm64PartialFastState :=
  if !canResolveBit ps (ps.getGprTag rt) bitPos then none
  else
    let bit := (ps.fs.readReg64 rt).getLsbD bitPos
    if bit == isNonZero then
      forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
    else
      some ps.advancePc

/-! ### 2.8 System Registers (`MRS` / `MSR`) -/

/-- Partial evaluator for `MRS` / `MSR` (`TPIDR_EL0`, `NZCV`, `FPCR`, `FPSR`, `DCZID_EL0`, `DIT`). -/
@[expose] def evalSysRegPartial (ps : Arm64PartialFastState) (isRead : Bool)
    (sysreg : BitVec 15) (rt : Arm64.Reg) : Option Arm64PartialFastState :=
  if sysreg == 0x5e82#15 then
    -- `TPIDR_EL0`
    if isRead then
      some (ps.setReg64Conc rt ps.fs.tpidrEl0).advancePc
    else if (ps.getGprTag rt).isConc then
      some (setTpidrEl0 ps (ps.fs.readReg64 rt)).advancePc
    else none
  else if sysreg == 0x5a21#15 then
    -- `FPSR`
    if isRead then
      if !ps.fpsrPoison then
        some (ps.setReg64Conc rt (ps.fs.fpsr.zeroExtend 64)).advancePc
      else
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (setRegByWidthChecked ps .W32 rt 0#64 .unknown) none fun ps1 => some ps1.advancePc
    else if (getRegTagByWidth ps .W32 rt).isConc then
      some (ps.setFpsr ((ps.fs.readReg32 rt) &&& Arm64.fpsrMask)).advancePc
    else
      some ps.poisonFpsr.advancePc
  else if sysreg == 0x5a10#15 then
    -- `NZCV`
    if isRead then
      if !ps.pstatePoison then
        let p := ps.fs.pstate
        let v : BitVec 64 :=
          (if p.n then 1#64 <<< 31 else 0#64) |||
          (if p.z then 1#64 <<< 30 else 0#64) |||
          (if p.c then 1#64 <<< 29 else 0#64) |||
          (if p.v then 1#64 <<< 28 else 0#64)
        forceBv64 v fun v' => some (ps.setReg64Conc rt v').advancePc
      else none
    else if (getRegTagByWidth ps .W32 rt).isConc then
      let p := Arm64.PState.ofBits4 ((ps.fs.readReg64 rt).extractLsb' 28 4)
      some (ps.setPState (canonPState p)).advancePc
    else
      some ps.poisonPState.advancePc
  else if sysreg == 0x5a20#15 then
    -- `FPCR` (pinned to 0)
    if isRead then
      some (ps.setReg64Conc rt 0#64).advancePc
    else if (ps.getGprTag rt).isConc && ps.fs.readReg64 rt == 0#64 then
      some ps.advancePc
    else none
  else if sysreg == 0x5807#15 then
    -- `DCZID_EL0` (read-only 4)
    if isRead then some (ps.setReg64Conc rt 4#64).advancePc else none
  else if sysreg == 0x5a15#15 then
    -- `DIT` (bit 24)
    if isRead then
      if !ps.ditPoison then
        some (ps.setReg64Conc rt (if ps.fs.dit then 1#64 <<< 24 else 0#64)).advancePc
      else none
    else if canResolveBit ps (ps.getGprTag rt) 24 then
      some (ps.setDit ((ps.fs.readReg64 rt).getLsbD 24)).advancePc
    else none
  else none

/-! ### 2.9 Conditional Compare Immediate (`CCMP` / `CCMN`) & 64-bit `MADD`/`MSUB` -/

/-- Partial evaluator for `CCMP` / `CCMN` (immediate), supporting concrete operands, false-condition
    immediate `nzcv` writes (independent of `rn`), and active in-bounds 64-bit `.relPtr` values. -/
@[expose] def evalCondCompareImmPartial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (isSub : Bool) (rn : Arm64.Reg) (imm5 : BitVec 5) (nzcv : BitVec 4) (cond : Arm64.CondCode) :
    Option Arm64PartialFastState :=
  if ps.pstatePoison && !condIsAlways cond then none
  else if Arm64.ConditionHolds cond ps.fs.pstate then
    let tx := getRegTagByWidth ps w rn
    let imm : BitVec 64 := imm5.zeroExtend 64
    let op : Arm64.AddSubOp := if isSub then .SUBS else .ADDS
    if tx.isConc then
      let r := Arm64.evalAddSub w op (ps.fs.readReg w rn) imm none
      some (applyOptPState ps r.2).advancePc
    else
      widthCases none
        (RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) tx
          none none
          (fun id off =>
            if isActiveRelPtrInBounds ps id off then
              let flags : Arm64.PState :=
                if isSub then ⟨false, false, true, false⟩ else ⟨false, false, false, false⟩
              some (ps.setPState flags).advancePc
            else none)
          (fun _ _ => none)
          (fun _ => none)) w
  else
    some (ps.setPState (canonPState (Arm64.PState.ofBits4 nzcv))).advancePc

/-- Partial evaluator for 64-bit `MADD` / `MSUB` (`ra ± rn * rm`) with concrete multipliers and
    concrete, `.relPtr`, or `.negRelPtr` accumulator `ra`. -/
@[expose] def evalDataProc3MaddSub64 (ps : Arm64PartialFastState) (rd rn rm ra : Arm64.Reg) :
    Arm64.DataProc3Op → Option Arm64PartialFastState
  | .MADD =>
    if (ps.getGprTag rn).isConc && (ps.getGprTag rm).isConc then
      let prod := ps.fs.readReg64 rn * ps.fs.readReg64 rm
      let raVal := ps.fs.readReg64 ra
      RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) (ps.getGprTag ra)
        (forceBv64 (raVal + prod) fun res => some (ps.setReg64Conc rd res).advancePc)
        none
        (fun id off =>
          forceBv64 (raVal + prod) fun res =>
            forceBv64 (off + prod) fun off' =>
              Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                (setRegByWidthChecked ps .W64 rd res (.relPtr id off')) none fun ps1 =>
                  some ps1.advancePc)
        (fun id off =>
          forceBv64 (raVal + prod) fun res =>
            forceBv64 (off + prod) fun off' =>
              Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                (setRegByWidthChecked ps .W64 rd res (.negRelPtr id off')) none fun ps1 =>
                  some ps1.advancePc)
        (fun _ => none)
    else none
  | .MSUB =>
    if (ps.getGprTag rn).isConc && (ps.getGprTag rm).isConc then
      let prod := ps.fs.readReg64 rn * ps.fs.readReg64 rm
      let raVal := ps.fs.readReg64 ra
      RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState) (ps.getGprTag ra)
        (forceBv64 (raVal - prod) fun res => some (ps.setReg64Conc rd res).advancePc)
        none
        (fun id off =>
          forceBv64 (raVal - prod) fun res =>
            forceBv64 (off - prod) fun off' =>
              Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                (setRegByWidthChecked ps .W64 rd res (.relPtr id off')) none fun ps1 =>
                  some ps1.advancePc)
        (fun id off =>
          forceBv64 (raVal - prod) fun res =>
            forceBv64 (off - prod) fun off' =>
              Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
                (setRegByWidthChecked ps .W64 rd res (.negRelPtr id off')) none fun ps1 =>
                  some ps1.advancePc)
        (fun _ => none)
    else none
  | _ => none

/-- Partial evaluator for `dataProc3` (64-bit `MADD`/`MSUB` on concrete or relocatable `ra`). -/
@[expose] def evalDataProc3Partial (ps : Arm64PartialFastState) (w : Arm64.Width)
    (op : Arm64.DataProc3Op) (rd rn rm ra : Arm64.Reg) : Option Arm64PartialFastState :=
  widthCases none (evalDataProc3MaddSub64 ps rd rn rm ra op) w

/-- Partial evaluator for `DUP Vd.<T>, Wn/Xn` (`simdInsDup` with `op = false`, `imm4 = 0b0001`),
    replicating a concrete GPR lane via pure `BitVec` concatenation (`AsmCore.replicateSimdElem`)
    without `forIn` / `Range` iteration. -/
@[expose] def evalSimdInsDupPartial (ps : Arm64PartialFastState) (q op : Bool)
    (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) : Option Arm64PartialFastState :=
  if op || imm4 != 0b0001#4 || (imm5.extractLsb' 0 4 == 0#4) then none
  else
    let srcReg := Arm64.Reg.fromZRBits rn
    if !(ps.getGprTag srcReg).isConc then none
    else
      let val := ps.fs.readReg64 srcReg
      if imm5.extractLsb' 0 1 == 1#1 then
        forceBv128 (AsmCore.replicateSimdElem q .B8 val) fun res =>
          some (ps.setVReg rd res .conc).advancePc
      else if imm5.extractLsb' 0 2 == 2#2 then
        forceBv128 (AsmCore.replicateSimdElem q .H16 val) fun res =>
          some (ps.setVReg rd res .conc).advancePc
      else if imm5.extractLsb' 0 3 == 4#3 then
        forceBv128 (AsmCore.replicateSimdElem q .W32 val) fun res =>
          some (ps.setVReg rd res .conc).advancePc
      else if q then
        forceBv128 (AsmCore.replicateSimdElem true .X64 val) fun res =>
          some (ps.setVReg rd res .conc).advancePc
      else none

/-! ## 3. Master Tier 1 Hot ALU Dispatcher -/

/-- Tier 1 hot scalar ALU, move, bitfield, conditional select, GPR↔SIMD move, `DUP`, branch, and
    system instruction partial evaluator. Returns `none` for instructions handled by `EvalHotMem`
    or `EvalFallback`, or when a control/concrete-only operand cannot be resolved. -/
@[expose] def evalHotAluPartial (ps : Arm64PartialFastState) :
    (inst : Arm64.Instr) → Option Arm64PartialFastState
  | .adr page rd offset => evalAdrPartial ps page rd offset
  | .moveWide w op rd imm16 hw => evalMoveWidePartial ps w rd imm16 hw op
  | .addSubImm w op rd rn imm12 shift12 =>
    evalAddSubImmPartial ps w op rd rn imm12 shift12
  | .addSubShift w op rd rn rm shift amount =>
    evalAddSubShiftPartial ps w op rd rn rm shift amount
  | .addSubExt w op rd rn rm ext amount =>
    evalAddSubExtPartial ps w op rd rn rm ext amount
  | .logicalImm w op rd rn mask =>
    evalLogicalImmPartial ps w op rd rn mask
  | .logicalShift w op rd rn rm shift amount =>
    evalLogicalShiftPartial ps w op rd rn rm shift amount
  | .bitfield w op rd rn immr imms =>
    evalBitfieldPartial ps w op rd rn immr imms
  | .condCompareImm w isSub rn imm5 nzcv cond =>
    evalCondCompareImmPartial ps w isSub rn imm5 nzcv cond
  | .condSelect w op rd rn rm cond =>
    evalCondSelectPartial ps w op rd rn rm cond
  | .dataProc3 w op rd rn rm ra =>
    evalDataProc3Partial ps w op rd rn rm ra
  | .fmovGprVec sf ftype rmode opcode rn rd =>
    evalFmovGprVecPartial ps sf ftype rmode opcode rn rd
  | .simdInsDup q op imm5 imm4 rn rd =>
    evalSimdInsDupPartial ps q op imm5 imm4 rn rd
  | .b offset =>
    forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
  | .bl offset =>
    forceBv64 (ps.fs.pc + 4#64) fun link =>
      forceBv64 (ps.fs.pc + offset) fun target =>
        some ((ps.setReg64Conc Arm64.Reg.lr link).setPc target)
  | .bCond cond offset =>
    if ps.pstatePoison && !condIsAlways cond then none
    else if Arm64.ConditionHolds cond ps.fs.pstate then
      forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
    else
      some ps.advancePc
  | .br rn =>
    if (ps.getGprTag rn).isConc then some (ps.setPc (ps.fs.readReg64 rn)) else none
  | .blr rn =>
    if (ps.getGprTag rn).isConc then
      let target := ps.fs.readReg64 rn
      forceBv64 (ps.fs.pc + 4#64) fun link =>
        some ((ps.setReg64Conc Arm64.Reg.lr link).setPc target)
    else none
  | .ret rn =>
    if (ps.getGprTag rn).isConc then some (ps.setPc (ps.fs.readReg64 rn)) else none
  | .cbz w isNonZero rt offset =>
    evalCbzPartial ps w isNonZero rt offset
  | .tbz _ isNonZero rt bitPos offset =>
    evalTbzPartial ps isNonZero rt bitPos offset
  | .nop => some ps.advancePc
  | .hint _ => some ps.advancePc
  | .barrier _ _ => some ps.advancePc
  | .sysReg isRead sysreg rt => evalSysRegPartial ps isRead sysreg rt
  | .msrDitImm imm4 => some (ps.setDit (imm4.getLsbD 0)).advancePc
  | _ => none

/-! ## 4. Soundness Proofs -/

/-! ### 4.1 Basic Tag, Register, Flag, & Bit-Vector Lemmas -/

private theorem regTag_eq_conc_of_isConc {t : RegTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> simp [RegTag.isConc] at h ⊢

private theorem byteTag_eq_conc_of_isConc {b : ByteTag} (h : b.isConc = true) : b = .conc := by
  cases b <;> simp [ByteTag.isConc] at h ⊢
private theorem reg_eq_of_beq {r1 r2 : Arm64.Reg} (h : (r1 == r2) = true) : r1 = r2 := by
  cases r1 <;> cases r2
  · rename_i i1 i2
    have hi : i1 = i2 := beq_iff_eq.mp h
    rw [hi]
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · rfl

private theorem shiftType_eq_of_beq {a b : Arm64.ShiftType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem extendType_eq_of_beq {a b : Arm64.ExtendType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem logicalOp_eq_of_beq {a b : Arm64.LogicalOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem bitfieldOp_eq_of_beq {a b : Arm64.BitfieldOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem bitfieldOp_ne_of_bne {a b : Arm64.BitfieldOp} (h : (a != b) = true) : a ≠ b := by
  cases a <;> cases b <;> first | exact absurd h (by decide) | (intro heq; cases heq)

private theorem bv64_add_sub_assoc (a b c : BitVec 64) : (a + b) - c = a + (b - c) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub]; omega

private theorem bv64_add_sub_cancel_left (a b c : BitVec 64) : (a + b) - (a + c) = b - c := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub]; omega

private theorem bv64_add_comm_assoc (a b c : BitVec 64) : c + (a + b) = a + (b + c) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp [BitVec.toNat_add]; omega

private theorem bv64_add_assoc_right (a b c : BitVec 64) : (a + b) + c = a + (b + c) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp [BitVec.toNat_add]; omega
private theorem bv64_sub_add_assoc (a b c : BitVec 64) : (a - b) + c = (a + c) - b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub]; omega

private theorem bv64_add_sub_comm (a b c : BitVec 64) : c + (a - b) = (a + c) - b := by
  rw [BitVec.add_comm]; exact bv64_sub_add_assoc a b c

private theorem bv64_sub_sub_assoc (a b c : BitVec 64) : (a - b) - c = (a - c) - b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp [BitVec.toNat_sub]; omega

private theorem bv64_sub_sub_cancel_right (a b c : BitVec 64) : (a - b) - (c - b) = a - c := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp [BitVec.toNat_sub]; omega

private theorem bv64_zero_sub_eq_neg (a : BitVec 64) : 0#64 - a = -a := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg]



private theorem regTag_idsLt_addOff {n : Nat} {t : RegTag} (h : t.idsLt n) (delta : BitVec 64) :
    (t.addOff delta).idsLt n := by
  cases t with
  | conc | unknown | bytes _ => trivial
  | relPtr _ _ | negRelPtr _ _ => exact h

private theorem regTag_idsLt_andImm {n : Nat} {t : RegTag} (h : t.idsLt n) (mask : BitVec 64) :
    (t.andImm mask).idsLt n := by
  cases t with
  | conc | unknown | negRelPtr _ _ | bytes _ => trivial
  | relPtr id off =>
    simp only [RegTag.andImm]
    split
    · trivial
    · split
      · exact h
      · trivial

private theorem regTag_idsLt_orLow12 {n : Nat} {t : RegTag} (h : t.idsLt n) (imm : BitVec 64) :
    (t.orLow12 imm).idsLt n := by
  cases t with
  | conc | unknown | negRelPtr _ _ | bytes _ => trivial
  | relPtr id off =>
    simp only [RegTag.orLow12]
    split
    · exact h
    · trivial

private theorem regTag_idsLt_xorLow12 {n : Nat} {t : RegTag} (h : t.idsLt n) (imm : BitVec 64) :
    (t.xorLow12 imm).idsLt n := by
  cases t with
  | conc | unknown | negRelPtr _ _ | bytes _ => trivial
  | relPtr id off =>
    simp only [RegTag.xorLow12]
    split
    · exact h
    · trivial

private theorem byteTag8_idsLt_hi32 {n : Nat} {bs : ByteTag8} (h : bs.idsLt n) :
    bs.hi32.idsLt n := by
  intro j hj
  rw [ByteTag8.get_hi32 bs hj]
  split
  · exact h (j + 4) (by omega)
  · trivial

private theorem byteTag8_idsLt_shl32 {n : Nat} {bs : ByteTag8} (h : bs.idsLt n) :
    bs.shl32.idsLt n := by
  intro j hj
  rw [ByteTag8.get_shl32 bs hj]
  split
  · trivial
  · exact h (j - 4) (by omega)

private theorem byteTag8_idsLt_combineLoHi32 {n : Nat} {lo hi : ByteTag8}
    (hlo : lo.idsLt n) (hhi : hi.idsLt n) :
    (ByteTag8.combineLoHi32 lo hi).idsLt n := by
  intro j hj
  rw [ByteTag8.get_combineLoHi32 lo hi hj]
  split
  · exact hlo j hj
  · exact hhi (j - 4) (by omega)

private theorem regTag_idsLt_hi32 {n : Nat} {t : RegTag} (h : t.idsLt n) :
    t.hi32.idsLt n := by
  cases t with
  | conc => trivial
  | unknown | negRelPtr _ _ => exact byteTag8_idsLt_hi32 (fun j hj => by match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => trivial)
  | relPtr id off =>
    exact byteTag8_idsLt_hi32 (Arm64PartialFastState.RegTag.idsLt_toByteTag8 (t := .relPtr id off) h)
  | bytes bt => exact Arm64PartialFastState.RegTag.idsLt_ofByteTag8 (byteTag8_idsLt_hi32 h)

private theorem regTag_idsLt_shl32 {n : Nat} {t : RegTag} (h : t.idsLt n) :
    t.shl32.idsLt n := by
  cases t with
  | conc => trivial
  | unknown | negRelPtr _ _ => exact byteTag8_idsLt_shl32 (fun j hj => by match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => trivial)
  | relPtr id off =>
    exact byteTag8_idsLt_shl32 (Arm64PartialFastState.RegTag.idsLt_toByteTag8 (t := .relPtr id off) h)
  | bytes bt => exact Arm64PartialFastState.RegTag.idsLt_ofByteTag8 (byteTag8_idsLt_shl32 h)

private theorem regTag_idsLt_combineLoHi32 {n : Nat} {lo hi : RegTag}
    (hlo : lo.idsLt n) (hhi : hi.idsLt n) :
    (RegTag.combineLoHi32 lo hi).idsLt n :=
  Arm64PartialFastState.RegTag.idsLt_ofByteTag8
    (byteTag8_idsLt_combineLoHi32
      (Arm64PartialFastState.RegTag.idsLt_toByteTag8 hlo)
      (Arm64PartialFastState.RegTag.idsLt_toByteTag8 hhi))

private theorem vregTag_idsLt_ofLo64 {n : Nat} {t : RegTag} (h : t.idsLt n) :
    (VRegTag.ofLo64 t).idsLt n := by
  unfold VRegTag.ofLo64
  refine Arm64PartialFastState.VRegTag.idsLt_ofByteTag8s
    (Arm64PartialFastState.RegTag.idsLt_toByteTag8 h) ?_
  intro j _
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => trivial

private theorem vregTag_idsLt_toLoRegTag {n : Nat} {vt : VRegTag} (h : vt.idsLt n) :
    vt.toLoRegTag.idsLt n :=
  Arm64PartialFastState.RegTag.idsLt_ofByteTag8 h.1

private theorem vregTag_idsLt_toHiRegTag {n : Nat} {vt : VRegTag} (h : vt.idsLt n) :
    vt.toHiRegTag.idsLt n :=
  Arm64PartialFastState.RegTag.idsLt_ofByteTag8 h.2

private theorem getRegTagByWidth_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (r : Arm64.Reg) :
    (getRegTagByWidth ps w r).agrees ρ (ps.fs.readReg w r) (s.readReg w r) := by
  cases w with
  | W32 =>
    simpa [getRegTagByWidth, Arm64FastState.readReg, Arm64FastState.readReg32,
      Arm64.CpuState.readReg, Arm64.CpuState.readReg32] using
      RegTag.agrees_trunc32_zeroExtend (hag.readReg64_agrees r)
  | W64 =>
    simpa [getRegTagByWidth, Arm64FastState.readReg, Arm64.CpuState.readReg] using
      hag.readReg64_agrees r

private theorem getRegTagByWidth_idsLt {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (r : Arm64.Reg) :
    (getRegTagByWidth ps w r).idsLt ps.nextMmapId := by
  cases w with
  | W32 => exact Arm64PartialFastState.RegTag.idsLt_trunc32 (hag.readReg64_idsLt r)
  | W64 => exact hag.readReg64_idsLt r

private theorem readReg_eq_of_tag_isConc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {r : Arm64.Reg}
    (hc : (getRegTagByWidth ps w r).isConc = true) :
    s.readReg w r = ps.fs.readReg w r := by
  have h := getRegTagByWidth_agrees hag w r
  rw [regTag_eq_conc_of_isConc hc] at h
  exact h

private theorem setRegByWidthConc_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (rd : Arm64.Reg) (val : BitVec 64) :
    (setRegByWidthConc ps w rd val).Agrees ρ (s.writeReg w rd val) := by
  cases w with
  | W32 =>
    simpa [setRegByWidthConc, Arm64.CpuState.writeReg] using
      Arm64PartialFastState.setReg64Conc_agrees hag rd ((val.truncate 32).zeroExtend 64)
  | W64 =>
    simpa [setRegByWidthConc, Arm64.CpuState.writeReg] using
      Arm64PartialFastState.setReg64Conc_agrees hag rd val

private theorem setRegByWidthChecked_agrees {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (rd : Arm64.Reg)
    {val aval : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ val aval) (hids : tag.idsLt ps.nextMmapId)
    (hset : setRegByWidthChecked ps w rd val tag = some ps') :
    ps'.Agrees ρ (s.writeReg w rd aval) := by
  cases w with
  | W32 =>
    simp only [setRegByWidthChecked] at hset
    by_cases hbad : (isSpReg rd && !tag.trunc32.isConc) = true
    · simp [hbad] at hset
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hset
      subst hset
      have hsp : rd = .sp → tag.trunc32 = .conc := by
        intro hrd
        subst hrd
        have hnot : tag.trunc32.isConc = true := by
          cases hc : tag.trunc32.isConc
          · simp [isSpReg, hc] at hbad
          · rfl
        exact regTag_eq_conc_of_isConc hnot
      simpa [Arm64.CpuState.writeReg] using
        Arm64PartialFastState.setReg64_agrees hag rd
          (RegTag.agrees_trunc32_zeroExtend htag)
          (Arm64PartialFastState.RegTag.idsLt_trunc32 hids)
          hsp
  | W64 =>
    simp only [setRegByWidthChecked] at hset
    by_cases hbad : (isSpReg rd && !tag.isConc) = true
    · simp [hbad] at hset
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hset
      subst hset
      have hsp : rd = .sp → tag = .conc := by
        intro hrd
        subst hrd
        have hnot : tag.isConc = true := by
          cases hc : tag.isConc
          · simp [isSpReg, hc] at hbad
          · rfl
        exact regTag_eq_conc_of_isConc hnot
      simpa [Arm64.CpuState.writeReg] using
        Arm64PartialFastState.setReg64_agrees hag rd htag hids hsp

private theorem applyOptPState_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (optPs : Option Arm64.PState) :
    (applyOptPState ps optPs).Agrees ρ
      (match optPs with | some p => s.setPState p | none => s) := by
  cases optPs with
  | none => exact hag
  | some p =>
    simpa [applyOptPState, canonPState_eq] using
      Arm64PartialFastState.setPState_agrees hag p

private theorem setTpidrEl0_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (val : BitVec 64) :
    (setTpidrEl0 ps val).Agrees ρ { s with tpidrEl0 := val } := by
  simp only [setTpidrEl0, forceBv64_eq]
  exact { hag with tpidrEl0 := rfl }

private theorem conditionHolds_of_always {cond : Arm64.CondCode} (h : condIsAlways cond = true)
    (p : Arm64.PState) : Arm64.ConditionHolds cond p = true := by
  cases cond <;> simp [condIsAlways, Arm64.ConditionHolds] at h ⊢

private theorem conditionHolds_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {cond : Arm64.CondCode}
    (hok : (ps.pstatePoison && !condIsAlways cond) = false) :
    Arm64.ConditionHolds cond s.pstate = Arm64.ConditionHolds cond ps.fs.pstate := by
  cases hp : ps.pstatePoison
  · rw [hag.pstate hp]
  · cases ha : condIsAlways cond
    · simp [hp, ha] at hok
    · rw [conditionHolds_of_always ha, conditionHolds_of_always ha]

private theorem activeMmap_pageAligned {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {id : Nat} (hact : isActiveMmapId ps id = true) :
    (shadowBaseOfId id).toNat % PAGE_SIZE = 0 ∧ (ρ id).toNat % PAGE_SIZE = 0 := by
  unfold isActiveMmapId at hact
  cases hlu : lookupMmapRegion ps.mmaps id with
  | none => simp [hlu] at hact
  | some r =>
    simp only [hlu] at hact
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
    subst hid
    have hlt : r.id < MAX_MMAP_REGIONS := Nat.lt_of_lt_of_le (hag.mmapIdsLt r hmem) hag.nextMmapIdLe
    have hsh := shadowBaseOfId_mod_page hlt
    have hpl := hag.placementOk.2.2.2.2.1 r hmem hact
    exact ⟨hsh, hpl.2.2.2.1⟩

private theorem activeRelPtrInBounds_bounds {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {id : Nat} {off : BitVec 64}
    (hin : isActiveRelPtrInBounds ps id off = true) :
    (ρ id + off).toNat = (ρ id).toNat + off.toNat ∧
    MMAP_MIN_ADDR ≤ (ρ id + off).toNat ∧
    (ρ id + off).toNat ≤ Arm64.USER_VA_LIMIT ∧
    off.toNat ≤ MAX_MMAP_LEN ∧
    MMAP_MIN_ADDR ≤ (ρ id).toNat := by
  unfold isActiveRelPtrInBounds at hin
  cases hlu : lookupMmapRegion ps.mmaps id with
  | none => simp [hlu] at hin
  | some r =>
    simp only [hlu, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨hact, hoff⟩ := hin
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
    subst hid
    have hpl := hag.placementOk.2.2.2.2.1 r hmem hact
    have hlen_le : r.len ≤ MAX_MMAP_LEN := hpl.2.2.1
    have hmin : MMAP_MIN_ADDR ≤ (ρ r.id).toNat := hpl.2.2.2.2.1
    have hlim : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT := hpl.2.2.2.2.2
    have hlim_lt : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
    have hadd : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
      omega
    refine ⟨hadd, by omega, by omega, by omega, hmin⟩

private theorem relPtr_ne_zero_of_inBounds {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {id : Nat} {off : BitVec 64}
    (hin : isActiveRelPtrInBounds ps id off = true) :
    ρ id + off ≠ 0#64 := by
  obtain ⟨_, hmin, _, _, _⟩ := activeRelPtrInBounds_bounds hag hin
  intro h0
  have hnat := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hnat
  unfold MMAP_MIN_ADDR at hmin
  omega

private theorem bitvec_msb_false_of_toNat_lt {n : Nat} {x : BitVec n}
    (hlt : x.toNat < 2 ^ (n - 1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not]
  omega

private theorem bitvec_msb_true_of_toNat_ge {n : Nat} {x : BitVec n}
    (hge : 2 ^ (n - 1) ≤ x.toNat) : x.msb = true := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_true_eq]
  exact hge

private theorem bitvec_toNat_signExtend_65_of_lt {x : BitVec 64} (hlt : x.toNat < 2 ^ 63) :
    (x.signExtend 65).toNat = x.toNat := by
  have hmsb : x.msb = false := bitvec_msb_false_of_toNat_lt hlt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  simp [hmsb, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 65 by omega)]

private theorem bitvec_toNat_signExtend_65_not_of_lt {x : BitVec 64} (hlt : x.toNat < 2 ^ 63) :
    ((~~~x).signExtend 65).toNat = 2 ^ 65 - 1 - x.toNat := by
  have hnot_toNat : (~~~x).toNat = 2 ^ 64 - 1 - x.toNat := BitVec.toNat_not
  have hmsb : (~~~x).msb = true := bitvec_msb_true_of_toNat_ge (by omega)
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  simp only [hmsb, ↓reduceIte, hnot_toNat]
  omega

private theorem evalAddSub_subs_relPtr_zero {a : BitVec 64}
    (hlo : 0 < a.toNat) (hhi : a.toNat < 2 ^ 63) :
    Arm64.evalAddSub .W64 .SUBS a 0#64 none = (a, some ⟨false, false, true, false⟩) := by
  simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, ↓reduceIte]
  have hnot0 : (~~~(0#64)).toNat = 2 ^ 64 - 1 := by decide
  have husum : (1#65 + ((~~~0#64).zeroExtend 65 + a.zeroExtend 65)).toNat = 2 ^ 64 + a.toNat := by
    simp only [BitVec.zeroExtend]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      hnot0]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : (1#65 + ((~~~0#64).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate]; rw [BitVec.toNat_setWidth, husum]
    omega
  have hssum : (1#65 + ((~~~0#64).signExtend 65 + a.signExtend 65)).toNat = a.toNat := by
    have hs1 : ((~~~0#64).signExtend 65).toNat = 2 ^ 65 - 1 := by decide
    have hs2 : (a.signExtend 65).toNat = a.toNat := bitvec_toNat_signExtend_65_of_lt hhi
    rw [BitVec.toNat_add, BitVec.toNat_add, hs1, hs2]
    simp only [BitVec.toNat_ofNat]
    omega
  have hn : a.msb = false := bitvec_msb_false_of_toNat_lt hhi
  have hz : (a == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h; rw [h] at hlo; simp at hlo
  have hc : (1#65 + ((~~~0#64).zeroExtend 65 + a.zeroExtend 65)).msb = true :=
    bitvec_msb_true_of_toNat_ge (by omega)
  have hsm : (1#65 + ((~~~0#64).signExtend 65 + a.signExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  rw [hres, hn, hz, hc, hsm]; rfl

private theorem evalAddSub_adds_relPtr_zero {a : BitVec 64}
    (hlo : 0 < a.toNat) (hhi : a.toNat < 2 ^ 63) :
    Arm64.evalAddSub .W64 .ADDS a 0#64 none = (a, some ⟨false, false, false, false⟩) := by
  simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
  have husum : (0#65 + ((0#64).zeroExtend 65 + a.zeroExtend 65)).toNat = a.toNat := by
    simp only [BitVec.zeroExtend]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : (0#65 + ((0#64).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate]; rw [BitVec.toNat_setWidth, husum]
    omega
  have hssum : (0#65 + ((0#64).signExtend 65 + a.signExtend 65)).toNat = a.toNat := by
    have hs1 : ((0#64).signExtend 65).toNat = 0 := by decide
    have hs2 : (a.signExtend 65).toNat = a.toNat := bitvec_toNat_signExtend_65_of_lt hhi
    rw [BitVec.toNat_add, BitVec.toNat_add, hs1, hs2]
    simp only [BitVec.toNat_ofNat]
    omega
  have hn : a.msb = false := bitvec_msb_false_of_toNat_lt hhi
  have hz : (a == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h; rw [h] at hlo; simp at hlo
  have hc : (0#65 + ((0#64).zeroExtend 65 + a.zeroExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  have hsm : (0#65 + ((0#64).signExtend 65 + a.signExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  rw [hres, hn, hz, hc, hsm]; rfl

private theorem evalAddSub_adds_zero_relPtr {a : BitVec 64}
    (hlo : 0 < a.toNat) (hhi : a.toNat < 2 ^ 63) :
    Arm64.evalAddSub .W64 .ADDS 0#64 a none = (a, some ⟨false, false, false, false⟩) := by
  have hcomm : Arm64.evalAddSub .W64 .ADDS 0#64 a none =
      Arm64.evalAddSub .W64 .ADDS a 0#64 none := by
    simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.add_comm (a.zeroExtend 65), BitVec.add_comm (a.signExtend 65)]
  rw [hcomm]
  exact evalAddSub_adds_relPtr_zero hlo hhi

private theorem evalAddSub_subs_zero_relPtr {a : BitVec 64}
    (hlo : 0 < a.toNat) (hhi : a.toNat < 2 ^ 63) :
    Arm64.evalAddSub .W64 .SUBS 0#64 a none = (0#64 - a, some ⟨true, false, false, false⟩) := by
  simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, ↓reduceIte]
  have hnot_toNat : (~~~a).toNat = 2 ^ 64 - 1 - a.toNat := BitVec.toNat_not
  have husum : (1#65 + ((~~~a).zeroExtend 65 + (0#64).zeroExtend 65)).toNat = 2 ^ 64 - a.toNat := by
    simp only [BitVec.zeroExtend]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      hnot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : (1#65 + ((~~~a).zeroExtend 65 + (0#64).zeroExtend 65)).truncate 64 = 0#64 - a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, husum, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres_toNat : (0#64 - a).toNat = 2 ^ 64 - a.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hssum : (1#65 + ((~~~a).signExtend 65 + (0#64).signExtend 65)).toNat = 2 ^ 65 - a.toNat := by
    have hs1 := bitvec_toNat_signExtend_65_not_of_lt hhi
    have hs2 : ((0#64).signExtend 65).toNat = 0 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_add, hs1, hs2]
    simp only [BitVec.toNat_ofNat]
    omega
  have hn : (0#64 - a).msb = true := bitvec_msb_true_of_toNat_ge (by omega)
  have hz : ((0#64 - a) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h; rw [h] at hres_toNat; simp at hres_toNat; omega
  have hc : (1#65 + ((~~~a).zeroExtend 65 + (0#64).zeroExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  have hsm : (1#65 + ((~~~a).signExtend 65 + (0#64).signExtend 65)).msb = true :=
    bitvec_msb_true_of_toNat_ge (by omega)
  rw [hres, hn, hz, hc, hsm]; rfl

private theorem addWithCarry64_relPtr_sub_same {base off1 off2 : BitVec 64}
    (ha_add : (base + off1).toNat = base.toNat + off1.toNat)
    (hb_add : (base + off2).toNat = base.toNat + off2.toNat)
    (ha_lt : (base + off1).toNat < 2 ^ 63)
    (hb_lt : (base + off2).toNat < 2 ^ 63)
    (ho1_lt : off1.toNat < 2 ^ 63)
    (ho2_lt : off2.toNat < 2 ^ 63) :
    Arm64.AddWithCarry64 (base + off1) (~~~(base + off2)) true =
      Arm64.AddWithCarry64 off1 (~~~off2) true := by
  unfold Arm64.AddWithCarry64
  have husum :
      (1#65 + ((~~~(base + off2)).zeroExtend 65 + (base + off1).zeroExtend 65)) =
      (1#65 + ((~~~off2).zeroExtend 65 + off1.zeroExtend 65)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_not, ha_add, hb_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hssum :
      (1#65 + ((~~~(base + off2)).signExtend 65 + (base + off1).signExtend 65)) =
      (1#65 + ((~~~off2).signExtend 65 + off1.signExtend 65)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      bitvec_toNat_signExtend_65_not_of_lt hb_lt,
      bitvec_toNat_signExtend_65_of_lt ha_lt,
      bitvec_toNat_signExtend_65_not_of_lt ho2_lt,
      bitvec_toNat_signExtend_65_of_lt ho1_lt, ha_add, hb_add]
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [↓reduceIte, husum, hssum]


private theorem evalAddSub_adds_relPtr_small {a b : BitVec 64}
    (hlo : 0 < a.toNat) (hsum : a.toNat + b.toNat < 2 ^ 63) :
    Arm64.evalAddSub .W64 .ADDS a b none = (a + b, some ⟨false, false, false, false⟩) := by
  simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
  have ha_lt : a.toNat < 2 ^ 63 := by omega
  have hb_lt : b.toNat < 2 ^ 63 := by omega
  have husum : (0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).toNat = a.toNat + b.toNat := by
    simp only [BitVec.zeroExtend]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : (0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a + b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, husum, BitVec.toNat_add]
  have hres_toNat : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add]; omega
  have hssum : (0#65 + (b.signExtend 65 + a.signExtend 65)).toNat = a.toNat + b.toNat := by
    have hs1 := bitvec_toNat_signExtend_65_of_lt hb_lt
    have hs2 := bitvec_toNat_signExtend_65_of_lt ha_lt
    rw [BitVec.toNat_add, BitVec.toNat_add, hs1, hs2]
    simp only [BitVec.toNat_ofNat]
    omega
  have hn : (a + b).msb = false := bitvec_msb_false_of_toNat_lt (by omega)
  have hz : ((a + b) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h; rw [h] at hres_toNat; simp at hres_toNat; omega
  have hc : (0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  have hsm : (0#65 + (b.signExtend 65 + a.signExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  rw [hres, hn, hz, hc, hsm]; rfl

private theorem evalAddSub_adds_small_relPtr {a b : BitVec 64}
    (hlo : 0 < b.toNat) (hsum : b.toNat + a.toNat < 2 ^ 63) :
    Arm64.evalAddSub .W64 .ADDS a b none = (a + b, some ⟨false, false, false, false⟩) := by
  have hcomm : Arm64.evalAddSub .W64 .ADDS a b none = Arm64.evalAddSub .W64 .ADDS b a none := by
    simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.add_comm (b.zeroExtend 65), BitVec.add_comm (b.signExtend 65)]
  rw [hcomm, BitVec.add_comm a b]
  exact evalAddSub_adds_relPtr_small hlo hsum

private theorem evalAddSub_subs_relPtr_small {a b : BitVec 64}
    (hlt : b.toNat < a.toNat) (hhi : a.toNat < 2 ^ 63) :
    Arm64.evalAddSub .W64 .SUBS a b none = (a - b, some ⟨false, false, true, false⟩) := by
  simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, ↓reduceIte]
  have hb_lt : b.toNat < 2 ^ 63 := by omega
  have hnot_toNat : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have husum : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).toNat = 2 ^ 64 + (a.toNat - b.toNat) := by
    simp only [BitVec.zeroExtend]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hnot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, husum, BitVec.toNat_sub]
    omega
  have hres_toNat : (a - b).toNat = a.toNat - b.toNat := by
    rw [BitVec.toNat_sub]; omega
  have hssum : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).toNat = a.toNat - b.toNat := by
    have hs1 := bitvec_toNat_signExtend_65_not_of_lt hb_lt
    have hs2 := bitvec_toNat_signExtend_65_of_lt hhi
    rw [BitVec.toNat_add, BitVec.toNat_add, hs1, hs2]
    simp only [BitVec.toNat_ofNat]
    omega
  have hn : (a - b).msb = false := bitvec_msb_false_of_toNat_lt (by omega)
  have hz : ((a - b) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h; rw [h] at hres_toNat; simp at hres_toNat; omega
  have hc : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).msb = true :=
    bitvec_msb_true_of_toNat_ge (by omega)
  have hsm : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  rw [hres, hn, hz, hc, hsm]; rfl

private theorem bitvec_toNat_signExtend_65_of_ge {x : BitVec 64} (hge : 2 ^ 63 ≤ x.toNat) :
    (x.signExtend 65).toNat = x.toNat + 2 ^ 64 := by
  have hmsb : x.msb = true := bitvec_msb_true_of_toNat_ge hge
  have hx := x.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  simp only [hmsb, ↓reduceIte, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 65 by omega)]

private theorem addWithCarry64_add_comm (x y : BitVec 64) :
    Arm64.AddWithCarry64 x y false = Arm64.AddWithCarry64 y x false := by
  unfold Arm64.AddWithCarry64
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.add_comm (y.zeroExtend 65), BitVec.add_comm (y.signExtend 65)]

private theorem addWithCarry64_negRelPtr_add_relPtr {base off1 off2 : BitVec 64}
    (hbase_le : base.toNat ≤ Arm64.USER_VA_LIMIT)
    (hb_add : (base + off2).toNat = base.toNat + off2.toNat)
    (hb_lt : (base + off2).toNat < 2 ^ 63)
    (ho2_lt : off2.toNat < 2 ^ 63)
    (ho1_ge : 2 ^ 63 + Arm64.USER_VA_LIMIT ≤ off1.toNat) :
    Arm64.AddWithCarry64 (off1 - base) (base + off2) false =
      Arm64.AddWithCarry64 off1 off2 false := by
  unfold Arm64.AddWithCarry64
  have hlim_lt : Arm64.USER_VA_LIMIT < 2 ^ 63 := by unfold Arm64.USER_VA_LIMIT; omega
  have ho1_lt := off1.isLt
  have ha_sub : (off1 - base).toNat = off1.toNat - base.toNat := by
    rw [BitVec.toNat_sub]; omega
  have ha_ge : 2 ^ 63 ≤ (off1 - base).toNat := by omega
  have ho1_ge' : 2 ^ 63 ≤ off1.toNat := by omega
  have husum :
      (0#65 + ((base + off2).zeroExtend 65 + (off1 - base).zeroExtend 65)) =
      (0#65 + (off2.zeroExtend 65 + off1.zeroExtend 65)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, ha_sub, hb_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hssum :
      (0#65 + ((base + off2).signExtend 65 + (off1 - base).signExtend 65)) =
      (0#65 + (off2.signExtend 65 + off1.signExtend 65)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      bitvec_toNat_signExtend_65_of_lt hb_lt,
      bitvec_toNat_signExtend_65_of_ge ha_ge,
      bitvec_toNat_signExtend_65_of_lt ho2_lt,
      bitvec_toNat_signExtend_65_of_ge ho1_ge', ha_sub, hb_add]
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [Bool.false_eq_true, ↓reduceIte, husum, hssum]

private theorem addWithCarry64_negRelPtr_zero_add_relPtr {base off2 : BitVec 64}
    (hbase_pos : 0 < base.toNat)
    (hb_add : (base + off2).toNat = base.toNat + off2.toNat)
    (hb_lt : (base + off2).toNat < 2 ^ 63) :
    Arm64.AddWithCarry64 (0#64 - base) (base + off2) false =
      (off2, ⟨false, off2 == 0#64, true, false⟩) := by
  unfold Arm64.AddWithCarry64
  simp only [Bool.false_eq_true, ↓reduceIte]
  have ha_sub : (0#64 - base).toNat = 2 ^ 64 - base.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have ha_ge : 2 ^ 63 ≤ (0#64 - base).toNat := by omega
  have husum :
      (0#65 + ((base + off2).zeroExtend 65 + (0#64 - base).zeroExtend 65)).toNat =
        2 ^ 64 + off2.toNat := by
    simp only [BitVec.zeroExtend]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      ha_sub, hb_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres : (0#65 + ((base + off2).zeroExtend 65 + (0#64 - base).zeroExtend 65)).truncate 64 = off2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, husum]
    omega
  have hssum :
      (0#65 + ((base + off2).signExtend 65 + (0#64 - base).signExtend 65)).toNat = off2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      bitvec_toNat_signExtend_65_of_lt hb_lt,
      bitvec_toNat_signExtend_65_of_ge ha_ge, ha_sub, hb_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hn : off2.msb = false := bitvec_msb_false_of_toNat_lt (by omega)
  have hc : (0#65 + ((base + off2).zeroExtend 65 + (0#64 - base).zeroExtend 65)).msb = true :=
    bitvec_msb_true_of_toNat_ge (by omega)
  have hsm : (0#65 + ((base + off2).signExtend 65 + (0#64 - base).signExtend 65)).msb = false :=
    bitvec_msb_false_of_toNat_lt (by omega)
  rw [hres, hn, hc, hsm]; rfl

private theorem addWithCarry64_add_val (x y : BitVec 64) :
    (Arm64.AddWithCarry64 x y false).1 = x + y := by
  unfold Arm64.AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

private theorem addWithCarry64_sub_val (x y : BitVec 64) :
    (Arm64.AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold Arm64.AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend]
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem addWithCarry32_add_val (x y : BitVec 32) :
    (Arm64.AddWithCarry32 x y false).1 = x + y := by
  unfold Arm64.AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

private theorem addWithCarry32_sub_val (x y : BitVec 32) :
    (Arm64.AddWithCarry32 x (~~~y) true).1 = x - y := by
  unfold Arm64.AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend]
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem evalAddSub_self_sub (w : Arm64.Width) (op : Arm64.AddSubOp)
    (hsub : addSubIsSub op = true) (x : BitVec 64) :
    Arm64.evalAddSub w op x x none =
      (0#64, if addSubSetsFlags op then some ⟨false, true, true, false⟩ else none) := by
  cases op with
  | ADD | ADDS => simp [addSubIsSub] at hsub
  | SUB | SUBS =>
    cases w with
    | W32 =>
      simp only [Arm64.evalAddSub, Arm64.AddWithCarry32, addSubSetsFlags, ↓reduceIte]
      have husum :
          (1#33 + ((~~~(x.truncate 32)).zeroExtend 33 + (x.truncate 32).zeroExtend 33)) =
            BitVec.ofNat 33 (2 ^ 32) := by
        apply BitVec.eq_of_toNat_eq
        have hx := (x.truncate 32).isLt
        simp only [BitVec.zeroExtend]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_not]
        simp only [BitVec.toNat_ofNat]
        omega
      have hssum :
          (1#33 + ((~~~(x.truncate 32)).signExtend 33 + (x.truncate 32).signExtend 33)) = 0#33 := by
        apply BitVec.eq_of_toNat_eq
        have hx := (x.truncate 32).isLt
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_signExtend,
          BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not]
        simp only [BitVec.toNat_ofNat, BitVec.msb_not]
        cases (x.truncate 32).msb <;> simp <;> omega
      rw [husum, hssum]
      decide
    | W64 =>
      simp only [Arm64.evalAddSub, Arm64.AddWithCarry64, addSubSetsFlags, ↓reduceIte]
      have husum : (1#65 + ((~~~x).zeroExtend 65 + x.zeroExtend 65)) = BitVec.ofNat 65 (2 ^ 64) := by
        apply BitVec.eq_of_toNat_eq
        have hx := x.isLt
        simp only [BitVec.zeroExtend]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_not]
        simp only [BitVec.toNat_ofNat]
        omega
      have hssum : (1#65 + ((~~~x).signExtend 65 + x.signExtend 65)) = 0#65 := by
        apply BitVec.eq_of_toNat_eq
        have hx := x.isLt
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_signExtend,
          BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not]
        simp only [BitVec.toNat_ofNat, BitVec.msb_not]
        cases x.msb <;> simp <;> omega
      rw [husum, hssum]
      decide

private theorem evalAddSub_rhs_zero_noFlags (w : Arm64.Width) (op : Arm64.AddSubOp)
    (hnf : addSubSetsFlags op = false) {x y : BitVec 64} (hy : isZeroAtWidth w y = true) :
    Arm64.evalAddSub w op x y none =
      (match w with | .W32 => (x.truncate 32).zeroExtend 64 | .W64 => x, none) := by
  cases op with
  | ADDS | SUBS => simp [addSubSetsFlags] at hnf
  | ADD =>
    cases w with
    | W32 =>
      simp only [isZeroAtWidth, beq_iff_eq] at hy
      simp [Arm64.evalAddSub, hy]
    | W64 =>
      simp only [isZeroAtWidth, beq_iff_eq] at hy
      simp [Arm64.evalAddSub, hy]
  | SUB =>
    cases w with
    | W32 =>
      simp only [isZeroAtWidth, beq_iff_eq] at hy
      simp only [Arm64.evalAddSub, ↓reduceIte, Bool.false_eq_true, hy]
      rw [addWithCarry32_sub_val, BitVec.sub_zero]
    | W64 =>
      simp only [isZeroAtWidth, beq_iff_eq] at hy
      simp only [Arm64.evalAddSub, ↓reduceIte, Bool.false_eq_true, hy]
      rw [addWithCarry64_sub_val, BitVec.sub_zero]

private theorem evalAddSub_lhs_zero_add (w : Arm64.Width) {x y : BitVec 64}
    (hx : isZeroAtWidth w x = true) :
    Arm64.evalAddSub w .ADD x y none =
      (match w with | .W32 => (y.truncate 32).zeroExtend 64 | .W64 => y, none) := by
  cases w with
  | W32 =>
    simp only [isZeroAtWidth, beq_iff_eq] at hx
    simp [Arm64.evalAddSub, hx]
  | W64 =>
    simp only [isZeroAtWidth, beq_iff_eq] at hx
    simp [Arm64.evalAddSub, hx]

private theorem truncate_extractLsb_0_64_32 (v : BitVec 128) :
    (v.extractLsb' 0 64).truncate 32 = v.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem truncate_eq_extractLsb_0_64 (v : BitVec 128) :
    v.truncate 64 = v.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.extractLsb']

private theorem zeroExtend128_eq_append (x : BitVec 64) :
    x.zeroExtend 128 = 0#64 ++ x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  split
  · rfl
  · rename_i hge
    simp [BitVec.getLsbD_of_ge _ _ (show 64 ≤ i by omega)]

private theorem zeroExtend128_32_eq_append (x : BitVec 32) :
    x.zeroExtend 128 = 0#64 ++ x.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  split
  · rename_i hlt; simp [hlt]
  · rename_i hge
    simp [BitVec.getLsbD_of_ge _ _ (show 32 ≤ i by omega)]

private theorem extractLsb_0_64_append (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extractLsb_64_64_append (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, BitVec.getLsbD_append]
  simp [show ¬(64 + i < 64) by omega]

private theorem regTag_lo8_eq_of_byte0_conc {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (ht : t.agrees ρ c a) (hb0 : (t.byteTag 0).isConc = true) :
    a.truncate 8 = c.truncate 8 := by
  have h0 := RegTag.agrees_byteTag ht (j := 0) (by omega)
  rw [byteTag_eq_conc_of_isConc hb0] at h0
  simp only [ByteTag.agrees] at h0
  apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat h0
  simpa [BitVec.truncate, BitVec.toNat_setWidth, BitVec.extractLsb', BitVec.toNat_ofNat] using hn

private theorem regTag_lo16_eq_of_lo16Conc {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (ht : t.agrees ρ c a) (h16 : regTagLo16Conc t = true) :
    a.truncate 16 = c.truncate 16 := by
  simp only [regTagLo16Conc, Bool.and_eq_true] at h16
  have h0 := RegTag.agrees_byteTag ht (j := 0) (by omega)
  have h1 := RegTag.agrees_byteTag ht (j := 1) (by omega)
  rw [byteTag_eq_conc_of_isConc h16.1] at h0
  rw [byteTag_eq_conc_of_isConc h16.2] at h1
  simp only [ByteTag.agrees] at h0 h1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 8
  · have := congrArg (fun b : BitVec 8 => b.getLsbD i) h0
    simpa [BitVec.getLsbD_extractLsb', hlt] using this
  · have hi' : i - 8 < 8 := by omega
    have := congrArg (fun b : BitVec 8 => b.getLsbD (i - 8)) h1
    simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and] at this
    simpa [show 8 + (i - 8) = i by omega] using this

private theorem regTag_lo32_eq_of_trunc32_conc {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (ht : t.agrees ρ c a) (h32 : t.trunc32.isConc = true) :
    a.truncate 32 = c.truncate 32 := by
  have h := RegTag.agrees_trunc32_zeroExtend ht
  rw [regTag_eq_conc_of_isConc h32] at h
  simp only [RegTag.agrees] at h
  apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at hn
  have h1 : a.toNat % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have h2 : c.toNat % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hn
  simpa [BitVec.toNat_setWidth] using hn

private theorem regTag_hi32_eq_of_hi32Conc {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (ht : t.agrees ρ c a) (hhi : regTagHi32Conc t = true) :
    a >>> 32 = c >>> 32 := by
  simp only [regTagHi32Conc, Bool.and_eq_true] at hhi
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := hhi
  have hb : ∀ j, 4 ≤ j → j < 8 → a.extractLsb' (8 * j) 8 = c.extractLsb' (8 * j) 8 := by
    intro j hj1 hj2
    have hbj := RegTag.agrees_byteTag ht (j := j) hj2
    have hcj : (t.byteTag j).isConc = true := by
      have : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    rw [byteTag_eq_conc_of_isConc hcj] at hbj
    exact hbj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases hlt : i < 32
  · have hj1 : 4 ≤ (i + 32) / 8 := by omega
    have hj2 : (i + 32) / 8 < 8 := by omega
    have hr : (i + 32) % 8 < 8 := Nat.mod_lt _ (by omega)
    have hbit := congrArg (fun b : BitVec 8 => b.getLsbD ((i + 32) % 8)) (hb ((i + 32) / 8) hj1 hj2)
    simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and] at hbit
    have heq : 8 * ((i + 32) / 8) + (i + 32) % 8 = 32 + i := by omega
    simpa [heq] using hbit
  · have hge : 64 ≤ 32 + i := by omega
    simp [BitVec.getLsbD_of_ge _ _ hge]

private theorem getLsbD_mask32 {i : Nat} (hi : i < 64) :
    (0xffffffff#64 : BitVec 64).getLsbD i = decide (i < 32) := by
  have h0 : (0xffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [h0, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem getLsbD_allOnes64 {i : Nat} (hi : i < 64) :
    (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
  have h0 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h0, BitVec.getLsbD_allOnes]
  simp [hi]

private theorem bv64_eq_and_lo32_of_hi_zero {x : BitVec 64} (h : x >>> 32 = 0#64) :
    x &&& 0xffffffff#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, getLsbD_mask32 hi]
  by_cases hlt : i < 32
  · simp [hlt]
  · have hx : x.getLsbD i = false := by
      have hbit := congrArg (fun b : BitVec 64 => b.getLsbD (i - 32)) h
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hbit
      simpa [show 32 + (i - 32) = i by omega] using hbit
    simp [hlt, hx]

private theorem relPtr_low12_bit_eq {base1 base2 off : BitVec 64}
    (h1 : base1.toNat % PAGE_SIZE = 0) (h2 : base2.toNat % PAGE_SIZE = 0)
    {k : Nat} (hk : k < 12) :
    (base2 + off).getLsbD k = (base1 + off).getLsbD k := by
  unfold PAGE_SIZE at h1 h2
  have hmod : ∀ b : BitVec 64, b.toNat % 4096 = 0 → (b + off).toNat % 4096 = off.toNat % 4096 := by
    intro b hb
    rw [BitVec.toNat_add]
    have hdvd : 4096 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hb, Nat.zero_add, Nat.mod_mod]
  have heq : (base2 + off).toNat % 2 ^ 12 = (base1 + off).toNat % 2 ^ 12 := by
    change (base2 + off).toNat % 4096 = (base1 + off).toNat % 4096
    rw [hmod base2 h2, hmod base1 h1]
  rw [BitVec.getLsbD, BitVec.getLsbD]
  have htb : ∀ n : Nat, Nat.testBit n k = Nat.testBit (n % 2 ^ 12) k := by
    intro n; rw [Nat.testBit_mod_two_pow]; simp [hk]
  rw [htb (base2 + off).toNat, htb (base1 + off).toNat, heq]

private theorem byteTag8_get_idsLt {n : Nat} {bs : ByteTag8} (h : bs.idsLt n) (k : Nat) :
    (bs.get k).idsLt n := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact h _ (by omega)
  | _ + 7 => exact h 7 (by omega)

private theorem regTag_byteTag_idsLt {n : Nat} {t : RegTag} (h : t.idsLt n) (k : Nat) :
    (t.byteTag k).idsLt n :=
  byteTag8_get_idsLt (Arm64PartialFastState.RegTag.idsLt_toByteTag8 h) k

private theorem regTagOfFn_idsLt {n : Nat} (f : Nat → ByteTag)
    (hf : ∀ j < 8, (f j).idsLt n) : (regTagOfFn f).idsLt n := by
  apply Arm64PartialFastState.RegTag.idsLt_ofByteTag8
  intro j hj
  match j, hj with
  | 0, _ => exact hf 0 (by omega) | 1, _ => exact hf 1 (by omega)
  | 2, _ => exact hf 2 (by omega) | 3, _ => exact hf 3 (by omega)
  | 4, _ => exact hf 4 (by omega) | 5, _ => exact hf 5 (by omega)
  | 6, _ => exact hf 6 (by omega) | 7, _ => exact hf 7 (by omega)

private theorem regTagOfFn_agrees {ρ : Nat → BitVec 64} {c a : BitVec 64}
    (f : Nat → ByteTag)
    (hf : ∀ j < 8, (f j).agrees ρ (c.extractLsb' (8 * j) 8) (a.extractLsb' (8 * j) 8)) :
    (regTagOfFn f).agrees ρ c a := by
  unfold regTagOfFn
  rw [RegTag.agrees_ofByteTag8_iff]
  intro j hj
  match j, hj with
  | 0, _ => exact hf 0 (by omega) | 1, _ => exact hf 1 (by omega)
  | 2, _ => exact hf 2 (by omega) | 3, _ => exact hf 3 (by omega)
  | 4, _ => exact hf 4 (by omega) | 5, _ => exact hf 5 (by omega)
  | 6, _ => exact hf 6 (by omega) | 7, _ => exact hf 7 (by omega)

private theorem byteTagIsConcVal_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {bSh bRe : BitVec 8} {t : ByteTag}
    (hb : t.agrees ρ bSh bRe) (hc : byteTagIsConcVal ps t = true) :
    bRe = bSh := by
  cases t with
  | conc => exact hb
  | unknown => cases hc
  | relByte id idx off =>
    cases idx with
    | zero =>
      obtain ⟨_, hsh_eq, hre_eq⟩ := hb
      obtain ⟨hsh_al, hre_al⟩ := activeMmap_pageAligned hag hc
      rw [hsh_eq, hre_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.mul_zero,
        Nat.zero_add]
      exact relPtr_low12_bit_eq hsh_al hre_al (by omega)
    | succ _ => cases hc

private theorem byteTag8AllConcVal_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c a : BitVec 64} {bs : ByteTag8}
    (hbs : bs.agrees ρ c a) (hc : byteTag8AllConcVal ps bs = true) :
    a = c := by
  simp only [byteTag8AllConcVal, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hj : k / 8 < 8 := by omega
  have hr : k % 8 < 8 := Nat.mod_lt _ (by omega)
  have hcb : byteTagIsConcVal ps (bs.get (k / 8)) = true := by
    match hq : k / 8, hj with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  have hbyte := byteTagIsConcVal_eq hag (hbs (k / 8) hj) hcb
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and] at hbit
  have hmul : 8 * (k / 8) + k % 8 = k := by omega
  rwa [hmul] at hbit

private theorem regTagOfByteTag8ConcVal_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c a : BitVec 64} {bs : ByteTag8}
    (hbs : bs.agrees ρ c a) :
    (regTagOfByteTag8ConcVal ps bs).agrees ρ c a := by
  unfold regTagOfByteTag8ConcVal
  by_cases hc : byteTag8AllConcVal ps bs = true
  · simp only [hc, ↓reduceIte, RegTag.agrees]
    exact byteTag8AllConcVal_eq hag hbs hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact (RegTag.agrees_ofByteTag8_iff ρ c a bs).mpr hbs

private theorem regTagOfByteTag8ConcVal_idsLt {ps : Arm64PartialFastState} {n : Nat}
    {bs : ByteTag8} (h : bs.idsLt n) :
    (regTagOfByteTag8ConcVal ps bs).idsLt n := by
  unfold regTagOfByteTag8ConcVal
  split
  · trivial
  · exact Arm64PartialFastState.RegTag.idsLt_ofByteTag8 h

private theorem byteTagBitConc_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {bSh bRe : BitVec 8} {t : ByteTag}
    (hb : t.agrees ρ bSh bRe) {bitInByte : Nat} (hbit : bitInByte < 8)
    (hc : byteTagBitConc ps bitInByte t = true) :
    bRe.getLsbD bitInByte = bSh.getLsbD bitInByte := by
  cases t with
  | conc => rw [hb]
  | unknown => cases hc
  | relByte id idx off =>
    obtain ⟨_, hsh_eq, hre_eq⟩ := hb
    cases idx with
    | zero =>
      obtain ⟨hsh_al, hre_al⟩ := activeMmap_pageAligned hag hc
      rw [hsh_eq, hre_eq]
      simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, Nat.mul_zero,
        Nat.zero_add]
      exact relPtr_low12_bit_eq hsh_al hre_al (by omega)
    | succ idx' =>
      cases idx' with
      | zero =>
        simp only [byteTagBitConc, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hsh_al, hre_al⟩ := activeMmap_pageAligned hag hc.2
        rw [hsh_eq, hre_eq]
        simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and]
        exact relPtr_low12_bit_eq hsh_al hre_al (by omega)
      | succ _ => cases hc

private theorem regTagBitConc_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c a : BitVec 64} {t : RegTag}
    (ht : t.agrees ρ c a) {k : Nat} (hok : regTagBitConc ps t k = true) :
    a.getLsbD k = c.getLsbD k := by
  unfold regTagBitConc at hok
  by_cases hge : 64 ≤ k
  · simp [BitVec.getLsbD_of_ge _ _ hge]
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
    have hlt : k < 64 := by omega
    cases t with
    | conc =>
      simp only [RegTag.agrees] at ht
      rw [ht]
    | unknown | negRelPtr _ _ =>
      cases hok
    | relPtr id off =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hc, ha⟩ := ht
      obtain ⟨hsh, hpl⟩ := activeMmap_pageAligned hag hok.2
      rw [hc, ha]
      exact relPtr_low12_bit_eq hsh hpl hok.1
    | bytes bt =>
      have hj : k / 8 < 8 := by omega
      have hr : k % 8 < 8 := Nat.mod_lt _ (by omega)
      have hbit := byteTagBitConc_eq hag (ht (k / 8) hj) hr hok
      simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and] at hbit
      have heq : 8 * (k / 8) + k % 8 = k := by omega
      rwa [heq] at hbit

private theorem regTagBitRangeConc_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c a : BitVec 64} {t : RegTag}
    (ht : t.agrees ρ c a) {lo len : Nat}
    (hc : regTagBitRangeConc ps t lo len = true)
    {k : Nat} (hk1 : lo ≤ k) (hk2 : k < lo + len) :
    a.getLsbD k = c.getLsbD k := by
  induction len generalizing lo with
  | zero => omega
  | succ len' ih =>
    unfold regTagBitRangeConc at hc
    simp only [Bool.and_eq_true] at hc
    by_cases hkeq : k = lo
    · subst hkeq
      exact regTagBitConc_sound hag ht hc.1
    · exact ih hc.2 (by omega) (by omega)

private theorem canResolveBit_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {r : Arm64.Reg} {bitPos : Nat}
    (hok : canResolveBit ps (ps.getGprTag r) bitPos = true) :
    (s.readReg64 r).getLsbD bitPos = (ps.fs.readReg64 r).getLsbD bitPos :=
  regTagBitConc_sound hag (hag.readReg64_agrees r) hok

/-! ### 4.2 Per-Instruction Soundness Lemmas -/

private theorem evalAdrPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {page : Bool} {rd : Arm64.Reg} {offset : BitVec 64}
    (hstep : evalAdrPartial ps page rd offset = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.adr page rd offset) s) := by
  simp only [evalAdrPartial, forceBv64_eq, Option.some.injEq] at hstep
  subst hstep
  simp only [Arm64.execInstPure, hag.pc]
  exact Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setReg64Conc_agrees hag rd _)

private theorem bv64_movk_byte_agrees {ρ : Nat → BitVec 64} {oldSh oldRe : BitVec 64} {tag : RegTag}
    (ha : tag.agrees ρ oldSh oldRe) (imm16 : BitVec 16) {hw : Nat}
    (hhw : hw = 0 ∨ hw = 16 ∨ hw = 32 ∨ hw = 48) :
    let shifted : BitVec 64 := (imm16.zeroExtend 64) <<< hw
    let clearMask := ~~~(0xffff#64 <<< hw)
    let resSh := (oldSh &&& clearMask) ||| shifted
    let resRe := (oldRe &&& clearMask) ||| shifted
    let bs := tag.toByteTag8
    let byteIdx := hw / 8
    let tag' := regTagOfFn fun i => if i == byteIdx || i == byteIdx + 1 then .conc else bs.get i
    tag'.agrees ρ resSh resRe := by
  have hb := RegTag.agrees_toByteTag8 ha
  apply regTagOfFn_agrees
  intro j hj
  have hbit_cm : ∀ k < 64, (~~~(0xffff#64 <<< hw)).getLsbD k = !decide (hw ≤ k ∧ k < hw + 16) := by
    intro k hk
    rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    simp only [hk, decide_true, Bool.true_and]
    by_cases hge : hw ≤ k
    · by_cases hlt : k < hw + 16
      · have hsub : k - hw < 16 := by omega
        have h1 : (0xffff#64 : BitVec 64).getLsbD (k - hw) = true := by
          match k - hw, hsub with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
          | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
          | m + 16, h => exact absurd h (by omega)
        simp [hge, hlt, h1, show ¬ (k < hw) by omega]
      · have hsub : 16 ≤ k - hw := by omega
        have h0 : (0xffff#64 : BitVec 64).getLsbD (k - hw) = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ 16 ≤ 2 ^ (k - hw) := Nat.pow_le_pow_right (by omega) hsub
          have hdiv : 65535 / 2 ^ (k - hw) = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv]
        simp [hge, hlt, h0, show ¬ (k < hw) by omega]
    · simp [hge, show k < hw by omega]
  have hbit_sh : ∀ k < 64, ¬ (hw ≤ k ∧ k < hw + 16) →
      ((imm16.zeroExtend 64) <<< hw).getLsbD k = false := by
    intro k hk hnot
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : hw ≤ k
    · simp only [hk, show ¬ (k < hw) by omega, decide_true, decide_false, Bool.true_and,
        Bool.not_false, BitVec.zeroExtend, BitVec.getLsbD_setWidth, show k - hw < 64 by omega]
      exact BitVec.getLsbD_of_ge imm16 _ (by omega)
    · simp [show k < hw by omega]
  by_cases hhit : (j == hw / 8 || j == hw / 8 + 1) = true
  · simp only [hhit, ↓reduceIte, ByteTag.agrees]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb8
    simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and]
    have hin : hw ≤ 8 * j + b ∧ 8 * j + b < hw + 16 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hhit
      rcases hhw with rfl | rfl | rfl | rfl <;> omega
    rw [hbit_cm (8 * j + b) (by omega)]
    simp [hin]
  · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte]
    have hout : ∀ b < 8, ¬ (hw ≤ 8 * j + b ∧ 8 * j + b < hw + 16) := by
      intro b hb8
      have hhitF := Bool.eq_false_iff.mpr hhit
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hhitF
      rcases hhw with rfl | rfl | rfl | rfl <;> omega
    have hbyte_eq : ∀ v : BitVec 64,
        ((v &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw)).extractLsb' (8 * j) 8 =
        v.extractLsb' (8 * j) 8 := by
      intro v
      apply BitVec.eq_of_getLsbD_eq
      intro b hb8
      simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
        BitVec.getLsbD_or, BitVec.getLsbD_and]
      rw [hbit_cm (8 * j + b) (by omega), hbit_sh (8 * j + b) (by omega) (hout b hb8)]
      simp [hout b hb8]
    rw [hbyte_eq oldSh, hbyte_eq oldRe]
    exact hb j hj

private theorem evalMoveWidePartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.MoveWideOp}
    {rd : Arm64.Reg} {imm16 : BitVec 16} {hw : Nat}
    (hstep : evalMoveWidePartial ps w rd imm16 hw op = some ps') :
    ps'.Agrees ρ (Arm64.execMoveWide w op rd imm16 hw s) := by
  cases op with
  | MOVZ =>
    simp only [evalMoveWidePartial, forceBv64_eq, Option.some.injEq] at hstep
    subst hstep
    simpa [Arm64.execMoveWide] using
      Arm64PartialFastState.advancePc_agrees (setRegByWidthConc_agrees hag w rd _)
  | MOVN =>
    simp only [evalMoveWidePartial, forceBv64_eq, Option.some.injEq] at hstep
    subst hstep
    simpa [Arm64.execMoveWide] using
      Arm64PartialFastState.advancePc_agrees (setRegByWidthConc_agrees hag w rd _)
  | MOVK =>
    simp only [evalMoveWidePartial] at hstep
    by_cases hc : (getRegTagByWidth ps w rd).isConc = true
    · simp only [hc, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
      subst hstep
      have hold := readReg_eq_of_tag_isConc hag hc
      simpa [Arm64.execMoveWide, hold] using
        Arm64PartialFastState.advancePc_agrees (setRegByWidthConc_agrees hag w rd _)
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hhwB : (hw == 0 || hw == 16 || hw == 32 || hw == 48) = true
      · simp only [hhwB, ↓reduceIte, forceBv64_eq] at hstep
        have hhw : hw = 0 ∨ hw = 16 ∨ hw = 32 ∨ hw = 48 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hhwB
          rcases hhwB with ((h0 | h16) | h32) | h48
          · exact Or.inl h0
          · exact Or.inr (Or.inl h16)
          · exact Or.inr (Or.inr (Or.inl h32))
          · exact Or.inr (Or.inr (Or.inr h48))
        let tag' := regTagOfFn fun i =>
          if i == hw / 8 || i == hw / 8 + 1 then .conc else (getRegTagByWidth ps w rd).toByteTag8.get i
        cases hset : setRegByWidthChecked ps w rd
            ((ps.fs.readReg w rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw)) tag' with
        | none =>
          change Option.casesOn (setRegByWidthChecked ps w rd
            ((ps.fs.readReg w rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw)) tag')
            none (fun ps1 => some ps1.advancePc) = some ps' at hstep
          rw [hset] at hstep; cases hstep
        | some ps1 =>
          change Option.casesOn (setRegByWidthChecked ps w rd
            ((ps.fs.readReg w rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw)) tag')
            none (fun ps1 => some ps1.advancePc) = some ps' at hstep
          rw [hset] at hstep; injection hstep with hps'; subst hps'
          have htag' := bv64_movk_byte_agrees (getRegTagByWidth_agrees hag w rd) imm16 hhw
          have hids' : tag'.idsLt ps.nextMmapId := by
            apply regTagOfFn_idsLt
            intro j _
            split
            · trivial
            · exact byteTag8_get_idsLt
                (Arm64PartialFastState.RegTag.idsLt_toByteTag8 (getRegTagByWidth_idsLt hag w rd)) j
          have h1 := setRegByWidthChecked_agrees hag w rd htag' hids' hset
          simpa [Arm64.execMoveWide] using Arm64PartialFastState.advancePc_agrees h1
      · simp only [Bool.eq_false_iff.mpr hhwB, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hset : setRegByWidthChecked ps w rd 0#64 .unknown with
        | none => simp [hset] at hstep
        | some ps1 =>
          simp only [hset, Option.some.injEq] at hstep
          subst hstep
          have h1 := setRegByWidthChecked_agrees hag w rd
            (aval := (s.readReg w rd &&& ~~~(0xffff#64 <<< hw)) ||| ((imm16.zeroExtend 64) <<< hw))
            (tag := .unknown) trivial trivial hset
          simpa [Arm64.execMoveWide] using Arm64PartialFastState.advancePc_agrees h1

private theorem evalAddSubRelPtr64Sub_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (op : Arm64.AddSubOp) (rd : Arm64.Reg)
    (hsub : addSubIsSub op = true)
    {x ax y ay : BitVec 64} {tx ty : RegTag}
    (hx : tx.agrees ρ x ax) (hy : ty.agrees ρ y ay)
    (hix : tx.idsLt ps.nextMmapId) (hiy : ty.idsLt ps.nextMmapId)
    (hstep : evalAddSubRelPtr64Sub ps op rd x tx y ty = some ps') :
    ps'.Agrees ρ
      (let (res, optPs) := Arm64.evalAddSub .W64 op ax ay none
       let s1 := s.writeReg .W64 rd res
       let s2 := match optPs with | some p => s1.setPState p | none => s1
       s2.advancePC) := by
  unfold evalAddSubRelPtr64Sub at hstep
  cases tx with
  | unknown | bytes _ => simp at hstep
  | conc =>
    simp only [RegTag.agrees] at hx
    by_cases hx0 : (x == 0#64) = true
    · simp only [hx0, ↓reduceIte] at hstep
      have hx0' : x = 0#64 := beq_iff_eq.mp hx0
      have hax0 : ax = 0#64 := hx.trans hx0'
      cases ty with
      | conc | unknown | bytes _ => simp at hstep
      | relPtr id off =>
        simp only [forceBv64_eq] at hstep
        cases hset : setRegByWidthChecked ps .W64 rd (0#64 - y) (.negRelPtr id (-off)) with
        | none => rw [hset] at hstep; cases hstep
        | some ps1 =>
          rw [hset] at hstep; injection hstep with hps'; subst hps'
          have htag' : (RegTag.negRelPtr id (-off)).agrees ρ (0#64 - y) (0#64 - ay) := by
            rw [bv64_zero_sub_eq_neg, bv64_zero_sub_eq_neg]
            exact RegTag.agrees_neg_relPtr hy
          have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hiy hset
          cases op with
          | ADD | ADDS => simp [addSubIsSub] at hsub
          | SUB =>
            have hval : Arm64.evalAddSub .W64 .SUB ax ay none = (0#64 - ay, none) := by
              rw [hax0]; simp [Arm64.evalAddSub]
            rw [hval]
            simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
          | SUBS =>
            simp only [addSubSetsFlags, ↓reduceIte]
            by_cases hin : isActiveRelPtrInBounds ps id off = true
            · simp only [hin, ↓reduceIte]
              obtain ⟨_, hmin, hlim, _, _⟩ := activeRelPtrInBounds_bounds hag hin
              have hlo : 0 < ay.toNat := by
                rw [hy.2]; unfold MMAP_MIN_ADDR at hmin; omega
              have hhi : ay.toNat < 2 ^ 63 := by
                rw [hy.2]; unfold Arm64.USER_VA_LIMIT at hlim; omega
              rw [hax0, evalAddSub_subs_zero_relPtr hlo hhi]
              exact Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setPState_agrees h1 _)
            · simp only [hin]
              have hval : (Arm64.evalAddSub .W64 .SUBS ax ay none).1 = 0#64 - ay := by
                rw [hax0]; simp [Arm64.evalAddSub]
              cases hev : Arm64.evalAddSub .W64 .SUBS ax ay none with
              | mk res optPs =>
                have hres : res = 0#64 - ay := by rw [← hval, hev]
                subst hres
                cases optPs with
                | none => simp [Arm64.evalAddSub] at hev
                | some p' =>
                  exact Arm64PartialFastState.advancePc_agrees
                    (Arm64PartialFastState.poisonPState_agrees h1 p')
      | negRelPtr id off =>
        simp only [forceBv64_eq] at hstep
        cases hset : setRegByWidthChecked ps .W64 rd (0#64 - y) (.relPtr id (-off)) with
        | none => rw [hset] at hstep; cases hstep
        | some ps1 =>
          rw [hset] at hstep; injection hstep with hps'; subst hps'
          have htag' : (RegTag.relPtr id (-off)).agrees ρ (0#64 - y) (0#64 - ay) := by
            rw [bv64_zero_sub_eq_neg, bv64_zero_sub_eq_neg]
            exact RegTag.agrees_neg hy
          have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hiy hset
          cases op with
          | ADD | ADDS => simp [addSubIsSub] at hsub
          | SUB =>
            have hval : Arm64.evalAddSub .W64 .SUB ax ay none = (0#64 - ay, none) := by
              rw [hax0]; simp [Arm64.evalAddSub]
            rw [hval]
            simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
          | SUBS =>
            simp only [addSubSetsFlags, ↓reduceIte]
            have hval : (Arm64.evalAddSub .W64 .SUBS ax ay none).1 = 0#64 - ay := by
              rw [hax0]; simp [Arm64.evalAddSub]
            cases hev : Arm64.evalAddSub .W64 .SUBS ax ay none with
            | mk res optPs =>
              have hres : res = 0#64 - ay := by rw [← hval, hev]
              subst hres
              cases optPs with
              | none => simp [Arm64.evalAddSub] at hev
              | some p' =>
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.poisonPState_agrees h1 p')
    · simp [hx0] at hstep
  | relPtr id1 off1 =>
    simp only [RegTag.agrees] at hx
    cases ty with
    | unknown | negRelPtr _ _ | bytes _ => simp at hstep
    | conc =>
      simp only [RegTag.agrees] at hy
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps .W64 rd (x - y) (.relPtr id1 (off1 - y)) with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htag' : (RegTag.relPtr id1 (off1 - y)).agrees ρ (x - y) (ax - ay) := by
          simp only [RegTag.agrees, hx.1, hx.2, hy]
          exact ⟨bv64_add_sub_assoc _ _ _, bv64_add_sub_assoc _ _ _⟩
        have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hix hset
        cases op with
        | ADD | ADDS => simp [addSubIsSub] at hsub
        | SUB =>
          have hval : Arm64.evalAddSub .W64 .SUB ax ay none = (ax - ay, none) := by
            simp [Arm64.evalAddSub]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | SUBS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          by_cases hz : (decide (y.toNat < MMAP_MIN_ADDR) && isActiveRelPtrInBounds ps id1 off1) = true
          · simp only [hz, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
            obtain ⟨hysm, hin⟩ := hz
            obtain ⟨_, hmin, hlim, _, _⟩ := activeRelPtrInBounds_bounds hag hin
            have hlt : ay.toNat < ax.toNat := by rw [hy, hx.2]; omega
            have hhi : ax.toNat < 2 ^ 63 := by rw [hx.2]; unfold Arm64.USER_VA_LIMIT at hlim; omega
            rw [evalAddSub_subs_relPtr_small hlt hhi]
            exact Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setPState_agrees h1 _)
          · simp only [hz]
            have hval : (Arm64.evalAddSub .W64 .SUBS ax ay none).1 = ax - ay := by
              simp [Arm64.evalAddSub]
            cases hev : Arm64.evalAddSub .W64 .SUBS ax ay none with
            | mk res optPs =>
              have hres : res = ax - ay := by rw [← hval, hev]
              subst hres
              cases optPs with
              | none => simp [Arm64.evalAddSub] at hev
              | some p' =>
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.poisonPState_agrees h1 p')
    | relPtr id2 off2 =>
      simp only [RegTag.agrees] at hy
      by_cases hid : (id1 == id2) = true
      · simp only [hid, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
        subst hstep
        have hidEq : id1 = id2 := beq_iff_eq.mp hid
        subst hidEq
        have hdiff : ax - ay = off1 - off2 := by
          rw [hx.2, hy.2]; exact bv64_add_sub_cancel_left _ _ _
        have h1 := setRegByWidthConc_agrees hag .W64 rd (off1 - off2)
        cases op with
        | ADD | ADDS => simp [addSubIsSub] at hsub
        | SUB =>
          have hval : Arm64.evalAddSub .W64 .SUB ax ay none = (off1 - off2, none) := by
            simp [Arm64.evalAddSub, hdiff]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | SUBS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          by_cases hin : (isActiveRelPtrInBounds ps id1 off1 &&
                          isActiveRelPtrInBounds ps id1 off2) = true
          · simp only [hin, ↓reduceIte]
            simp only [Bool.and_eq_true] at hin
            obtain ⟨ha_add, _, ha_lim, ho1_le, _⟩ := activeRelPtrInBounds_bounds hag hin.1
            obtain ⟨hb_add, _, hb_lim, ho2_le, _⟩ := activeRelPtrInBounds_bounds hag hin.2
            have ha_lt : (ρ id1 + off1).toNat < 2 ^ 63 := by
              unfold Arm64.USER_VA_LIMIT at ha_lim; omega
            have hb_lt : (ρ id1 + off2).toNat < 2 ^ 63 := by
              unfold Arm64.USER_VA_LIMIT at hb_lim; omega
            have ho1_lt : off1.toNat < 2 ^ 63 := by unfold MAX_MMAP_LEN at ho1_le; omega
            have ho2_lt : off2.toNat < 2 ^ 63 := by unfold MAX_MMAP_LEN at ho2_le; omega
            have hawc := addWithCarry64_relPtr_sub_same ha_add hb_add ha_lt hb_lt ho1_lt ho2_lt
            have hev : Arm64.evalAddSub .W64 .SUBS ax ay none =
                (off1 - off2, some (Arm64.AddWithCarry64 off1 (~~~off2) true).2) := by
              simp only [Arm64.evalAddSub, ↓reduceIte, hx.2, hy.2, hawc]
              exact Prod.ext (addWithCarry64_sub_val off1 off2) rfl
            rw [hev]
            simpa [canonPState_eq] using
              Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setPState_agrees h1 _)
          · simp only [hin]
            have hval : (Arm64.evalAddSub .W64 .SUBS ax ay none).1 = off1 - off2 := by
              simp [Arm64.evalAddSub, hdiff]
            cases hev : Arm64.evalAddSub .W64 .SUBS ax ay none with
            | mk res optPs =>
              have hres : res = off1 - off2 := by rw [← hval, hev]
              subst hres
              cases optPs with
              | none => simp [Arm64.evalAddSub] at hev
              | some p' =>
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.poisonPState_agrees h1 p')
      · simp [hid] at hstep
  | negRelPtr id1 off1 =>
    simp only [RegTag.agrees] at hx
    cases ty with
    | unknown | relPtr _ _ | bytes _ => simp at hstep
    | conc =>
      simp only [RegTag.agrees] at hy
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps .W64 rd (x - y) (.negRelPtr id1 (off1 - y)) with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htag' : (RegTag.negRelPtr id1 (off1 - y)).agrees ρ (x - y) (ax - ay) := by
          simp only [RegTag.agrees, hx.1, hx.2, hy]
          exact ⟨bv64_sub_sub_assoc _ _ _, bv64_sub_sub_assoc _ _ _⟩
        have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hix hset
        cases op with
        | ADD | ADDS => simp [addSubIsSub] at hsub
        | SUB =>
          have hval : Arm64.evalAddSub .W64 .SUB ax ay none = (ax - ay, none) := by
            simp [Arm64.evalAddSub]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | SUBS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          have hval : (Arm64.evalAddSub .W64 .SUBS ax ay none).1 = ax - ay := by
            simp [Arm64.evalAddSub]
          cases hev : Arm64.evalAddSub .W64 .SUBS ax ay none with
          | mk res optPs =>
            have hres : res = ax - ay := by rw [← hval, hev]
            subst hres
            cases optPs with
            | none => simp [Arm64.evalAddSub] at hev
            | some p' =>
              exact Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.poisonPState_agrees h1 p')
    | negRelPtr id2 off2 =>
      simp only [RegTag.agrees] at hy
      by_cases hid : (id1 == id2) = true
      · simp only [hid, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
        subst hstep
        have hidEq : id1 = id2 := beq_iff_eq.mp hid
        subst hidEq
        have hdiff : ax - ay = off1 - off2 := by
          rw [hx.1, hy.1]; exact bv64_sub_sub_cancel_right _ _ _
        have h1 := setRegByWidthConc_agrees hag .W64 rd (off1 - off2)
        cases op with
        | ADD | ADDS => simp [addSubIsSub] at hsub
        | SUB =>
          have hval : Arm64.evalAddSub .W64 .SUB ax ay none = (off1 - off2, none) := by
            simp [Arm64.evalAddSub, hdiff]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | SUBS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          have hval : (Arm64.evalAddSub .W64 .SUBS ax ay none).1 = off1 - off2 := by
            simp [Arm64.evalAddSub, hdiff]
          cases hev : Arm64.evalAddSub .W64 .SUBS ax ay none with
          | mk res optPs =>
            have hres : res = off1 - off2 := by rw [← hval, hev]
            subst hres
            cases optPs with
            | none => simp [Arm64.evalAddSub] at hev
            | some p' =>
              exact Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.poisonPState_agrees h1 p')
      · simp [hid] at hstep

private theorem evalAddSubRelPtr64Add_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (op : Arm64.AddSubOp) (rd : Arm64.Reg)
    (hsub : addSubIsSub op = false)
    {x ax y ay : BitVec 64} {tx ty : RegTag}
    (hx : tx.agrees ρ x ax) (hy : ty.agrees ρ y ay)
    (hix : tx.idsLt ps.nextMmapId) (hiy : ty.idsLt ps.nextMmapId)
    (hstep : evalAddSubRelPtr64Add ps op rd x tx y ty = some ps') :
    ps'.Agrees ρ
      (let (res, optPs) := Arm64.evalAddSub .W64 op ax ay none
       let s1 := s.writeReg .W64 rd res
       let s2 := match optPs with | some p => s1.setPState p | none => s1
       s2.advancePC) := by
  unfold evalAddSubRelPtr64Add at hstep
  cases tx with
  | unknown | bytes _ => simp at hstep
  | conc =>
    simp only [RegTag.agrees] at hx
    cases ty with
    | conc | unknown | bytes _ => simp at hstep
    | relPtr id off =>
      simp only [RegTag.agrees] at hy
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps .W64 rd (x + y) (.relPtr id (off + x)) with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htag' : (RegTag.relPtr id (off + x)).agrees ρ (x + y) (ax + ay) := by
          simp only [RegTag.agrees, hy.1, hy.2, hx]
          exact ⟨bv64_add_comm_assoc _ _ _, bv64_add_comm_assoc _ _ _⟩
        have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hiy hset
        cases op with
        | SUB | SUBS => simp [addSubIsSub] at hsub
        | ADD =>
          have hval : Arm64.evalAddSub .W64 .ADD ax ay none = (ax + ay, none) := by
            simp [Arm64.evalAddSub]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | ADDS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          by_cases hz : (decide (x.toNat < 2 ^ 63 - Arm64.USER_VA_LIMIT) &&
              isActiveRelPtrInBounds ps id off) = true
          · simp only [hz, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
            obtain ⟨hxsm, hin⟩ := hz
            obtain ⟨_, hmin, hlim, _, _⟩ := activeRelPtrInBounds_bounds hag hin
            have hlo : 0 < ay.toNat := by rw [hy.2]; unfold MMAP_MIN_ADDR at hmin; omega
            have hsum : ay.toNat + ax.toNat < 2 ^ 63 := by
              rw [hy.2, hx]; unfold Arm64.USER_VA_LIMIT at hlim hxsm; omega
            rw [evalAddSub_adds_small_relPtr hlo hsum]
            exact Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setPState_agrees h1 _)
          · simp only [hz]
            have hval : (Arm64.evalAddSub .W64 .ADDS ax ay none).1 = ax + ay := by
              simp [Arm64.evalAddSub]
            cases hev : Arm64.evalAddSub .W64 .ADDS ax ay none with
            | mk res optPs =>
              have hres : res = ax + ay := by rw [← hval, hev]
              subst hres
              cases optPs with
              | none => simp [Arm64.evalAddSub] at hev
              | some p' =>
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.poisonPState_agrees h1 p')
    | negRelPtr id off =>
      simp only [RegTag.agrees] at hy
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps .W64 rd (x + y) (.negRelPtr id (off + x)) with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htag' : (RegTag.negRelPtr id (off + x)).agrees ρ (x + y) (ax + ay) := by
          simp only [RegTag.agrees, hy.1, hy.2, hx]
          exact ⟨bv64_add_sub_comm _ _ _, bv64_add_sub_comm _ _ _⟩
        have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hiy hset
        cases op with
        | SUB | SUBS => simp [addSubIsSub] at hsub
        | ADD =>
          have hval : Arm64.evalAddSub .W64 .ADD ax ay none = (ax + ay, none) := by
            simp [Arm64.evalAddSub]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | ADDS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          have hval : (Arm64.evalAddSub .W64 .ADDS ax ay none).1 = ax + ay := by
            simp [Arm64.evalAddSub]
          cases hev : Arm64.evalAddSub .W64 .ADDS ax ay none with
          | mk res optPs =>
            have hres : res = ax + ay := by rw [← hval, hev]
            subst hres
            cases optPs with
            | none => simp [Arm64.evalAddSub] at hev
            | some p' =>
              exact Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.poisonPState_agrees h1 p')
  | relPtr id1 off1 =>
    simp only [RegTag.agrees] at hx
    cases ty with
    | unknown | relPtr _ _ | bytes _ => simp at hstep
    | conc =>
      simp only [RegTag.agrees] at hy
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps .W64 rd (x + y) (.relPtr id1 (off1 + y)) with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htag' : (RegTag.relPtr id1 (off1 + y)).agrees ρ (x + y) (ax + ay) := by
          simp only [RegTag.agrees, hx.1, hx.2, hy]
          exact ⟨bv64_add_assoc_right _ _ _, bv64_add_assoc_right _ _ _⟩
        have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hix hset
        cases op with
        | SUB | SUBS => simp [addSubIsSub] at hsub
        | ADD =>
          have hval : Arm64.evalAddSub .W64 .ADD ax ay none = (ax + ay, none) := by
            simp [Arm64.evalAddSub]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | ADDS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          by_cases hz : (decide (y.toNat < 2 ^ 63 - Arm64.USER_VA_LIMIT) &&
              isActiveRelPtrInBounds ps id1 off1) = true
          · simp only [hz, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
            obtain ⟨hysm, hin⟩ := hz
            obtain ⟨_, hmin, hlim, _, _⟩ := activeRelPtrInBounds_bounds hag hin
            have hlo : 0 < ax.toNat := by rw [hx.2]; unfold MMAP_MIN_ADDR at hmin; omega
            have hsum : ax.toNat + ay.toNat < 2 ^ 63 := by
              rw [hx.2, hy]; unfold Arm64.USER_VA_LIMIT at hlim hysm; omega
            rw [evalAddSub_adds_relPtr_small hlo hsum]
            exact Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setPState_agrees h1 _)
          · simp only [hz]
            have hval : (Arm64.evalAddSub .W64 .ADDS ax ay none).1 = ax + ay := by
              simp [Arm64.evalAddSub]
            cases hev : Arm64.evalAddSub .W64 .ADDS ax ay none with
            | mk res optPs =>
              have hres : res = ax + ay := by rw [← hval, hev]
              subst hres
              cases optPs with
              | none => simp [Arm64.evalAddSub] at hev
              | some p' =>
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.poisonPState_agrees h1 p')
    | negRelPtr id2 off2 =>
      by_cases hid : (id1 == id2) = true
      · simp only [hid, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
        subst hstep
        have hidEq : id1 = id2 := beq_iff_eq.mp hid
        subst hidEq
        have hsum_eq : ax + ay = off1 + off2 := by
          have h := RegTag.agrees_add_relPtr_negRelPtr hx hy
          simp only [RegTag.agrees, hx.1, hy.2] at h
          rw [h, BitVec.add_comm (shadowBaseOfId id1 + off1), ← BitVec.add_assoc,
            BitVec.sub_add_cancel, BitVec.add_comm]
        have h1 := setRegByWidthConc_agrees hag .W64 rd (off1 + off2)
        cases op with
        | SUB | SUBS => simp [addSubIsSub] at hsub
        | ADD =>
          have hval : Arm64.evalAddSub .W64 .ADD ax ay none = (off1 + off2, none) := by
            simp [Arm64.evalAddSub, hsum_eq]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | ADDS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          by_cases hc1 : (isActiveRelPtrInBounds ps id1 off1 &&
              decide (2 ^ 63 + Arm64.USER_VA_LIMIT ≤ off2.toNat)) = true
          · simp only [hc1, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            obtain ⟨hin, ho2_ge⟩ := hc1
            obtain ⟨ha_add, _, ha_lim, ho1_le, _⟩ := activeRelPtrInBounds_bounds hag hin
            have hbase_le : (ρ id1).toNat ≤ Arm64.USER_VA_LIMIT := by omega
            have ha_lt : (ρ id1 + off1).toNat < 2 ^ 63 := by
              unfold Arm64.USER_VA_LIMIT at ha_lim; omega
            have ho1_lt : off1.toNat < 2 ^ 63 := by unfold MAX_MMAP_LEN at ho1_le; omega
            have hawc : Arm64.AddWithCarry64 ax ay false = Arm64.AddWithCarry64 off2 off1 false := by
              rw [hx.2, hy.1, addWithCarry64_add_comm]
              exact addWithCarry64_negRelPtr_add_relPtr hbase_le ha_add ha_lt ho1_lt ho2_ge
            have hev : Arm64.evalAddSub .W64 .ADDS ax ay none =
                (off1 + off2, some (Arm64.AddWithCarry64 off2 off1 false).2) := by
              simp only [Arm64.evalAddSub, Bool.false_eq_true, ↓reduceIte, hawc]
              exact Prod.ext (by rw [addWithCarry64_add_val, BitVec.add_comm]) rfl
            rw [hev]
            simpa [canonPState_eq] using
              Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setPState_agrees h1 _)
          · simp only [hc1]
            by_cases hc2 : (isActiveRelPtrInBounds ps id1 off1 && (off2 == 0#64)) = true
            · simp only [hc2, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hc2
              obtain ⟨hin, ho2z⟩ := hc2
              subst ho2z
              obtain ⟨ha_add, _, ha_lim, _, hbase_min⟩ := activeRelPtrInBounds_bounds hag hin
              have hbase_pos : 0 < (ρ id1).toNat := by unfold MMAP_MIN_ADDR at hbase_min; omega
              have ha_lt : (ρ id1 + off1).toNat < 2 ^ 63 := by
                unfold Arm64.USER_VA_LIMIT at ha_lim; omega
              have hawc : Arm64.AddWithCarry64 ax ay false =
                  (off1, ⟨false, off1 == 0#64, true, false⟩) := by
                rw [hx.2, hy.1, addWithCarry64_add_comm]
                exact addWithCarry64_negRelPtr_zero_add_relPtr hbase_pos ha_add ha_lt
              have hev : Arm64.evalAddSub .W64 .ADDS ax ay none =
                  (off1 + 0#64, some ⟨false, off1 == 0#64, true, false⟩) := by
                simp only [Arm64.evalAddSub, Bool.false_eq_true, ↓reduceIte, hawc, BitVec.add_zero]
              rw [hev]
              simpa [canonPState_eq] using
                Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setPState_agrees h1 _)
            · simp only [hc2]
              have hval : (Arm64.evalAddSub .W64 .ADDS ax ay none).1 = off1 + off2 := by
                simp [Arm64.evalAddSub, hsum_eq]
              cases hev : Arm64.evalAddSub .W64 .ADDS ax ay none with
              | mk res optPs =>
                have hres : res = off1 + off2 := by rw [← hval, hev]
                subst hres
                cases optPs with
                | none => simp [Arm64.evalAddSub] at hev
                | some p' =>
                  exact Arm64PartialFastState.advancePc_agrees
                    (Arm64PartialFastState.poisonPState_agrees h1 p')
      · simp [hid] at hstep
  | negRelPtr id1 off1 =>
    simp only [RegTag.agrees] at hx
    cases ty with
    | unknown | negRelPtr _ _ | bytes _ => simp at hstep
    | conc =>
      simp only [RegTag.agrees] at hy
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps .W64 rd (x + y) (.negRelPtr id1 (off1 + y)) with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htag' : (RegTag.negRelPtr id1 (off1 + y)).agrees ρ (x + y) (ax + ay) := by
          simp only [RegTag.agrees, hx.1, hx.2, hy]
          exact ⟨bv64_sub_add_assoc _ _ _, bv64_sub_add_assoc _ _ _⟩
        have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hix hset
        cases op with
        | SUB | SUBS => simp [addSubIsSub] at hsub
        | ADD =>
          have hval : Arm64.evalAddSub .W64 .ADD ax ay none = (ax + ay, none) := by
            simp [Arm64.evalAddSub]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | ADDS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          have hval : (Arm64.evalAddSub .W64 .ADDS ax ay none).1 = ax + ay := by
            simp [Arm64.evalAddSub]
          cases hev : Arm64.evalAddSub .W64 .ADDS ax ay none with
          | mk res optPs =>
            have hres : res = ax + ay := by rw [← hval, hev]
            subst hres
            cases optPs with
            | none => simp [Arm64.evalAddSub] at hev
            | some p' =>
              exact Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.poisonPState_agrees h1 p')
    | relPtr id2 off2 =>
      by_cases hid : (id1 == id2) = true
      · simp only [hid, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
        subst hstep
        have hidEq : id1 = id2 := beq_iff_eq.mp hid
        subst hidEq
        have hsum_eq : ax + ay = off1 + off2 := by
          have h := RegTag.agrees_add_negRelPtr_relPtr hx hy
          simp only [RegTag.agrees, hx.2, hy.1] at h
          rw [h, ← BitVec.add_assoc, BitVec.sub_add_cancel]
        have h1 := setRegByWidthConc_agrees hag .W64 rd (off1 + off2)
        cases op with
        | SUB | SUBS => simp [addSubIsSub] at hsub
        | ADD =>
          have hval : Arm64.evalAddSub .W64 .ADD ax ay none = (off1 + off2, none) := by
            simp [Arm64.evalAddSub, hsum_eq]
          rw [hval]
          simpa [addSubSetsFlags] using Arm64PartialFastState.advancePc_agrees h1
        | ADDS =>
          simp only [addSubSetsFlags, ↓reduceIte]
          by_cases hc1 : (isActiveRelPtrInBounds ps id1 off2 &&
              decide (2 ^ 63 + Arm64.USER_VA_LIMIT ≤ off1.toNat)) = true
          · simp only [hc1, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            obtain ⟨hin, ho1_ge⟩ := hc1
            obtain ⟨hb_add, _, hb_lim, ho2_le, _⟩ := activeRelPtrInBounds_bounds hag hin
            have hbase_le : (ρ id1).toNat ≤ Arm64.USER_VA_LIMIT := by omega
            have hb_lt : (ρ id1 + off2).toNat < 2 ^ 63 := by
              unfold Arm64.USER_VA_LIMIT at hb_lim; omega
            have ho2_lt : off2.toNat < 2 ^ 63 := by unfold MAX_MMAP_LEN at ho2_le; omega
            have hawc : Arm64.AddWithCarry64 ax ay false = Arm64.AddWithCarry64 off1 off2 false := by
              rw [hx.1, hy.2]
              exact addWithCarry64_negRelPtr_add_relPtr hbase_le hb_add hb_lt ho2_lt ho1_ge
            have hev : Arm64.evalAddSub .W64 .ADDS ax ay none =
                (off1 + off2, some (Arm64.AddWithCarry64 off1 off2 false).2) := by
              simp only [Arm64.evalAddSub, Bool.false_eq_true, ↓reduceIte, hawc]
              exact Prod.ext (addWithCarry64_add_val off1 off2) rfl
            rw [hev]
            simpa [canonPState_eq] using
              Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setPState_agrees h1 _)
          · simp only [hc1]
            by_cases hc2 : (isActiveRelPtrInBounds ps id1 off2 && (off1 == 0#64)) = true
            · simp only [hc2, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hc2
              obtain ⟨hin, ho1z⟩ := hc2
              subst ho1z
              obtain ⟨hb_add, _, hb_lim, _, hbase_min⟩ := activeRelPtrInBounds_bounds hag hin
              have hbase_pos : 0 < (ρ id1).toNat := by unfold MMAP_MIN_ADDR at hbase_min; omega
              have hb_lt : (ρ id1 + off2).toNat < 2 ^ 63 := by
                unfold Arm64.USER_VA_LIMIT at hb_lim; omega
              have hawc : Arm64.AddWithCarry64 ax ay false =
                  (off2, ⟨false, off2 == 0#64, true, false⟩) := by
                rw [hx.1, hy.2]
                exact addWithCarry64_negRelPtr_zero_add_relPtr hbase_pos hb_add hb_lt
              have hev : Arm64.evalAddSub .W64 .ADDS ax ay none =
                  (0#64 + off2, some ⟨false, off2 == 0#64, true, false⟩) := by
                simp only [Arm64.evalAddSub, Bool.false_eq_true, ↓reduceIte, hawc, BitVec.zero_add]
              rw [hev]
              simpa [canonPState_eq] using
                Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setPState_agrees h1 _)
            · simp only [hc2]
              have hval : (Arm64.evalAddSub .W64 .ADDS ax ay none).1 = off1 + off2 := by
                simp [Arm64.evalAddSub, hsum_eq]
              cases hev : Arm64.evalAddSub .W64 .ADDS ax ay none with
              | mk res optPs =>
                have hres : res = off1 + off2 := by rw [← hval, hev]
                subst hres
                cases optPs with
                | none => simp [Arm64.evalAddSub] at hev
                | some p' =>
                  exact Arm64PartialFastState.advancePc_agrees
                    (Arm64PartialFastState.poisonPState_agrees h1 p')
      · simp [hid] at hstep

private theorem evalAddSubRelPtr64_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (op : Arm64.AddSubOp) (rd : Arm64.Reg)
    {x ax y ay : BitVec 64} {tx ty : RegTag}
    (hx : tx.agrees ρ x ax) (hy : ty.agrees ρ y ay)
    (hix : tx.idsLt ps.nextMmapId) (hiy : ty.idsLt ps.nextMmapId)
    (hstep : evalAddSubRelPtr64 ps op rd x tx y ty = some ps') :
    ps'.Agrees ρ
      (let (res, optPs) := Arm64.evalAddSub .W64 op ax ay none
       let s1 := s.writeReg .W64 rd res
       let s2 := match optPs with | some p => s1.setPState p | none => s1
       s2.advancePC) := by
  unfold evalAddSubRelPtr64 at hstep
  cases hsub : addSubIsSub op
  · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hstep
    exact evalAddSubRelPtr64Add_sound hag op rd hsub hx hy hix hiy hstep
  · simp only [hsub, ↓reduceIte] at hstep
    exact evalAddSubRelPtr64Sub_sound hag op rd hsub hx hy hix hiy hstep

private theorem evalAddSubCore_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (op : Arm64.AddSubOp)
    (rd : Arm64.Reg) {x ax y ay : BitVec 64} {tx ty : RegTag} {sameSrc : Bool}
    (hx : tx.agrees ρ x ax) (hy : ty.agrees ρ y ay)
    (hix : tx.idsLt ps.nextMmapId) (hiy : ty.idsLt ps.nextMmapId)
    (hsame : sameSrc = true → ax = ay)
    (hstep : evalAddSubCore ps w op rd x tx y ty sameSrc = some ps') :
    ps'.Agrees ρ
      (let (res, optPs) := Arm64.evalAddSub w op ax ay none
       let s1 := s.writeReg w rd res
       let s2 := match optPs with | some p => s1.setPState p | none => s1
       s2.advancePC) := by
  unfold evalAddSubCore at hstep
  split at hstep
  · -- both concrete
    rename_i hcc
    simp only [Bool.and_eq_true] at hcc
    rw [regTag_eq_conc_of_isConc hcc.1] at hx
    rw [regTag_eq_conc_of_isConc hcc.2] at hy
    simp only [RegTag.agrees] at hx hy
    simp only [forceBv64_eq, Option.some.injEq] at hstep
    subst hstep
    rw [hx, hy]
    cases hev : Arm64.evalAddSub w op x y none with
    | mk res optPs =>
      simp only
      exact Arm64PartialFastState.advancePc_agrees
        (applyOptPState_agrees (setRegByWidthConc_agrees hag w rd res) optPs)
  · split at hstep
    · -- sameSrc && sub
      rename_i hss
      simp only [Bool.and_eq_true] at hss
      simp only [Option.some.injEq] at hstep
      subst hstep
      rw [← hsame hss.1, evalAddSub_self_sub w op hss.2 ax]
      have h1 := setRegByWidthConc_agrees hag w rd 0#64
      cases hsf : addSubSetsFlags op
      · simpa [hsf] using Arm64PartialFastState.advancePc_agrees h1
      · simpa [hsf] using Arm64PartialFastState.advancePc_agrees
          (Arm64PartialFastState.setPState_agrees h1 _)
    · split at hstep
      · -- !setFlags && y = 0
        rename_i hyz
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hyz
        obtain ⟨⟨hnf, hyc⟩, hy0⟩ := hyz
        rw [regTag_eq_conc_of_isConc hyc] at hy
        simp only [RegTag.agrees] at hy
        cases hset : setRegByWidthChecked ps w rd x tx with
        | none => simp [hset] at hstep
        | some ps1 =>
          simp only [hset, Option.some.injEq] at hstep
          subst hstep
          rw [evalAddSub_rhs_zero_noFlags w op hnf (by rw [hy]; exact hy0)]
          have h1 := setRegByWidthChecked_agrees hag w rd hx hix hset
          cases w with
          | W32 =>
            have htr : (((ax.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
                (ax.truncate 32).zeroExtend 64 := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
            simpa [Arm64.CpuState.writeReg, htr] using
              Arm64PartialFastState.advancePc_agrees h1
          | W64 => exact Arm64PartialFastState.advancePc_agrees h1
      · split at hstep
        · -- !setFlags && ADD && x = 0
          rename_i hxz
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxz
          obtain ⟨⟨⟨hnf, hns⟩, hxc⟩, hx0⟩ := hxz
          rw [regTag_eq_conc_of_isConc hxc] at hx
          simp only [RegTag.agrees] at hx
          cases op with
          | ADDS | SUBS => simp [addSubSetsFlags] at hnf
          | SUB => simp [addSubIsSub] at hns
          | ADD =>
            cases hset : setRegByWidthChecked ps w rd y ty with
            | none => simp [hset] at hstep
            | some ps1 =>
              simp only [hset, Option.some.injEq] at hstep
              subst hstep
              rw [evalAddSub_lhs_zero_add w (by rw [hx]; exact hx0)]
              have h1 := setRegByWidthChecked_agrees hag w rd hy hiy hset
              cases w with
              | W32 =>
                have htr : (((ay.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
                    (ay.truncate 32).zeroExtend 64 := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
                simpa [Arm64.CpuState.writeReg, htr] using
                  Arm64PartialFastState.advancePc_agrees h1
              | W64 => exact Arm64PartialFastState.advancePc_agrees h1
        · -- relPtr64 or unknown fallback
          cases hrel : widthCases none (evalAddSubRelPtr64 ps op rd x tx y ty) w with
          | some psRel =>
            simp only [hrel, Option.some.injEq] at hstep
            subst hstep
            cases w with
            | W32 => simp [widthCases] at hrel
            | W64 => exact evalAddSubRelPtr64_sound hag op rd hx hy hix hiy hrel
          | none =>
            simp only [hrel] at hstep
            cases hset : setRegByWidthChecked ps w rd 0#64 .unknown with
            | none => simp [hset] at hstep
            | some ps1 =>
              simp only [hset, Option.some.injEq] at hstep
              subst hstep
              cases hev : Arm64.evalAddSub w op ax ay none with
              | mk res optPs =>
                have h1 := setRegByWidthChecked_agrees hag w rd
                  (aval := res) (tag := .unknown) trivial trivial hset
                cases hsf : addSubSetsFlags op
                · have hnone : optPs = none := by
                    cases op <;> cases w <;> simp [addSubSetsFlags, Arm64.evalAddSub] at hsf hev
                    all_goals exact hev.2.symm
                  subst hnone
                  simpa [hsf] using Arm64PartialFastState.advancePc_agrees h1
                · cases optPs with
                  | none =>
                    cases op <;> cases w <;> simp [addSubSetsFlags, Arm64.evalAddSub] at hsf hev
                  | some p' =>
                    simpa [hsf] using Arm64PartialFastState.advancePc_agrees
                      (Arm64PartialFastState.poisonPState_agrees h1 p')

private theorem shiftVal_LSL_zero (w : Arm64.Width) (v : BitVec 64) :
    Arm64.shiftVal w v .LSL 0 =
      (match w with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v) := by
  cases w <;> simp [Arm64.shiftVal, Arm64.shift32, Arm64.shift64]

private theorem shiftIsLsl_iff (sh : Arm64.ShiftType) : shiftIsLsl sh = true ↔ sh = .LSL := by
  cases sh <;> simp [shiftIsLsl]

private theorem shiftIsLsr_iff (sh : Arm64.ShiftType) : shiftIsLsr sh = true ↔ sh = .LSR := by
  cases sh <;> simp [shiftIsLsr]

private theorem bitfieldIsUbfm_iff (op : Arm64.BitfieldOp) :
    bitfieldIsUbfm op = true ↔ op = .UBFM := by
  cases op <;> simp [bitfieldIsUbfm]

private theorem bitfieldIsSbfm_iff (op : Arm64.BitfieldOp) :
    bitfieldIsSbfm op = true ↔ op = .SBFM := by
  cases op <;> simp [bitfieldIsSbfm]

private theorem bitfieldIsBfm_iff (op : Arm64.BitfieldOp) :
    bitfieldIsBfm op = true ↔ op = .BFM := by
  cases op <;> simp [bitfieldIsBfm]

private theorem partialShiftTag_idsLt {n : Nat} {w : Arm64.Width} {t resTag : RegTag}
    {shift : Arm64.ShiftType} {amount : Nat}
    (hi : t.idsLt n) (htag : partialShiftTag w t shift amount = some resTag) :
    resTag.idsLt n := by
  unfold partialShiftTag at htag
  dsimp only at htag
  split at htag
  · injection htag with h; subst h; trivial
  · split at htag
    · injection htag with h; subst h
      cases w with
      | W32 => exact Arm64PartialFastState.RegTag.idsLt_trunc32 hi
      | W64 => exact hi
    · split at htag
      · injection htag with h; subst h
        apply regTagOfFn_idsLt; intro j _
        split
        · exact regTag_byteTag_idsLt hi _
        · trivial
      · split at htag
        · injection htag with h; subst h
          apply regTagOfFn_idsLt; intro j _
          split
          · exact regTag_byteTag_idsLt hi _
          · trivial
        · cases htag

private theorem partialShiftTag_sound {ρ : Nat → BitVec 64}
    {w : Arm64.Width} {v av : BitVec 64} {t resTag : RegTag}
    {shift : Arm64.ShiftType} {amount : Nat}
    (hv : t.agrees ρ v av)
    (htag : partialShiftTag w t shift amount = some resTag) :
    resTag.agrees ρ (Arm64.shiftVal w v shift amount) (Arm64.shiftVal w av shift amount) := by
  unfold partialShiftTag at htag
  let nBits := widthCases 32 64 w
  let nBytes := widthCases 4 8 w
  let amt := amount % nBits
  change (if t.isConc then some .conc
    else if amt == 0 then some (widthCases t.trunc32 t w)
    else if shiftIsLsl shift && amt % 8 == 0 then
      some (regTagOfFn fun j =>
        if decide (amt / 8 ≤ j) && decide (j < nBytes) then t.byteTag (j - amt / 8) else .conc)
    else if shiftIsLsr shift && amt % 8 == 0 then
      some (regTagOfFn fun j =>
        if decide (j + amt / 8 < nBytes) then t.byteTag (j + amt / 8) else .conc)
    else none) = some resTag at htag
  by_cases hc : t.isConc = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at htag; subst htag
    rw [regTag_eq_conc_of_isConc hc] at hv
    simp only [RegTag.agrees] at hv ⊢
    rw [hv]
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at htag
    by_cases h0 : (amt == 0) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at htag; subst htag
      have hamt0 : amt = 0 := beq_iff_eq.mp h0
      have hrot0 : ∀ {m : Nat} (x : BitVec m), x.rotateRight 0 = x := fun x => by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
      cases w with
      | W64 =>
        dsimp only [amt, nBits, widthCases] at hamt0
        unfold Arm64.shiftVal Arm64.shift64
        rw [hamt0]
        cases shift <;> simpa [widthCases, hrot0] using hv
      | W32 =>
        dsimp only [amt, nBits, widthCases] at hamt0
        unfold Arm64.shiftVal Arm64.shift32
        rw [hamt0]
        cases shift <;> simpa [widthCases, hrot0] using RegTag.agrees_trunc32_zeroExtend hv
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte] at htag
      by_cases hlsl : (shiftIsLsl shift && amt % 8 == 0) = true
      · simp only [hlsl, ↓reduceIte, Option.some.injEq] at htag; subst htag
        simp only [Bool.and_eq_true, shiftIsLsl_iff, beq_iff_eq] at hlsl
        obtain ⟨rfl, hmod8⟩ := hlsl
        have hreg : ∀ (x : BitVec 64) (j : Nat), j < 8 →
            (Arm64.shiftVal w x .LSL amount).extractLsb' (8 * j) 8 =
              if (decide (amt / 8 ≤ j) && decide (j < nBytes)) = true then
                x.extractLsb' (8 * (j - amt / 8)) 8
              else 0#8 := by
          intro x j hj
          by_cases hband : amt / 8 ≤ j ∧ j < nBytes
          · have hbandT : (decide (amt / 8 ≤ j) && decide (j < nBytes)) = true := by
              simp [hband.1, hband.2]
            simp only [hbandT, ↓reduceIte]
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
            cases w with
            | W64 =>
              dsimp only [amt, nBits, nBytes, widthCases] at hmod8 hband ⊢
              unfold Arm64.shiftVal Arm64.shift64
              have hge : ¬ (8 * j + b < amount % 64) := by omega
              simp only [BitVec.getLsbD_shiftLeft, show 8 * j + b < 64 by omega, decide_true,
                hge, decide_false, Bool.not_false, Bool.true_and]
              congr 1; omega
            | W32 =>
              dsimp only [amt, nBits, nBytes, widthCases] at hmod8 hband ⊢
              unfold Arm64.shiftVal Arm64.shift32
              have hlt32 : 8 * j + b < 32 := by omega
              have hge : ¬ (8 * j + b < amount % 32) := by omega
              simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                show 8 * j + b < 64 by omega, hlt32, decide_true, Bool.true_and,
                BitVec.getLsbD_shiftLeft, hge, decide_false, Bool.not_false,
                show 8 * j + b - amount % 32 < 32 by omega]
              congr 1; omega
          · have hbandF : (decide (amt / 8 ≤ j) && decide (j < nBytes)) = false := by
              by_cases h1 : amt / 8 ≤ j <;> by_cases h2 : j < nBytes
              · exact absurd ⟨h1, h2⟩ hband
              · simp [h1, h2]
              · simp [h1]
              · simp [h1]
            simp only [hbandF, Bool.false_eq_true, ↓reduceIte]
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.getLsbD_zero]
            cases w with
            | W64 =>
              dsimp only [amt, nBits, nBytes, widthCases] at hmod8 hband ⊢
              unfold Arm64.shiftVal Arm64.shift64
              have hlt : 8 * j + b < amount % 64 := by
                have : ¬ (amount % 64 / 8 ≤ j) := fun h1 => hband ⟨h1, hj⟩
                omega
              simp [BitVec.getLsbD_shiftLeft, hlt]
            | W32 =>
              dsimp only [amt, nBits, nBytes, widthCases] at hmod8 hband ⊢
              unfold Arm64.shiftVal Arm64.shift32
              simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                show 8 * j + b < 64 by omega, decide_true, Bool.true_and]
              by_cases hj4 : j < 4
              · have hlt32 : 8 * j + b < 32 := by omega
                have hlt : 8 * j + b < amount % 32 := by
                  have : ¬ (amount % 32 / 8 ≤ j) := fun h1 => hband ⟨h1, hj4⟩
                  omega
                simp [hlt32, hlt]
              · simp [show ¬ (8 * j + b < 32) by omega]
        apply regTagOfFn_agrees
        intro j hj
        rw [hreg v j hj, hreg av j hj]
        by_cases hband : (decide (amt / 8 ≤ j) && decide (j < nBytes)) = true
        · simp only [hband, ↓reduceIte]
          exact RegTag.agrees_byteTag hv (by omega)
        · simp only [Bool.eq_false_iff.mpr hband, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
      · simp only [Bool.eq_false_iff.mpr hlsl, Bool.false_eq_true, ↓reduceIte] at htag
        by_cases hlsr : (shiftIsLsr shift && amt % 8 == 0) = true
        · simp only [hlsr, ↓reduceIte, Option.some.injEq] at htag; subst htag
          simp only [Bool.and_eq_true, shiftIsLsr_iff, beq_iff_eq] at hlsr
          obtain ⟨rfl, hmod8⟩ := hlsr
          have hreg : ∀ (x : BitVec 64) (j : Nat), j < 8 →
              (Arm64.shiftVal w x .LSR amount).extractLsb' (8 * j) 8 =
                if decide (j + amt / 8 < nBytes) = true then
                  x.extractLsb' (8 * (j + amt / 8)) 8
                else 0#8 := by
            intro x j hj
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
            cases w with
            | W64 =>
              dsimp only [amt, nBits, nBytes, widthCases] at hmod8 ⊢
              unfold Arm64.shiftVal Arm64.shift64
              simp only [BitVec.getLsbD_ushiftRight]
              by_cases hlt : j + amount % 64 / 8 < 8
              · simp only [hlt, decide_true, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, Bool.true_and]
                congr 1; omega
              · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
                exact BitVec.getLsbD_of_ge x _ (by omega)
            | W32 =>
              dsimp only [amt, nBits, nBytes, widthCases] at hmod8 ⊢
              unfold Arm64.shiftVal Arm64.shift32
              simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                show 8 * j + b < 64 by omega, decide_true, Bool.true_and]
              by_cases hlt : j + amount % 32 / 8 < 4
              · simp only [hlt, decide_true, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, Bool.true_and,
                  BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
                  show amount % 32 + (8 * j + b) < 32 by omega]
                congr 1; omega
              · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero,
                  BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
                  show ¬ (amount % 32 + (8 * j + b) < 32) by omega, decide_false, Bool.false_and]
          apply regTagOfFn_agrees
          intro j hj
          rw [hreg v j hj, hreg av j hj]
          by_cases hlt : decide (j + amt / 8 < nBytes) = true
          · simp only [hlt, ↓reduceIte]
            have hlt' : j + amt / 8 < 8 := by
              have := of_decide_eq_true hlt
              cases w <;> dsimp only [nBytes, widthCases] at this <;> omega
            exact RegTag.agrees_byteTag hv hlt'
          · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
        · simp only [Bool.eq_false_iff.mpr hlsr, Bool.false_eq_true, ↓reduceIte] at htag
          cases htag

private theorem evalShiftOperand_sound {ρ : Nat → BitVec 64} {n : Nat}
    (w : Arm64.Width) {v av : BitVec 64} {t : RegTag}
    (hv : t.agrees ρ v av) (hi : t.idsLt n)
    (_hw : w = .W32 → av = (av.truncate 32).zeroExtend 64)
    (shift : Arm64.ShiftType) (amount : Nat) :
    (evalShiftOperand w v t shift amount).2.agrees ρ
      (evalShiftOperand w v t shift amount).1
      (Arm64.shiftVal w av shift amount) ∧
    (evalShiftOperand w v t shift amount).2.idsLt n := by
  unfold evalShiftOperand
  cases htag : partialShiftTag w t shift amount with
  | none => exact ⟨trivial, trivial⟩
  | some tag' =>
    exact ⟨partialShiftTag_sound hv htag, partialShiftTag_idsLt hi htag⟩

private theorem extendVal_eq_of_concrete {ρ : Nat → BitVec 64} {v av : BitVec 64} {t : RegTag}
    (hv : t.agrees ρ v av) (w : Arm64.Width) (ext : Arm64.ExtendType) (amount : Nat)
    (hc : extendOperandConcrete w t ext = true) :
    Arm64.extendVal w av ext amount = Arm64.extendVal w v ext amount := by
  cases ext with
  | UXTB | SXTB =>
    have h8 := regTag_lo8_eq_of_byte0_conc hv hc
    simp [Arm64.extendVal, h8]
  | UXTH | SXTH =>
    have h16 := regTag_lo16_eq_of_lo16Conc hv hc
    simp [Arm64.extendVal, h16]
  | UXTW | SXTW =>
    have h32 := regTag_lo32_eq_of_trunc32_conc hv hc
    simp [Arm64.extendVal, h32]
  | UXTX | SXTX =>
    cases w with
    | W64 =>
      rw [regTag_eq_conc_of_isConc hc] at hv
      simp only [RegTag.agrees] at hv
      rw [hv]
    | W32 =>
      have h32 := regTag_lo32_eq_of_trunc32_conc hv hc
      simp only [Arm64.extendVal]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hmod : av.toNat % 2 ^ 32 = v.toNat % 2 ^ 32 := by
        have := congrArg BitVec.toNat h32
        simpa [BitVec.toNat_setWidth] using this
      have hdvd : 2 ^ 32 ∣ 2 ^ 64 := by decide
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
        Nat.mul_mod, Nat.mul_mod v.toNat, hmod]

private theorem evalExtendOperand_sound {ρ : Nat → BitVec 64} {n : Nat}
    (w : Arm64.Width) {v av : BitVec 64} {t : RegTag}
    (hv : t.agrees ρ v av) (hi : t.idsLt n)
    (ext : Arm64.ExtendType) (amount : Nat) :
    (evalExtendOperand w v t ext amount).2.agrees ρ
      (evalExtendOperand w v t ext amount).1
      (Arm64.extendVal w av ext amount) ∧
    (evalExtendOperand w v t ext amount).2.idsLt n := by
  unfold evalExtendOperand
  split
  · rename_i hc
    exact ⟨by simp [RegTag.agrees, extendVal_eq_of_concrete hv w ext amount hc], trivial⟩
  · split
    · rename_i h0
      have ha0 : amount = 0 := beq_iff_eq.mp h0
      subst ha0
      cases w with
      | W32 =>
        simp only [widthCases]
        split
        · rename_i he
          have heq : Arm64.extendVal .W32 av ext 0 = (av.truncate 32).zeroExtend 64 := by
            simp only [Bool.or_eq_true] at he
            rcases he with (h1 | h1) | h1
            · have := extendType_eq_of_beq h1; subst this
              simp only [Arm64.extendVal, BitVec.shiftLeft_zero]
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
            · have := extendType_eq_of_beq h1; subst this; simp [Arm64.extendVal]
            · have := extendType_eq_of_beq h1; subst this; simp [Arm64.extendVal]
          rw [heq]
          exact ⟨RegTag.agrees_trunc32_zeroExtend hv, Arm64PartialFastState.RegTag.idsLt_trunc32 hi⟩
        · exact ⟨trivial, trivial⟩
      | W64 =>
        simp only [widthCases]
        split
        · rename_i he
          have heq : Arm64.extendVal .W64 av ext 0 = av := by
            simp only [Bool.or_eq_true] at he
            rcases he with h1 | h1
            · have := extendType_eq_of_beq h1; subst this; simp [Arm64.extendVal]
            · have := extendType_eq_of_beq h1; subst this; simp [Arm64.extendVal]
          rw [heq]; exact ⟨hv, hi⟩
        · split
          · rename_i he
            have heq : ext = .UXTW := extendType_eq_of_beq he
            subst heq
            simpa [Arm64.extendVal] using
              And.intro (RegTag.agrees_trunc32_zeroExtend hv)
                (Arm64PartialFastState.RegTag.idsLt_trunc32 hi)
          · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩

private theorem evalLogicalRelPtrMask64_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (hag : ps.Agrees ρ s)
    (op : Arm64.LogicalOp) (rd : Arm64.Reg)
    {x ax mask : BitVec 64} {id : Nat} {off : BitVec 64}
    (hx : (RegTag.relPtr id off).agrees ρ x ax) (hix : id < ps.nextMmapId)
    (hstep : evalLogicalRelPtrMask64 ps op rd x id off mask = some ps') :
    let raw :=
      if logicalIsAnd op then ax &&& mask
      else if logicalIsOr op then ax ||| mask
      else ax ^^^ mask
    let optPs :=
      if logicalSetsFlags op then
        some { n := raw.msb, z := raw == 0#64, c := false, v := false }
      else none
    ps'.Agrees ρ
      ((match optPs with | some p => (s.writeReg .W64 rd raw).setPState p | none => s.writeReg .W64 rd raw).advancePC) := by
  unfold evalLogicalRelPtrMask64 at hstep
  by_cases hact : isActiveMmapId ps id = true
  · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    have halign : ∀ id' off', RegTag.relPtr id off = .relPtr id' off' →
        (shadowBaseOfId id').toNat % PAGE_SIZE = 0 ∧ (ρ id').toNat % PAGE_SIZE = 0 := by
      intro id' off' heq
      injection heq with hid' _
      subst hid'
      exact activeMmap_pageAligned hag hact
    by_cases hand : logicalIsAnd op = true
    · simp only [hand, ↓reduceIte] at hstep
      by_cases hu : ((RegTag.relPtr id off).andImm mask).isUnknown = true
      · simp [hu] at hstep
      · simp only [hu, Bool.false_eq_true, ↓reduceIte, forceBv64_eq] at hstep
        cases hset : setRegByWidthChecked ps .W64 rd (x &&& mask) ((RegTag.relPtr id off).andImm mask) with
        | none => simp [hset] at hstep
        | some ps1 =>
          simp only [hset, Option.some.injEq] at hstep
          subst hstep
          have htag' := RegTag.agrees_andImm (mask := mask) halign hx
          have hids' := regTag_idsLt_andImm (t := .relPtr id off) hix mask
          have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hids' hset
          simp only [hand, ↓reduceIte]
          cases hsf : logicalSetsFlags op
          · simpa [hsf] using Arm64PartialFastState.advancePc_agrees h1
          · simp only [↓reduceIte]
            by_cases hc : ((RegTag.relPtr id off).andImm mask).isConc = true
            · simp only [hc, ↓reduceIte]
              rw [regTag_eq_conc_of_isConc hc] at htag'
              simp only [RegTag.agrees] at htag'
              rw [htag'] at h1 ⊢
              simpa [canonPState_eq] using
                Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setPState_agrees h1 _)
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              by_cases hin : isActiveRelPtrInBounds ps id off = true
              · simp only [hin, ↓reduceIte]
                have htag_eq : (RegTag.relPtr id off).andImm mask = .relPtr id (off &&& mask) := by
                  dsimp only [RegTag.andImm]
                  by_cases hm1 : (mask &&& ~~~0xfff#64 == 0#64) = true
                  · exfalso
                    simp only [RegTag.andImm, hm1, ↓reduceIte, RegTag.isConc] at hc
                    exact hc trivial
                  · by_cases hm2 : ((~~~mask) &&& ~~~0xfff#64 == 0#64) = true
                    · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]
                    · exfalso
                      simp only [RegTag.andImm, hm1, hm2, Bool.false_eq_true, ↓reduceIte, RegTag.isUnknown] at hu
                      exact hu trivial
                rw [htag_eq] at htag'
                obtain ⟨_, ha_eq⟩ := htag'
                obtain ⟨hadd, hmin, hlim, _, hbase_min⟩ := activeRelPtrInBounds_bounds hag hin
                have hoff_le : (off &&& mask).toNat ≤ off.toNat := by
                  rw [BitVec.toNat_and]; exact Nat.and_le_left
                have hlim_lt : Arm64.USER_VA_LIMIT < 2 ^ 63 := by unfold Arm64.USER_VA_LIMIT; omega
                have hsum_nat : (ax &&& mask).toNat = (ρ id).toNat + (off &&& mask).toNat := by
                  rw [ha_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hmsb : (ax &&& mask).msb = false :=
                  bitvec_msb_false_of_toNat_lt (by omega)
                have hnz : ((ax &&& mask) == 0#64) = false := by
                  rw [beq_eq_false_iff_ne]
                  intro hz
                  have := congrArg BitVec.toNat hz
                  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
                  unfold MMAP_MIN_ADDR at hbase_min; omega
                rw [hmsb, hnz]
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setPState_agrees h1 _)
              · simp only [hin, Bool.false_eq_true, ↓reduceIte]
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.poisonPState_agrees h1 _)
    · simp only [hand, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hor : logicalIsOr op = true
      · simp only [hor, ↓reduceIte] at hstep
        by_cases hu : ((RegTag.relPtr id off).orLow12 mask).isUnknown = true
        · simp [hu] at hstep
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, forceBv64_eq] at hstep
          cases hset : setRegByWidthChecked ps .W64 rd (x ||| mask) ((RegTag.relPtr id off).orLow12 mask) with
          | none => simp [hset] at hstep
          | some ps1 =>
            simp only [hset, Option.some.injEq] at hstep
            subst hstep
            have htag' := RegTag.agrees_orLow12 (imm := mask) halign hx
            have hids' := regTag_idsLt_orLow12 (t := .relPtr id off) hix mask
            have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hids' hset
            have hnf : logicalSetsFlags op = false := by cases op <;> simp [logicalIsOr, logicalSetsFlags] at hor ⊢
            simpa [hand, hor, hnf] using Arm64PartialFastState.advancePc_agrees h1
      · simp only [hor, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hu : ((RegTag.relPtr id off).xorLow12 mask).isUnknown = true
        · simp [hu] at hstep
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, forceBv64_eq] at hstep
          cases hset : setRegByWidthChecked ps .W64 rd (x ^^^ mask) ((RegTag.relPtr id off).xorLow12 mask) with
          | none => simp [hset] at hstep
          | some ps1 =>
            simp only [hset, Option.some.injEq] at hstep
            subst hstep
            have htag' := RegTag.agrees_xorLow12 (imm := mask) halign hx
            have hids' := regTag_idsLt_xorLow12 (t := .relPtr id off) hix mask
            have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hids' hset
            have hnf : logicalSetsFlags op = false := by
              cases op <;> simp [logicalIsAnd, logicalIsOr, logicalSetsFlags] at hand hor ⊢
            simpa [hand, hor, hnf] using Arm64PartialFastState.advancePc_agrees h1
  · simp [hact] at hstep

private theorem evalLogical_W64_eq (op : Arm64.LogicalOp) (ax ay : BitVec 64)
    (pOld : Arm64.PState) :
    Arm64.evalLogical .W64 op ax ay pOld =
      (let mask := if logicalIsNegY op then ~~~ay else ay
       let raw :=
         if logicalIsAnd op then ax &&& mask
         else if logicalIsOr op then ax ||| mask
         else ax ^^^ mask
       (raw, if logicalSetsFlags op then some { n := raw.msb, z := raw == 0#64, c := false, v := false } else none)) := by
  cases op <;> rfl

private theorem evalLogicalRelPtr64_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (op : Arm64.LogicalOp) (rd : Arm64.Reg)
    {x ax y ay : BitVec 64} {tx ty : RegTag}
    (hx : tx.agrees ρ x ax) (hy : ty.agrees ρ y ay)
    (hix : tx.idsLt ps.nextMmapId) (hiy : ty.idsLt ps.nextMmapId)
    (hstep : evalLogicalRelPtr64 ps op rd x tx y ty = some ps') :
    ps'.Agrees ρ
      (let (res, optPs) := Arm64.evalLogical .W64 op ax ay s.pstate
       let s1 := s.writeReg .W64 rd res
       let s2 := match optPs with | some p => s1.setPState p | none => s1
       s2.advancePC) := by
  unfold evalLogicalRelPtr64 at hstep
  by_cases hyc : ty.isConc = true
  · simp only [hyc, ↓reduceIte] at hstep
    rw [regTag_eq_conc_of_isConc hyc] at hy
    simp only [RegTag.agrees] at hy
    cases tx with
    | conc | unknown | negRelPtr _ _ | bytes _ => simp at hstep
    | relPtr id off =>
      have hres := evalLogicalRelPtrMask64_sound hag op rd hx hix hstep
      rw [evalLogical_W64_eq, hy]
      exact hres
  · simp only [hyc, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hxc : (tx.isConc && !logicalIsNegY op) = true
    · simp only [hxc, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxc
      rw [regTag_eq_conc_of_isConc hxc.1] at hx
      simp only [RegTag.agrees] at hx
      cases ty with
      | conc | unknown | negRelPtr _ _ | bytes _ => simp at hstep
      | relPtr id off =>
        have hres := evalLogicalRelPtrMask64_sound hag op rd hy hiy hstep
        rw [evalLogical_W64_eq]
        have hcomm :
            (if logicalIsAnd op then ax &&& (if logicalIsNegY op then ~~~ay else ay)
             else if logicalIsOr op then ax ||| (if logicalIsNegY op then ~~~ay else ay)
             else ax ^^^ (if logicalIsNegY op then ~~~ay else ay)) =
            (if logicalIsAnd op then ay &&& x
             else if logicalIsOr op then ay ||| x
             else ay ^^^ x) := by
          rw [hxc.2, hx]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact BitVec.and_comm x ay
          · split
            · exact BitVec.or_comm x ay
            · exact BitVec.xor_comm x ay
        simpa [hcomm] using hres
    · simp only [hxc, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hmvn : (op == .ORN && tx.isConc && x == 0#64) = true
      · simp only [hmvn, ↓reduceIte] at hstep
        simp only [Bool.and_eq_true] at hmvn
        obtain ⟨⟨hop, htxc⟩, hx0⟩ := hmvn
        have := logicalOp_eq_of_beq hop; subst this
        rw [regTag_eq_conc_of_isConc htxc] at hx
        simp only [RegTag.agrees] at hx
        have hax0 : ax = 0#64 := hx.trans (beq_iff_eq.mp hx0)
        cases ty with
        | conc | unknown | bytes _ => simp at hstep
        | relPtr id off =>
          simp only [forceBv64_eq] at hstep
          cases hset : setRegByWidthChecked ps .W64 rd (~~~y) (.negRelPtr id (~~~off)) with
          | none => rw [hset] at hstep; cases hstep
          | some ps1 =>
            rw [hset] at hstep; injection hstep with hps'; subst hps'
            have h1 := setRegByWidthChecked_agrees hag .W64 rd
              (RegTag.agrees_not_relPtr hy) hiy hset
            simpa [Arm64.evalLogical, hax0] using Arm64PartialFastState.advancePc_agrees h1
        | negRelPtr id off =>
          simp only [forceBv64_eq] at hstep
          cases hset : setRegByWidthChecked ps .W64 rd (~~~y) (.relPtr id (~~~off)) with
          | none => rw [hset] at hstep; cases hstep
          | some ps1 =>
            rw [hset] at hstep; injection hstep with hps'; subst hps'
            have h1 := setRegByWidthChecked_agrees hag .W64 rd
              (RegTag.agrees_bitNot hy) hiy hset
            simpa [Arm64.evalLogical, hax0] using Arm64PartialFastState.advancePc_agrees h1
      · simp [hmvn] at hstep

private theorem byteNotTag_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c a : BitVec 8} {t : ByteTag}
    (ht : t.agrees ρ c a) :
    (byteNotTag ps t).agrees ρ (~~~c) (~~~a) := by
  unfold byteNotTag
  by_cases hc : byteTagIsConcVal ps t = true
  · simp only [hc, ↓reduceIte, ByteTag.agrees]
    rw [byteTagIsConcVal_eq hag ht hc]
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]

private theorem byteWiseNot_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c a : BitVec 64} {bs : ByteTag8}
    (hbs : bs.agrees ρ c a) :
    (byteWiseNot ps bs).agrees ρ (~~~c) (~~~a) := by
  have hex_not : ∀ (v : BitVec 64) (j : Nat), j < 8 →
      (~~~v).extractLsb' (8 * j) 8 = ~~~(v.extractLsb' (8 * j) 8) := by
    intro v j hj
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, hb, show 8 * j + b < 64 by omega,
      decide_true, Bool.true_and]
  intro j hj
  rw [hex_not c j hj, hex_not a j hj]
  unfold byteWiseNot
  match j, hj with
  | 0, _ => exact byteNotTag_sound hag (hbs 0 (by omega))
  | 1, _ => exact byteNotTag_sound hag (hbs 1 (by omega))
  | 2, _ => exact byteNotTag_sound hag (hbs 2 (by omega))
  | 3, _ => exact byteNotTag_sound hag (hbs 3 (by omega))
  | 4, _ => exact byteNotTag_sound hag (hbs 4 (by omega))
  | 5, _ => exact byteNotTag_sound hag (hbs 5 (by omega))
  | 6, _ => exact byteNotTag_sound hag (hbs 6 (by omega))
  | 7, _ => exact byteNotTag_sound hag (hbs 7 (by omega))

private theorem byteWiseNot_idsLt {ps : Arm64PartialFastState} {n : Nat} (bs : ByteTag8) :
    (byteWiseNot ps bs).idsLt n := by
  have h1 : ∀ t : ByteTag, (byteNotTag ps t).idsLt n := fun t => by
    unfold byteNotTag; split <;> trivial
  intro j hj
  unfold byteWiseNot
  match j, hj with
  | 0, _ => exact h1 bs.b0 | 1, _ => exact h1 bs.b1 | 2, _ => exact h1 bs.b2 | 3, _ => exact h1 bs.b3
  | 4, _ => exact h1 bs.b4 | 5, _ => exact h1 bs.b5 | 6, _ => exact h1 bs.b6 | 7, _ => exact h1 bs.b7

private theorem byteAndMaskTag_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c a mj : BitVec 8} {t : ByteTag}
    (ht : t.agrees ρ c a) :
    (byteAndMaskTag ps mj t).agrees ρ (c &&& mj) (a &&& mj) := by
  unfold byteAndMaskTag
  by_cases h0 : (mj == 0#8) = true
  · have h0' : mj = 0#8 := beq_iff_eq.mp h0
    simp only [h0, ↓reduceIte]
    rw [h0']
    simp only [BitVec.and_zero, ByteTag.agrees]
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hff : (mj == 0xff#8) = true
    · have hff' : mj = 0xff#8 := beq_iff_eq.mp hff
      have hall1 : ∀ v : BitVec 8, v &&& 0xff#8 = v := fun v => by
        simpa [show (0xff#8 : BitVec 8) = BitVec.allOnes 8 by rfl] using BitVec.and_allOnes (x := v)
      simp only [hff, ↓reduceIte]
      rw [hff', hall1, hall1]
      exact ht
    · simp only [Bool.eq_false_iff.mpr hff, Bool.false_eq_true, ↓reduceIte]
      cases t with
      | conc =>
        simp only [ByteTag.agrees] at ht ⊢; rw [ht]
      | unknown => trivial
      | relByte id idx off =>
        obtain ⟨_, hsh_eq, hre_eq⟩ := ht
        by_cases hidx0 : (idx == 0) = true
        · have hidx0' : idx = 0 := beq_iff_eq.mp hidx0
          subst hidx0'
          simp only [hidx0, ↓reduceIte]
          by_cases hact : isActiveMmapId ps id = true
          · simp only [hact, ↓reduceIte, ByteTag.agrees]
            obtain ⟨hsh_al, hre_al⟩ := activeMmap_pageAligned hag hact
            rw [hsh_eq, hre_eq]
            congr 1
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.mul_zero,
              Nat.zero_add]
            exact relPtr_low12_bit_eq hsh_al hre_al (by omega)
          · simp only [Bool.eq_false_iff.mpr hact, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
        · simp only [Bool.eq_false_iff.mpr hidx0, Bool.false_eq_true, ↓reduceIte]
          by_cases hidx1 : (idx == 1 && (mj &&& 0xf0#8) == 0#8) = true
          · simp only [hidx1, ↓reduceIte]
            by_cases hact : isActiveMmapId ps id = true
            · simp only [hact, ↓reduceIte, ByteTag.agrees]
              simp only [Bool.and_eq_true, beq_iff_eq] at hidx1
              obtain ⟨rfl, hmj_hi⟩ := hidx1
              obtain ⟨hsh_al, hre_al⟩ := activeMmap_pageAligned hag hact
              rw [hsh_eq, hre_eq]
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hk, decide_true,
                Bool.true_and]
              by_cases hk4 : k < 4
              · rw [relPtr_low12_bit_eq hsh_al hre_al (by omega)]
              · have hmj0 : mj.getLsbD k = false := by
                  have hk_bit := congrArg (fun x : BitVec 8 => x.getLsbD k) hmj_hi
                  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hk_bit
                  have hf0 : (0xf0#8 : BitVec 8).getLsbD k = true := by
                    match k, hk, hk4 with | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => decide
                  rw [hf0, Bool.and_true] at hk_bit; exact hk_bit
                simp [hmj0]
            · simp only [Bool.eq_false_iff.mpr hact, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
          · simp only [Bool.eq_false_iff.mpr hidx1, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]

private theorem byteAndMaskTag_idsLt {ps : Arm64PartialFastState} {n : Nat} {mj : BitVec 8}
    {t : ByteTag} (hi : t.idsLt n) : (byteAndMaskTag ps mj t).idsLt n := by
  unfold byteAndMaskTag
  split
  · trivial
  · split
    · exact hi
    · cases t with
      | conc | unknown => trivial
      | relByte id idx off =>
        dsimp only
        split
        · split <;> trivial
        · split
          · split <;> trivial
          · trivial

private theorem byteWiseAndMask_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {bs : ByteTag8} {xSh xRe mask : BitVec 64}
    (h : bs.agrees ρ xSh xRe) :
    (byteWiseAndMask ps bs mask).agrees ρ (xSh &&& mask) (xRe &&& mask) := by
  have hex_and : ∀ (a b : BitVec 64) (j : Nat),
      (a &&& b).extractLsb' (8 * j) 8 = a.extractLsb' (8 * j) 8 &&& b.extractLsb' (8 * j) 8 := by
    intro a b j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_and]
  intro j hj
  rw [hex_and xSh mask j, hex_and xRe mask j]
  unfold byteWiseAndMask
  match j, hj with
  | 0, _ => exact byteAndMaskTag_sound hag (h 0 (by omega))
  | 1, _ => exact byteAndMaskTag_sound hag (h 1 (by omega))
  | 2, _ => exact byteAndMaskTag_sound hag (h 2 (by omega))
  | 3, _ => exact byteAndMaskTag_sound hag (h 3 (by omega))
  | 4, _ => exact byteAndMaskTag_sound hag (h 4 (by omega))
  | 5, _ => exact byteAndMaskTag_sound hag (h 5 (by omega))
  | 6, _ => exact byteAndMaskTag_sound hag (h 6 (by omega))
  | 7, _ => exact byteAndMaskTag_sound hag (h 7 (by omega))

private theorem byteWiseAndMask_idsLt {ps : Arm64PartialFastState} {n : Nat} {bs : ByteTag8}
    (hi : bs.idsLt n) (mask : BitVec 64) : (byteWiseAndMask ps bs mask).idsLt n := by
  intro j hj
  unfold byteWiseAndMask
  match j, hj with
  | 0, _ => exact byteAndMaskTag_idsLt (hi 0 (by omega))
  | 1, _ => exact byteAndMaskTag_idsLt (hi 1 (by omega))
  | 2, _ => exact byteAndMaskTag_idsLt (hi 2 (by omega))
  | 3, _ => exact byteAndMaskTag_idsLt (hi 3 (by omega))
  | 4, _ => exact byteAndMaskTag_idsLt (hi 4 (by omega))
  | 5, _ => exact byteAndMaskTag_idsLt (hi 5 (by omega))
  | 6, _ => exact byteAndMaskTag_idsLt (hi 6 (by omega))
  | 7, _ => exact byteAndMaskTag_idsLt (hi 7 (by omega))

private theorem byteAndTag_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c1 a1 c2 a2 : BitVec 8} {t1 t2 : ByteTag}
    (h1 : t1.agrees ρ c1 a1) (h2 : t2.agrees ρ c2 a2) :
    (byteAndTag ps c1 c2 t1 t2).agrees ρ (c1 &&& c2) (a1 &&& a2) := by
  unfold byteAndTag
  by_cases hc2 : byteTagIsConcVal ps t2 = true
  · simp only [hc2, ↓reduceIte]
    rw [byteTagIsConcVal_eq hag h2 hc2]
    exact byteAndMaskTag_sound hag h1
  · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte]
    by_cases hc1 : byteTagIsConcVal ps t1 = true
    · simp only [hc1, ↓reduceIte]
      rw [byteTagIsConcVal_eq hag h1 hc1, BitVec.and_comm c1 c2, BitVec.and_comm c1 a2]
      exact byteAndMaskTag_sound hag h2
    · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]

private theorem byteAndTag_idsLt {ps : Arm64PartialFastState} {n : Nat} {c1 c2 : BitVec 8}
    {t1 t2 : ByteTag} (hi1 : t1.idsLt n) (hi2 : t2.idsLt n) :
    (byteAndTag ps c1 c2 t1 t2).idsLt n := by
  unfold byteAndTag
  split
  · exact byteAndMaskTag_idsLt hi1
  · split
    · exact byteAndMaskTag_idsLt hi2
    · trivial

private theorem byteWiseAnd_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {bs1 bs2 : ByteTag8} {xSh xRe ySh yRe : BitVec 64}
    (h1 : bs1.agrees ρ xSh xRe) (h2 : bs2.agrees ρ ySh yRe) :
    (byteWiseAnd ps bs1 xSh bs2 ySh).agrees ρ (xSh &&& ySh) (xRe &&& yRe) := by
  have hex_and : ∀ (a b : BitVec 64) (j : Nat),
      (a &&& b).extractLsb' (8 * j) 8 = a.extractLsb' (8 * j) 8 &&& b.extractLsb' (8 * j) 8 := by
    intro a b j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_and]
  intro j hj
  rw [hex_and xSh ySh j, hex_and xRe yRe j]
  unfold byteWiseAnd
  match j, hj with
  | 0, _ => exact byteAndTag_sound hag (h1 0 (by omega)) (h2 0 (by omega))
  | 1, _ => exact byteAndTag_sound hag (h1 1 (by omega)) (h2 1 (by omega))
  | 2, _ => exact byteAndTag_sound hag (h1 2 (by omega)) (h2 2 (by omega))
  | 3, _ => exact byteAndTag_sound hag (h1 3 (by omega)) (h2 3 (by omega))
  | 4, _ => exact byteAndTag_sound hag (h1 4 (by omega)) (h2 4 (by omega))
  | 5, _ => exact byteAndTag_sound hag (h1 5 (by omega)) (h2 5 (by omega))
  | 6, _ => exact byteAndTag_sound hag (h1 6 (by omega)) (h2 6 (by omega))
  | 7, _ => exact byteAndTag_sound hag (h1 7 (by omega)) (h2 7 (by omega))

private theorem byteWiseAnd_idsLt {ps : Arm64PartialFastState} {n : Nat}
    {bs1 bs2 : ByteTag8} (hi1 : bs1.idsLt n) (hi2 : bs2.idsLt n) (xSh ySh : BitVec 64) :
    (byteWiseAnd ps bs1 xSh bs2 ySh).idsLt n := by
  intro j hj
  unfold byteWiseAnd
  match j, hj with
  | 0, _ => exact byteAndTag_idsLt (hi1 0 (by omega)) (hi2 0 (by omega))
  | 1, _ => exact byteAndTag_idsLt (hi1 1 (by omega)) (hi2 1 (by omega))
  | 2, _ => exact byteAndTag_idsLt (hi1 2 (by omega)) (hi2 2 (by omega))
  | 3, _ => exact byteAndTag_idsLt (hi1 3 (by omega)) (hi2 3 (by omega))
  | 4, _ => exact byteAndTag_idsLt (hi1 4 (by omega)) (hi2 4 (by omega))
  | 5, _ => exact byteAndTag_idsLt (hi1 5 (by omega)) (hi2 5 (by omega))
  | 6, _ => exact byteAndTag_idsLt (hi1 6 (by omega)) (hi2 6 (by omega))
  | 7, _ => exact byteAndTag_idsLt (hi1 7 (by omega)) (hi2 7 (by omega))

private theorem byteOrrTag_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c1 a1 c2 a2 : BitVec 8} {t1 t2 : ByteTag}
    (h1 : t1.agrees ρ c1 a1) (h2 : t2.agrees ρ c2 a2) :
    (byteOrrTag ps c1 c2 t1 t2).agrees ρ (c1 ||| c2) (a1 ||| a2) := by
  have hor_ff_l : ∀ v : BitVec 8, 0xff#8 ||| v = 0xff#8 := fun v => by
    simpa [show (0xff#8 : BitVec 8) = BitVec.allOnes 8 by rfl] using BitVec.allOnes_or (x := v)
  have hor_ff_r : ∀ v : BitVec 8, v ||| 0xff#8 = 0xff#8 := fun v => by
    simpa [show (0xff#8 : BitVec 8) = BitVec.allOnes 8 by rfl] using BitVec.or_allOnes (x := v)
  unfold byteOrrTag
  dsimp only
  by_cases h01 : (byteTagIsConcVal ps t1 && c1 == 0#8) = true
  · simp only [h01, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h01
    rw [byteTagIsConcVal_eq hag h1 h01.1, h01.2, BitVec.zero_or, BitVec.zero_or]
    exact h2
  · simp only [Bool.eq_false_iff.mpr h01, Bool.false_eq_true, ↓reduceIte]
    by_cases h02 : (byteTagIsConcVal ps t2 && c2 == 0#8) = true
    · simp only [h02, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h02
      rw [byteTagIsConcVal_eq hag h2 h02.1, h02.2, BitVec.or_zero, BitVec.or_zero]
      exact h1
    · simp only [Bool.eq_false_iff.mpr h02, Bool.false_eq_true, ↓reduceIte]
      by_cases hff : ((byteTagIsConcVal ps t1 && c1 == 0xff#8) ||
          (byteTagIsConcVal ps t2 && c2 == 0xff#8)) = true
      · simp only [hff, ↓reduceIte, ByteTag.agrees]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hff
        rcases hff with ⟨hc1, hb1⟩ | ⟨hc2, hb2⟩
        · rw [byteTagIsConcVal_eq hag h1 hc1, hb1, hor_ff_l, hor_ff_l]
        · rw [byteTagIsConcVal_eq hag h2 hc2, hb2, hor_ff_r, hor_ff_r]
      · simp only [Bool.eq_false_iff.mpr hff, Bool.false_eq_true, ↓reduceIte]
        by_cases hcc : (byteTagIsConcVal ps t1 && byteTagIsConcVal ps t2) = true
        · simp only [hcc, ↓reduceIte, ByteTag.agrees]
          simp only [Bool.and_eq_true] at hcc
          rw [byteTagIsConcVal_eq hag h1 hcc.1, byteTagIsConcVal_eq hag h2 hcc.2]
        · simp only [Bool.eq_false_iff.mpr hcc, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]

private theorem byteOrrTag_idsLt {ps : Arm64PartialFastState} {n : Nat} {c1 c2 : BitVec 8}
    {t1 t2 : ByteTag} (hi1 : t1.idsLt n) (hi2 : t2.idsLt n) :
    (byteOrrTag ps c1 c2 t1 t2).idsLt n := by
  unfold byteOrrTag; dsimp only
  split
  · exact hi2
  · split
    · exact hi1
    · split
      · trivial
      · split <;> trivial

private theorem byteWiseOrr_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {bs1 bs2 : ByteTag8} {xSh xRe ySh yRe : BitVec 64}
    (h1 : bs1.agrees ρ xSh xRe) (h2 : bs2.agrees ρ ySh yRe) :
    (byteWiseOrr ps bs1 xSh bs2 ySh).agrees ρ (xSh ||| ySh) (xRe ||| yRe) := by
  have hex_or : ∀ (a b : BitVec 64) (j : Nat),
      (a ||| b).extractLsb' (8 * j) 8 = a.extractLsb' (8 * j) 8 ||| b.extractLsb' (8 * j) 8 := by
    intro a b j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_or]
  intro j hj
  rw [hex_or xSh ySh j, hex_or xRe yRe j]
  unfold byteWiseOrr
  match j, hj with
  | 0, _ => exact byteOrrTag_sound hag (h1 0 (by omega)) (h2 0 (by omega))
  | 1, _ => exact byteOrrTag_sound hag (h1 1 (by omega)) (h2 1 (by omega))
  | 2, _ => exact byteOrrTag_sound hag (h1 2 (by omega)) (h2 2 (by omega))
  | 3, _ => exact byteOrrTag_sound hag (h1 3 (by omega)) (h2 3 (by omega))
  | 4, _ => exact byteOrrTag_sound hag (h1 4 (by omega)) (h2 4 (by omega))
  | 5, _ => exact byteOrrTag_sound hag (h1 5 (by omega)) (h2 5 (by omega))
  | 6, _ => exact byteOrrTag_sound hag (h1 6 (by omega)) (h2 6 (by omega))
  | 7, _ => exact byteOrrTag_sound hag (h1 7 (by omega)) (h2 7 (by omega))

private theorem byteWiseOrr_idsLt {ps : Arm64PartialFastState} {n : Nat}
    {bs1 bs2 : ByteTag8} (hi1 : bs1.idsLt n) (hi2 : bs2.idsLt n) (xSh ySh : BitVec 64) :
    (byteWiseOrr ps bs1 xSh bs2 ySh).idsLt n := by
  intro j hj
  unfold byteWiseOrr
  match j, hj with
  | 0, _ => exact byteOrrTag_idsLt (hi1 0 (by omega)) (hi2 0 (by omega))
  | 1, _ => exact byteOrrTag_idsLt (hi1 1 (by omega)) (hi2 1 (by omega))
  | 2, _ => exact byteOrrTag_idsLt (hi1 2 (by omega)) (hi2 2 (by omega))
  | 3, _ => exact byteOrrTag_idsLt (hi1 3 (by omega)) (hi2 3 (by omega))
  | 4, _ => exact byteOrrTag_idsLt (hi1 4 (by omega)) (hi2 4 (by omega))
  | 5, _ => exact byteOrrTag_idsLt (hi1 5 (by omega)) (hi2 5 (by omega))
  | 6, _ => exact byteOrrTag_idsLt (hi1 6 (by omega)) (hi2 6 (by omega))
  | 7, _ => exact byteOrrTag_idsLt (hi1 7 (by omega)) (hi2 7 (by omega))

private theorem byteEorTag_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {c1 a1 c2 a2 : BitVec 8} {t1 t2 : ByteTag}
    (h1 : t1.agrees ρ c1 a1) (h2 : t2.agrees ρ c2 a2) :
    (byteEorTag ps c1 c2 t1 t2).agrees ρ (c1 ^^^ c2) (a1 ^^^ a2) := by
  unfold byteEorTag; dsimp only
  by_cases h01 : (byteTagIsConcVal ps t1 && c1 == 0#8) = true
  · simp only [h01, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h01
    rw [byteTagIsConcVal_eq hag h1 h01.1, h01.2, BitVec.zero_xor, BitVec.zero_xor]
    exact h2
  · simp only [Bool.eq_false_iff.mpr h01, Bool.false_eq_true, ↓reduceIte]
    by_cases h02 : (byteTagIsConcVal ps t2 && c2 == 0#8) = true
    · simp only [h02, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h02
      rw [byteTagIsConcVal_eq hag h2 h02.1, h02.2, BitVec.xor_zero, BitVec.xor_zero]
      exact h1
    · simp only [Bool.eq_false_iff.mpr h02, Bool.false_eq_true, ↓reduceIte]
      by_cases hcc : (byteTagIsConcVal ps t1 && byteTagIsConcVal ps t2) = true
      · simp only [hcc, ↓reduceIte, ByteTag.agrees]
        simp only [Bool.and_eq_true] at hcc
        rw [byteTagIsConcVal_eq hag h1 hcc.1, byteTagIsConcVal_eq hag h2 hcc.2]
      · simp only [Bool.eq_false_iff.mpr hcc, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]

private theorem byteEorTag_idsLt {ps : Arm64PartialFastState} {n : Nat} {c1 c2 : BitVec 8}
    {t1 t2 : ByteTag} (hi1 : t1.idsLt n) (hi2 : t2.idsLt n) :
    (byteEorTag ps c1 c2 t1 t2).idsLt n := by
  unfold byteEorTag; dsimp only
  split
  · exact hi2
  · split
    · exact hi1
    · split <;> trivial

private theorem byteWiseEor_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s)
    {bs1 bs2 : ByteTag8} {xSh xRe ySh yRe : BitVec 64}
    (h1 : bs1.agrees ρ xSh xRe) (h2 : bs2.agrees ρ ySh yRe) :
    (byteWiseEor ps bs1 xSh bs2 ySh).agrees ρ (xSh ^^^ ySh) (xRe ^^^ yRe) := by
  have hex_xor : ∀ (a b : BitVec 64) (j : Nat),
      (a ^^^ b).extractLsb' (8 * j) 8 = a.extractLsb' (8 * j) 8 ^^^ b.extractLsb' (8 * j) 8 := by
    intro a b j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_xor]
  intro j hj
  rw [hex_xor xSh ySh j, hex_xor xRe yRe j]
  unfold byteWiseEor
  match j, hj with
  | 0, _ => exact byteEorTag_sound hag (h1 0 (by omega)) (h2 0 (by omega))
  | 1, _ => exact byteEorTag_sound hag (h1 1 (by omega)) (h2 1 (by omega))
  | 2, _ => exact byteEorTag_sound hag (h1 2 (by omega)) (h2 2 (by omega))
  | 3, _ => exact byteEorTag_sound hag (h1 3 (by omega)) (h2 3 (by omega))
  | 4, _ => exact byteEorTag_sound hag (h1 4 (by omega)) (h2 4 (by omega))
  | 5, _ => exact byteEorTag_sound hag (h1 5 (by omega)) (h2 5 (by omega))
  | 6, _ => exact byteEorTag_sound hag (h1 6 (by omega)) (h2 6 (by omega))
  | 7, _ => exact byteEorTag_sound hag (h1 7 (by omega)) (h2 7 (by omega))

private theorem byteWiseEor_idsLt {ps : Arm64PartialFastState} {n : Nat}
    {bs1 bs2 : ByteTag8} (hi1 : bs1.idsLt n) (hi2 : bs2.idsLt n) (xSh ySh : BitVec 64) :
    (byteWiseEor ps bs1 xSh bs2 ySh).idsLt n := by
  intro j hj
  unfold byteWiseEor
  match j, hj with
  | 0, _ => exact byteEorTag_idsLt (hi1 0 (by omega)) (hi2 0 (by omega))
  | 1, _ => exact byteEorTag_idsLt (hi1 1 (by omega)) (hi2 1 (by omega))
  | 2, _ => exact byteEorTag_idsLt (hi1 2 (by omega)) (hi2 2 (by omega))
  | 3, _ => exact byteEorTag_idsLt (hi1 3 (by omega)) (hi2 3 (by omega))
  | 4, _ => exact byteEorTag_idsLt (hi1 4 (by omega)) (hi2 4 (by omega))
  | 5, _ => exact byteEorTag_idsLt (hi1 5 (by omega)) (hi2 5 (by omega))
  | 6, _ => exact byteEorTag_idsLt (hi1 6 (by omega)) (hi2 6 (by omega))
  | 7, _ => exact byteEorTag_idsLt (hi1 7 (by omega)) (hi2 7 (by omega))

private theorem evalLogical_width_eq (w : Arm64.Width) (op : Arm64.LogicalOp) (ax ay : BitVec 64)
    (pOld : Arm64.PState) :
    let axW := widthCases ((ax.truncate 32).zeroExtend 64) ax w
    let ayRaw := if logicalIsNegY op then ~~~ay else ay
    let ayEff := widthCases ((ayRaw.truncate 32).zeroExtend 64) ayRaw w
    let aRes :=
      if logicalIsAnd op then axW &&& ayEff
      else if logicalIsOr op then axW ||| ayEff
      else axW ^^^ ayEff
    let optPs :=
      if logicalSetsFlags op then
        some (widthCases
          (let r32 := aRes.truncate 32
           { n := r32.msb, z := r32 == 0#32, c := false, v := false })
          { n := aRes.msb, z := aRes == 0#64, c := false, v := false } w)
      else none
    Arm64.evalLogical w op ax ay pOld = (aRes, optPs) := by
  have htr_id : ∀ (u : BitVec 64), ((u.truncate 32).zeroExtend 64).truncate 32 = u.truncate 32 := by
    intro u; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.zeroExtend, BitVec.truncate, hk, show k < 64 by omega]
  cases w with
  | W64 =>
    cases op <;> rfl
  | W32 =>
    cases op <;> simp [Arm64.evalLogical, widthCases, logicalIsNegY, logicalIsAnd, logicalIsOr,
      logicalSetsFlags, htr_id]

private theorem evalLogicalByteWise_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (op : Arm64.LogicalOp)
    (rd : Arm64.Reg) {x ax y ay : BitVec 64} {tx ty : RegTag}
    (hx : tx.agrees ρ x ax) (hy : ty.agrees ρ y ay)
    (hix : tx.idsLt ps.nextMmapId) (hiy : ty.idsLt ps.nextMmapId)
    (hstep : evalLogicalByteWise ps w op rd x tx y ty = some ps') :
    ps'.Agrees ρ
      (let (res, optPs) := Arm64.evalLogical w op ax ay s.pstate
       let s1 := s.writeReg w rd res
       let s2 := match optPs with | some p => s1.setPState p | none => s1
       s2.advancePC) := by
  unfold evalLogicalByteWise at hstep
  simp only [forceBv64_eq] at hstep
  let xW := widthCases ((x.truncate 32).zeroExtend 64) x w
  let axW := widthCases ((ax.truncate 32).zeroExtend 64) ax w
  let yRaw := if logicalIsNegY op then ~~~y else y
  let ayRaw := if logicalIsNegY op then ~~~ay else ay
  let yEff := widthCases ((yRaw.truncate 32).zeroExtend 64) yRaw w
  let ayEff := widthCases ((ayRaw.truncate 32).zeroExtend 64) ayRaw w
  let txW := widthCases tx.trunc32 tx w
  let tyW := widthCases ty.trunc32 ty w
  let bs1 := txW.toByteTag8
  let bs2 :=
    if logicalIsNegY op then
      if tyW.isConc then ByteTag8.conc
      else widthCases (byteWiseNot ps tyW.toByteTag8).trunc32 (byteWiseNot ps tyW.toByteTag8) w
    else tyW.toByteTag8
  let res :=
    if logicalIsAnd op then xW &&& yEff
    else if logicalIsOr op then xW ||| yEff
    else xW ^^^ yEff
  let aRes :=
    if logicalIsAnd op then axW &&& ayEff
    else if logicalIsOr op then axW ||| ayEff
    else axW ^^^ ayEff
  let bsOut :=
    if logicalIsAnd op then
      if tyW.isConc then byteWiseAndMask ps bs1 yEff
      else if !logicalIsNegY op && txW.isConc then byteWiseAndMask ps bs2 xW
      else byteWiseAnd ps bs1 xW bs2 yEff
    else if logicalIsOr op then
      byteWiseOrr ps bs1 xW bs2 yEff
    else
      byteWiseEor ps bs1 xW bs2 yEff
  let tag' := regTagOfByteTag8ConcVal ps bsOut
  have htxW : txW.agrees ρ xW axW := by
    cases w with
    | W32 => exact RegTag.agrees_trunc32_zeroExtend hx
    | W64 => exact hx
  have htyW : tyW.agrees ρ (widthCases ((y.truncate 32).zeroExtend 64) y w)
      (widthCases ((ay.truncate 32).zeroExtend 64) ay w) := by
    cases w with
    | W32 => exact RegTag.agrees_trunc32_zeroExtend hy
    | W64 => exact hy
  have hixW : txW.idsLt ps.nextMmapId := by
    cases w with
    | W32 => exact Arm64PartialFastState.RegTag.idsLt_trunc32 hix
    | W64 => exact hix
  have hiyW : tyW.idsLt ps.nextMmapId := by
    cases w with
    | W32 => exact Arm64PartialFastState.RegTag.idsLt_trunc32 hiy
    | W64 => exact hiy
  have hbs1 : bs1.agrees ρ xW axW := RegTag.agrees_toByteTag8 htxW
  have hibs1 : bs1.idsLt ps.nextMmapId := Arm64PartialFastState.RegTag.idsLt_toByteTag8 hixW
  have hyEff_eq : tyW.isConc = true → ayEff = yEff := by
    intro hc
    rw [regTag_eq_conc_of_isConc hc] at htyW
    simp only [RegTag.agrees] at htyW
    cases w with
    | W64 =>
      dsimp only [yEff, ayEff, yRaw, ayRaw, widthCases] at htyW ⊢
      rw [htyW]
    | W32 =>
      dsimp only [yEff, ayEff, yRaw, ayRaw, widthCases] at htyW ⊢
      have h32 : ay.truncate 32 = y.truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbit := congrArg (fun v : BitVec 64 => v.getLsbD k) htyW
        simpa [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk,
          show k < 64 by omega] using hbit
      cases logicalIsNegY op
      · simpa using htyW
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        by_cases hk32 : k < 32
        · have hbit := congrArg (fun v : BitVec 32 => v.getLsbD k) h32
          simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hk32, decide_true, Bool.true_and] at hbit
          simp only [↓reduceIte, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_not,
            hk, hk32, decide_true, Bool.true_and, hbit]
        · simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, hk32,
            decide_true, decide_false, Bool.true_and, Bool.false_and]
  have hbs2 : bs2.agrees ρ yEff ayEff := by
    dsimp only [bs2]
    cases hneg : logicalIsNegY op
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [yEff, ayEff, yRaw, ayRaw]
      simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      exact RegTag.agrees_toByteTag8 htyW
    · simp only [↓reduceIte]
      by_cases hc : tyW.isConc = true
      · simp only [hc, ↓reduceIte]
        exact (ByteTag8.agrees_conc_iff ρ yEff ayEff).mpr (hyEff_eq hc)
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
        have hnot := byteWiseNot_sound hag (RegTag.agrees_toByteTag8 htyW)
        cases w with
        | W64 =>
          dsimp only [yEff, ayEff, yRaw, ayRaw, widthCases] at hnot ⊢
          simp only [hneg, ↓reduceIte]
          exact hnot
        | W32 =>
          dsimp only [yEff, ayEff, yRaw, ayRaw, widthCases] at hnot ⊢
          simp only [hneg, ↓reduceIte]
          have htr_not : ∀ v : BitVec 64,
              ((~~~v).truncate 32).zeroExtend 64 = (~~~((v.truncate 32).zeroExtend 64)) &&& 0xffffffff#64 := by
            intro v; apply BitVec.eq_of_getLsbD_eq; intro k hk
            by_cases hk32 : k < 32
            · simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
                BitVec.getLsbD_not, getLsbD_mask32 hk, hk, hk32, decide_true, Bool.true_and, Bool.and_true]
            · simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
                getLsbD_mask32 hk, hk, hk32, decide_true, decide_false, Bool.false_and, Bool.and_false]
          rw [htr_not y, htr_not ay]
          exact ByteTag8.agrees_trunc32 hnot
  have hibs2 : bs2.idsLt ps.nextMmapId := by
    dsimp only [bs2]
    split
    · split
      · intro j _; simp [ByteTag8.get_conc, ByteTag.idsLt]
      · cases w with
        | W32 => exact Arm64PartialFastState.ByteTag8.idsLt_trunc32 (byteWiseNot_idsLt _)
        | W64 => exact byteWiseNot_idsLt _
    · exact Arm64PartialFastState.RegTag.idsLt_toByteTag8 hiyW
  have hbsOut : bsOut.agrees ρ res aRes := by
    dsimp only [bsOut, res, aRes]
    by_cases hand : logicalIsAnd op = true
    · simp only [hand, ↓reduceIte]
      by_cases hyc : tyW.isConc = true
      · simp only [hyc, ↓reduceIte]
        rw [hyEff_eq hyc]
        exact byteWiseAndMask_sound hag hbs1
      · simp only [Bool.eq_false_iff.mpr hyc, Bool.false_eq_true, ↓reduceIte]
        by_cases hxc : (!logicalIsNegY op && txW.isConc) = true
        · simp only [hxc, ↓reduceIte]
          simp only [Bool.and_eq_true] at hxc
          rw [regTag_eq_conc_of_isConc hxc.2] at htxW
          simp only [RegTag.agrees] at htxW
          rw [htxW, BitVec.and_comm xW yEff, BitVec.and_comm xW ayEff]
          exact byteWiseAndMask_sound hag hbs2
        · simp only [Bool.eq_false_iff.mpr hxc, Bool.false_eq_true, ↓reduceIte]
          exact byteWiseAnd_sound hag hbs1 hbs2
    · simp only [Bool.eq_false_iff.mpr hand, Bool.false_eq_true, ↓reduceIte]
      by_cases hor : logicalIsOr op = true
      · simp only [hor, ↓reduceIte]
        exact byteWiseOrr_sound hag hbs1 hbs2
      · simp only [Bool.eq_false_iff.mpr hor, Bool.false_eq_true, ↓reduceIte]
        exact byteWiseEor_sound hag hbs1 hbs2
  have hibsOut : bsOut.idsLt ps.nextMmapId := by
    dsimp only [bsOut]
    split
    · split
      · exact byteWiseAndMask_idsLt hibs1 yEff
      · split
        · exact byteWiseAndMask_idsLt hibs2 xW
        · exact byteWiseAnd_idsLt hibs1 hibs2 xW yEff
    · split
      · exact byteWiseOrr_idsLt hibs1 hibs2 xW yEff
      · exact byteWiseEor_idsLt hibs1 hibs2 xW yEff
  have htag' : tag'.agrees ρ res aRes := regTagOfByteTag8ConcVal_agrees hag hbsOut
  have hids' : tag'.idsLt ps.nextMmapId := regTagOfByteTag8ConcVal_idsLt hibsOut
  change Option.casesOn (setRegByWidthChecked ps w rd res tag') none (fun ps1 =>
    some (if logicalSetsFlags op then
      if tag'.isConc then
        ps1.setPState (canonPState (widthCases
          (let r32 := res.truncate 32
           { n := r32.msb, z := r32 == 0#32, c := false, v := false })
          { n := res.msb, z := res == 0#64, c := false, v := false } w))
      else ps1.poisonPState
    else ps1).advancePc) = some ps' at hstep
  rw [evalLogical_width_eq]
  change ps'.Agrees ρ
    (let (res, optPs) := (aRes, if logicalSetsFlags op then
        some (widthCases
          (let r32 := aRes.truncate 32
           { n := r32.msb, z := r32 == 0#32, c := false, v := false })
          { n := aRes.msb, z := aRes == 0#64, c := false, v := false } w)
      else none)
     let s1 := s.writeReg w rd res
     let s2 := match optPs with | some p => s1.setPState p | none => s1
     s2.advancePC)
  dsimp only
  cases hset : setRegByWidthChecked ps w rd res tag' with
  | none => rw [hset] at hstep; cases hstep
  | some ps1 =>
    rw [hset] at hstep; injection hstep with hps'; subst hps'
    have h1 := setRegByWidthChecked_agrees hag w rd htag' hids' hset
    cases hsf : logicalSetsFlags op
    · simpa [hsf] using Arm64PartialFastState.advancePc_agrees h1
    · simp only [↓reduceIte]
      by_cases hc : tag'.isConc = true
      · simp only [hc, ↓reduceIte]
        rw [regTag_eq_conc_of_isConc hc] at htag'
        simp only [RegTag.agrees] at htag'
        rw [htag'] at h1 ⊢
        simpa [canonPState_eq] using
          Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setPState_agrees h1 _)
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
        exact Arm64PartialFastState.advancePc_agrees
          (Arm64PartialFastState.poisonPState_agrees h1 _)

private theorem evalLogicalCore_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) (w : Arm64.Width) (op : Arm64.LogicalOp)
    (rd : Arm64.Reg) {x ax y ay : BitVec 64} {tx ty : RegTag} {sameSrc : Bool}
    (hx : tx.agrees ρ x ax) (hy : ty.agrees ρ y ay)
    (hix : tx.idsLt ps.nextMmapId) (hiy : ty.idsLt ps.nextMmapId)
    (hsame : sameSrc = true → ax = ay)
    (hstep : evalLogicalCore ps w op rd x tx y ty sameSrc = some ps') :
    ps'.Agrees ρ
      (let (res, optPs) := Arm64.evalLogical w op ax ay s.pstate
       let s1 := s.writeReg w rd res
       let s2 := match optPs with | some p => s1.setPState p | none => s1
       s2.advancePC) := by
  unfold evalLogicalCore at hstep
  have htr32 : ∀ v : BitVec 64,
      (((v.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
        (v.truncate 32).zeroExtend 64 := by
    intro v; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  by_cases h1 : (tx.isConc && ty.isConc) = true
  · simp only [h1, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
    subst hstep
    simp only [Bool.and_eq_true] at h1
    rw [regTag_eq_conc_of_isConc h1.1] at hx
    rw [regTag_eq_conc_of_isConc h1.2] at hy
    simp only [RegTag.agrees] at hx hy
    have heq : Arm64.evalLogical w op ax ay s.pstate = Arm64.evalLogical w op x y ps.fs.pstate := by
      rw [hx, hy]; cases w <;> cases op <;> rfl
    rw [heq]
    cases hev : Arm64.evalLogical w op x y ps.fs.pstate with
    | mk res optPs =>
      simp only
      exact Arm64PartialFastState.advancePc_agrees
        (applyOptPState_agrees (setRegByWidthConc_agrees hag w rd res) optPs)
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases h2 : (logicalIsOr op && !logicalIsNegY op && tx.isConc && isZeroAtWidth w x) = true
    · simp only [h2, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
      obtain ⟨⟨⟨hor, hnn⟩, hxc⟩, hx0⟩ := h2
      rw [regTag_eq_conc_of_isConc hxc] at hx
      simp only [RegTag.agrees] at hx
      cases op with
      | ORR =>
        cases hset : setRegByWidthChecked ps w rd y ty with
        | none => rw [hset] at hstep; cases hstep
        | some ps1 =>
          rw [hset] at hstep; injection hstep with hps'; subst hps'
          have h1' := setRegByWidthChecked_agrees hag w rd hy hiy hset
          cases w with
          | W32 =>
            simp only [isZeroAtWidth, beq_iff_eq] at hx0
            have hax0 : BitVec.setWidth 32 ax = 0#32 := by rw [hx]; exact hx0
            have hres : (ax ||| ay).truncate 32 = ay.truncate 32 := by
              simp only [BitVec.truncate, BitVec.setWidth_or, hax0, BitVec.zero_or]
            simpa [Arm64.evalLogical, hres, Arm64.CpuState.writeReg, htr32] using
              Arm64PartialFastState.advancePc_agrees h1'
          | W64 =>
            simp only [isZeroAtWidth, beq_iff_eq] at hx0
            simpa [Arm64.evalLogical, hx, hx0] using Arm64PartialFastState.advancePc_agrees h1'
      | _ => simp [logicalIsOr, logicalIsNegY] at hor hnn
    · have h2f := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases h3 : (logicalIsOr op && !logicalIsNegY op && ty.isConc && isZeroAtWidth w y) = true
      · simp only [h3, ↓reduceIte] at hstep
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
        obtain ⟨⟨⟨hor, hnn⟩, hyc⟩, hy0⟩ := h3
        rw [regTag_eq_conc_of_isConc hyc] at hy
        simp only [RegTag.agrees] at hy
        cases op with
        | ORR =>
          cases hset : setRegByWidthChecked ps w rd x tx with
          | none => rw [hset] at hstep; cases hstep
          | some ps1 =>
            rw [hset] at hstep; injection hstep with hps'; subst hps'
            have h1' := setRegByWidthChecked_agrees hag w rd hx hix hset
            cases w with
            | W32 =>
              simp only [isZeroAtWidth, beq_iff_eq] at hy0
              have hay0 : BitVec.setWidth 32 ay = 0#32 := by rw [hy]; exact hy0
              have hres : (ax ||| ay).truncate 32 = ax.truncate 32 := by
                simp only [BitVec.truncate, BitVec.setWidth_or, hay0, BitVec.or_zero]
              simpa [Arm64.evalLogical, hres, Arm64.CpuState.writeReg, htr32] using
                Arm64PartialFastState.advancePc_agrees h1'
            | W64 =>
              simp only [isZeroAtWidth, beq_iff_eq] at hy0
              simpa [Arm64.evalLogical, hy, hy0] using Arm64PartialFastState.advancePc_agrees h1'
        | _ => simp [logicalIsOr, logicalIsNegY] at hor hnn
      · have h3f := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases h4 : (logicalIsXor op && !logicalIsNegY op && tx.isConc && isZeroAtWidth w x) = true
        · simp only [h4, ↓reduceIte] at hstep
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
          obtain ⟨⟨⟨hxo, hnn⟩, hxc⟩, hx0⟩ := h4
          rw [regTag_eq_conc_of_isConc hxc] at hx
          simp only [RegTag.agrees] at hx
          cases op with
          | EOR =>
            cases hset : setRegByWidthChecked ps w rd y ty with
            | none => rw [hset] at hstep; cases hstep
            | some ps1 =>
              rw [hset] at hstep; injection hstep with hps'; subst hps'
              have h1' := setRegByWidthChecked_agrees hag w rd hy hiy hset
              cases w with
              | W32 =>
                simp only [isZeroAtWidth, beq_iff_eq] at hx0
                have hax0 : BitVec.setWidth 32 ax = 0#32 := by rw [hx]; exact hx0
                have hres : (ax ^^^ ay).truncate 32 = ay.truncate 32 := by
                  simp only [BitVec.truncate, BitVec.setWidth_xor, hax0, BitVec.zero_xor]
                simpa [Arm64.evalLogical, hres, Arm64.CpuState.writeReg, htr32] using
                  Arm64PartialFastState.advancePc_agrees h1'
              | W64 =>
                simp only [isZeroAtWidth, beq_iff_eq] at hx0
                simpa [Arm64.evalLogical, hx, hx0] using Arm64PartialFastState.advancePc_agrees h1'
          | _ => simp [logicalIsXor, logicalIsNegY] at hxo hnn
        · have h4f := Bool.eq_false_iff.mpr h4
          simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases h5 : (logicalIsXor op && !logicalIsNegY op && ty.isConc && isZeroAtWidth w y) = true
          · simp only [h5, ↓reduceIte] at hstep
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h5
            obtain ⟨⟨⟨hxo, hnn⟩, hyc⟩, hy0⟩ := h5
            rw [regTag_eq_conc_of_isConc hyc] at hy
            simp only [RegTag.agrees] at hy
            cases op with
            | EOR =>
              cases hset : setRegByWidthChecked ps w rd x tx with
              | none => rw [hset] at hstep; cases hstep
              | some ps1 =>
                rw [hset] at hstep; injection hstep with hps'; subst hps'
                have h1' := setRegByWidthChecked_agrees hag w rd hx hix hset
                cases w with
                | W32 =>
                  simp only [isZeroAtWidth, beq_iff_eq] at hy0
                  have hay0 : BitVec.setWidth 32 ay = 0#32 := by rw [hy]; exact hy0
                  have hres : (ax ^^^ ay).truncate 32 = ax.truncate 32 := by
                    simp only [BitVec.truncate, BitVec.setWidth_xor, hay0, BitVec.xor_zero]
                  simpa [Arm64.evalLogical, hres, Arm64.CpuState.writeReg, htr32] using
                    Arm64PartialFastState.advancePc_agrees h1'
                | W64 =>
                  simp only [isZeroAtWidth, beq_iff_eq] at hy0
                  simpa [Arm64.evalLogical, hy, hy0] using Arm64PartialFastState.advancePc_agrees h1'
            | _ => simp [logicalIsXor, logicalIsNegY] at hxo hnn
          · have h5f := Bool.eq_false_iff.mpr h5
            simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases h6 : (logicalIsAnd op &&
                ((tx.isConc && isZeroAtWidth w x) ||
                 (ty.isConc && isZeroAtWidth w (if logicalIsNegY op then ~~~y else y)))) = true
            · simp only [h6, ↓reduceIte] at hstep
              injection hstep with hps'; subst hps'
              simp only [Bool.and_eq_true, Bool.or_eq_true] at h6
              obtain ⟨hand, hzero⟩ := h6
              have h1' := setRegByWidthConc_agrees hag w rd 0#64
              have hraw32 : w = .W32 → (ax &&& (if logicalIsNegY op then ~~~ay else ay)).truncate 32 = 0#32 := by
                intro hw; subst hw
                rcases hzero with ⟨hxc, hx0⟩ | ⟨hyc, hy0⟩
                · rw [regTag_eq_conc_of_isConc hxc] at hx
                  simp only [RegTag.agrees] at hx
                  simp only [isZeroAtWidth, beq_iff_eq] at hx0
                  have hax0 : ax.truncate 32 = 0#32 := by rw [hx, hx0]
                  rw [BitVec.truncate, BitVec.setWidth_and]; exact by rw [show BitVec.setWidth 32 ax = 0#32 from hax0, BitVec.zero_and]
                · rw [regTag_eq_conc_of_isConc hyc] at hy
                  simp only [RegTag.agrees] at hy
                  simp only [isZeroAtWidth, beq_iff_eq] at hy0
                  have hay0 : (if logicalIsNegY op then ~~~ay else ay).truncate 32 = 0#32 := by rw [hy]; exact hy0
                  rw [BitVec.truncate, BitVec.setWidth_and]; exact by rw [show BitVec.setWidth 32 (if logicalIsNegY op then ~~~ay else ay) = 0#32 from hay0, BitVec.and_zero]
              have hraw64 : w = .W64 → ax &&& (if logicalIsNegY op then ~~~ay else ay) = 0#64 := by
                intro hw; subst hw
                rcases hzero with ⟨hxc, hx0⟩ | ⟨hyc, hy0⟩
                · rw [regTag_eq_conc_of_isConc hxc] at hx
                  simp only [RegTag.agrees] at hx
                  simp only [isZeroAtWidth, beq_iff_eq] at hx0
                  rw [hx, hx0, BitVec.zero_and]
                · rw [regTag_eq_conc_of_isConc hyc] at hy
                  simp only [RegTag.agrees] at hy
                  simp only [isZeroAtWidth, beq_iff_eq] at hy0
                  rw [hy, hy0, BitVec.and_zero]
              cases w with
              | W32 =>
                have hr := hraw32 rfl
                cases op with
                | AND | BIC =>
                  simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hr
                  simp only [Arm64.evalLogical, logicalSetsFlags, Bool.false_eq_true, ↓reduceIte, hr]
                  exact Arm64PartialFastState.advancePc_agrees h1'
                | ANDS | BICS =>
                  simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hr
                  simp only [Arm64.evalLogical, logicalSetsFlags, ↓reduceIte, hr]
                  exact Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setPState_agrees h1' _)
                | _ => simp [logicalIsAnd] at hand
              | W64 =>
                have hr := hraw64 rfl
                cases op with
                | AND | BIC =>
                  simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hr
                  simp only [Arm64.evalLogical, logicalSetsFlags, Bool.false_eq_true, ↓reduceIte, hr]
                  exact Arm64PartialFastState.advancePc_agrees h1'
                | ANDS | BICS =>
                  simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hr
                  simp only [Arm64.evalLogical, logicalSetsFlags, ↓reduceIte, hr]
                  exact Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setPState_agrees h1' _)
                | _ => simp [logicalIsAnd] at hand
            · have h6f := Bool.eq_false_iff.mpr h6
              simp only [h6f, Bool.false_eq_true, ↓reduceIte] at hstep
              by_cases h7 : (logicalIsAnd op && !logicalSetsFlags op &&
                  ty.isConc && isAllOnesAtWidth w (if logicalIsNegY op then ~~~y else y)) = true
              · simp only [h7, ↓reduceIte] at hstep
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at h7
                obtain ⟨⟨⟨hand, hnf⟩, hyc⟩, hy1⟩ := h7
                rw [regTag_eq_conc_of_isConc hyc] at hy
                simp only [RegTag.agrees] at hy
                cases hset : setRegByWidthChecked ps w rd x tx with
                | none => rw [hset] at hstep; cases hstep
                | some ps1 =>
                  rw [hset] at hstep; injection hstep with hps'; subst hps'
                  have h1' := setRegByWidthChecked_agrees hag w rd hx hix hset
                  cases w with
                  | W32 =>
                    simp only [isAllOnesAtWidth, beq_iff_eq] at hy1
                    have hmask : (if logicalIsNegY op then ~~~ay else ay).truncate 32 = 0xffffffff#32 := by
                      rw [hy]; exact hy1
                    have hres : (ax &&& (if logicalIsNegY op then ~~~ay else ay)).truncate 32 = ax.truncate 32 := by
                      rw [BitVec.truncate, BitVec.setWidth_and]
                      have hm : BitVec.setWidth 32 (if logicalIsNegY op then ~~~ay else ay) = BitVec.allOnes 32 := hmask
                      rw [hm, BitVec.and_allOnes]
                    cases op with
                    | AND | BIC =>
                      simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hres
                      simp only [Arm64.evalLogical, Bool.false_eq_true, ↓reduceIte, hres]
                      simpa [Arm64.CpuState.writeReg, htr32] using Arm64PartialFastState.advancePc_agrees h1'
                    | _ => simp [logicalIsAnd, logicalSetsFlags] at hand hnf
                  | W64 =>
                    simp only [isAllOnesAtWidth, beq_iff_eq] at hy1
                    have hall : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
                    cases op with
                    | AND =>
                      simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hy1
                      have hr64 : ax &&& ay = ax := by rw [hy, hy1, hall, BitVec.and_allOnes]
                      simp only [Arm64.evalLogical, Bool.false_eq_true, ↓reduceIte, hr64]
                      exact Arm64PartialFastState.advancePc_agrees h1'
                    | BIC =>
                      simp only [logicalIsNegY, ↓reduceIte] at hy1
                      have hr64 : ax &&& ~~~ay = ax := by rw [hy, hy1, hall, BitVec.and_allOnes]
                      simp only [Arm64.evalLogical, Bool.false_eq_true, ↓reduceIte, hr64]
                      exact Arm64PartialFastState.advancePc_agrees h1'
                    | _ => simp [logicalIsAnd, logicalSetsFlags] at hand hnf
              · simp only [h7] at hstep
                by_cases h8 : (logicalIsOr op &&
                    ((tx.isConc && isAllOnesAtWidth w x) ||
                     (ty.isConc && isAllOnesAtWidth w (if logicalIsNegY op then ~~~y else y)))) = true
                · simp only [h8, ↓reduceIte] at hstep
                  injection hstep with hps'; subst hps'
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at h8
                  obtain ⟨hor, hones⟩ := h8
                  have h1' := setRegByWidthConc_agrees hag w rd (allOnesAtWidth w)
                  have hraw32 : w = .W32 → (ax ||| (if logicalIsNegY op then ~~~ay else ay)).truncate 32 = 0xffffffff#32 := by
                    intro hw; subst hw
                    rcases hones with ⟨hxc, hx1⟩ | ⟨hyc, hy1⟩
                    · rw [regTag_eq_conc_of_isConc hxc] at hx
                      simp only [RegTag.agrees] at hx
                      simp only [isAllOnesAtWidth, beq_iff_eq] at hx1
                      rw [BitVec.truncate, BitVec.setWidth_or]
                      have hm : BitVec.setWidth 32 ax = BitVec.allOnes 32 := by rw [hx]; exact hx1
                      rw [hm, BitVec.allOnes_or]; rfl
                    · rw [regTag_eq_conc_of_isConc hyc] at hy
                      simp only [RegTag.agrees] at hy
                      simp only [isAllOnesAtWidth, beq_iff_eq] at hy1
                      rw [BitVec.truncate, BitVec.setWidth_or]
                      have hm : BitVec.setWidth 32 (if logicalIsNegY op then ~~~ay else ay) = BitVec.allOnes 32 := by
                        rw [hy]; exact hy1
                      rw [hm, BitVec.or_allOnes]; rfl
                  have hraw64 : w = .W64 → ax ||| (if logicalIsNegY op then ~~~ay else ay) = 0xffffffffffffffff#64 := by
                    intro hw; subst hw
                    rcases hones with ⟨hxc, hx1⟩ | ⟨hyc, hy1⟩
                    · rw [regTag_eq_conc_of_isConc hxc] at hx
                      simp only [RegTag.agrees] at hx
                      simp only [isAllOnesAtWidth, beq_iff_eq] at hx1
                      have hm : ax = BitVec.allOnes 64 := by rw [hx]; exact hx1
                      rw [hm, BitVec.allOnes_or]; rfl
                    · rw [regTag_eq_conc_of_isConc hyc] at hy
                      simp only [RegTag.agrees] at hy
                      simp only [isAllOnesAtWidth, beq_iff_eq] at hy1
                      have hm : (if logicalIsNegY op then ~~~ay else ay) = BitVec.allOnes 64 := by
                        rw [hy]; exact hy1
                      rw [hm, BitVec.or_allOnes]; rfl
                  cases w with
                  | W32 =>
                    have hr := hraw32 rfl
                    cases op with
                    | ORR | ORN =>
                      simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hr
                      simp only [Arm64.evalLogical, Bool.false_eq_true, ↓reduceIte, hr]
                      simpa [allOnesAtWidth] using Arm64PartialFastState.advancePc_agrees h1'
                    | _ => simp [logicalIsOr] at hor
                  | W64 =>
                    have hr := hraw64 rfl
                    cases op with
                    | ORR | ORN =>
                      simp only [logicalIsNegY, Bool.false_eq_true, ↓reduceIte] at hr
                      simp only [Arm64.evalLogical, Bool.false_eq_true, ↓reduceIte, hr]
                      simpa [allOnesAtWidth] using Arm64PartialFastState.advancePc_agrees h1'
                    | _ => simp [logicalIsOr] at hor
                · simp only [h8] at hstep
                  by_cases h9 : (sameSrc &&
                      ((logicalIsXor op && !logicalIsNegY op) || (logicalIsAnd op && logicalIsNegY op))) = true
                  · simp only [h9, ↓reduceIte] at hstep
                    injection hstep with hps'; subst hps'
                    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h9
                    obtain ⟨hs, hcase⟩ := h9
                    have hxy := hsame hs
                    subst hxy
                    have h1' := setRegByWidthConc_agrees hag w rd 0#64
                    have hand_not : ax &&& ~~~ax = 0#64 := by
                      apply BitVec.eq_of_getLsbD_eq; intro i _; simp
                    cases op with
                    | EOR | BIC =>
                      cases w <;> simpa [Arm64.evalLogical, logicalSetsFlags, hand_not] using
                        Arm64PartialFastState.advancePc_agrees h1'
                    | BICS =>
                      cases w <;> simpa [Arm64.evalLogical, logicalSetsFlags, hand_not] using
                        Arm64PartialFastState.advancePc_agrees
                          (Arm64PartialFastState.setPState_agrees h1' _)
                    | _ => simp [logicalIsXor, logicalIsAnd, logicalIsNegY] at hcase
                  · simp only [h9] at hstep
                    by_cases h10 : (sameSrc &&
                        ((logicalIsXor op && logicalIsNegY op) || (logicalIsOr op && logicalIsNegY op))) = true
                    · simp only [h10, ↓reduceIte] at hstep
                      injection hstep with hps'; subst hps'
                      simp only [Bool.and_eq_true, Bool.or_eq_true] at h10
                      obtain ⟨hs, hcase⟩ := h10
                      have hxy := hsame hs
                      subst hxy
                      have h1' := setRegByWidthConc_agrees hag w rd (allOnesAtWidth w)
                      have hxor_not : ax ^^^ ~~~ax = 0xffffffffffffffff#64 := by
                        apply BitVec.eq_of_getLsbD_eq
                        intro i hi
                        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
                          Bool.true_and, getLsbD_allOnes64 hi]
                        cases ax.getLsbD i <;> rfl
                      have hor_not : ax ||| ~~~ax = 0xffffffffffffffff#64 := by
                        apply BitVec.eq_of_getLsbD_eq
                        intro i hi
                        simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
                          Bool.true_and, getLsbD_allOnes64 hi]
                        cases ax.getLsbD i <;> rfl
                      cases op with
                      | EON =>
                        cases w <;> simpa [Arm64.evalLogical, allOnesAtWidth, hxor_not] using
                          Arm64PartialFastState.advancePc_agrees h1'
                      | ORN =>
                        cases w <;> simpa [Arm64.evalLogical, allOnesAtWidth, hor_not] using
                          Arm64PartialFastState.advancePc_agrees h1'
                      | _ => simp [logicalIsXor, logicalIsOr, logicalIsNegY] at hcase
                    · simp only [h10] at hstep
                      by_cases h11 : (sameSrc && !logicalIsNegY op && !logicalSetsFlags op &&
                          (logicalIsAnd op || logicalIsOr op)) = true
                      · simp only [h11, ↓reduceIte] at hstep
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h11
                        obtain ⟨⟨⟨hs, hnn⟩, hnf⟩, hcase⟩ := h11
                        have hxy := hsame hs
                        subst hxy
                        cases hset : setRegByWidthChecked ps w rd x tx with
                        | none => rw [hset] at hstep; cases hstep
                        | some ps1 =>
                          rw [hset] at hstep; injection hstep with hps'; subst hps'
                          have h1' := setRegByWidthChecked_agrees hag w rd hx hix hset
                          cases op with
                          | AND | ORR =>
                            cases w <;>
                              simpa [Arm64.evalLogical, Arm64.CpuState.writeReg, htr32] using
                                Arm64PartialFastState.advancePc_agrees h1'
                          | _ => simp [logicalIsAnd, logicalIsOr, logicalIsNegY, logicalSetsFlags] at hnn hnf hcase
                      · simp only [h11] at hstep
                        cases hrel : widthCases none (evalLogicalRelPtr64 ps op rd x tx y ty) w with
                        | some psRel =>
                          rw [hrel] at hstep; injection hstep with hps'; subst hps'
                          cases w with
                          | W32 => simp [widthCases] at hrel
                          | W64 => exact evalLogicalRelPtr64_sound hag op rd hx hy hix hiy hrel
                        | none =>
                          rw [hrel] at hstep
                          exact evalLogicalByteWise_sound hag w op rd hx hy hix hiy hstep

private theorem evalBitfield_dst_indep {w : Arm64.Width} {op : Arm64.BitfieldOp}
    (hnb : op ≠ .BFM) (dst1 dst2 src : BitVec 64) (immr imms : Nat) :
    Arm64.evalBitfield w op dst1 src immr imms =
      Arm64.evalBitfield w op dst2 src immr imms := by
  cases op with
  | BFM => exact absurd rfl hnb
  | UBFM => unfold Arm64.evalBitfield; rfl
  | SBFM => unfold Arm64.evalBitfield; rfl

private theorem nat_shiftLeft_one (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change (1 <<< n) = 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem bv64_mask_getLsbD {len k : Nat} (_hlen : len ≤ 64) (hk : k < 64) :
    (BitVec.ofNat 64 (Nat.shiftLeft 1 len - 1)).getLsbD k = decide (k < len) := by
  rw [BitVec.getLsbD_ofNat, nat_shiftLeft_one, Nat.testBit_two_pow_sub_one]
  simp [hk]

private theorem evalBitfield_ubfm_gt_getLsbD {w : Arm64.Width} {dst src : BitVec 64}
    {immr imms : Nat} (hgt : imms % widthCases 32 64 w < immr % widthCases 32 64 w)
    {k : Nat} (hk : k < 64) :
    let nBits := widthCases 32 64 w
    let r := immr % nBits
    let s := imms % nBits
    let pos := nBits - r
    let len := s + 1
    (Arm64.evalBitfield w .UBFM dst src immr imms).getLsbD k =
      if k < nBits then
        if pos ≤ k ∧ k < pos + len then src.getLsbD (k - pos) else false
      else false := by
  have hshl : ∀ (x : BitVec 64) (pos : Nat),
      (x <<< pos).getLsbD k = (decide (pos ≤ k) && x.getLsbD (k - pos)) := fun x pos => by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : k < pos
    · simp [hlt, show ¬ (pos ≤ k) by omega]
    · simp [hlt, show pos ≤ k by omega, hk]
  cases w with
  | W64 =>
    dsimp only [widthCases] at hgt ⊢
    let r := immr % 64; let s := imms % 64
    have hr64 : r < 64 := Nat.mod_lt _ (by omega)
    have hne64 : s + 1 ≠ 64 := by omega
    unfold Arm64.evalBitfield
    simp only [show (Arm64.BitfieldOp.UBFM == .UBFM) = true from rfl,
      show (Arm64.BitfieldOp.UBFM == .SBFM) = false from rfl,
      show (imms % 64 + 1 == 64) = false from beq_eq_false_iff_ne.mpr hne64,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show decide (immr % 64 > imms % 64) = true from decide_eq_true hgt, hk]
    by_cases hsr : (imms % 64 + 1 == immr % 64) = true
    · have hsr' : s + 1 = r := beq_iff_eq.mp hsr
      simp only [hsr, ↓reduceIte, hshl]
      have hpl : 64 - r + (s + 1) = 64 := by omega
      by_cases hge : 64 - r ≤ k <;> simp [r, s, hge, hpl, hk]
    · simp only [Bool.eq_false_iff.mpr hsr, Bool.false_eq_true, ↓reduceIte,
        show ¬ (imms % 64 ≥ immr % 64) by omega, hshl]
      by_cases hge : 64 - r ≤ k
      · have hksub : k - (64 - r) < 64 := by omega
        simp only [r, hge, decide_true, Bool.true_and, BitVec.getLsbD_and,
          bv64_mask_getLsbD (by omega : imms % 64 + 1 ≤ 64) hksub]
        by_cases hlt : k < 64 - r + (s + 1)
        · simp [r, s, hlt, show k - (64 - r) < s + 1 by omega]
        · simp [r, s, hlt, show ¬ (k - (64 - r) < s + 1) by omega]
      · simp [r, hge]
  | W32 =>
    dsimp only [widthCases] at hgt ⊢
    let r := immr % 32; let s := imms % 32
    have hr32 : r < 32 := Nat.mod_lt _ (by omega)
    have hne32 : s + 1 ≠ 32 := by omega
    unfold Arm64.evalBitfield
    simp only [show (Arm64.BitfieldOp.UBFM == .UBFM) = true from rfl,
      show (Arm64.BitfieldOp.UBFM == .SBFM) = false from rfl,
      show (imms % 32 + 1 == 32) = false from beq_eq_false_iff_ne.mpr hne32,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show decide (immr % 32 > imms % 32) = true from decide_eq_true hgt]
    by_cases hsr : (imms % 32 + 1 == immr % 32) = true
    · have hsr' : s + 1 = r := beq_iff_eq.mp hsr
      simp only [hsr, ↓reduceIte, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        hk, decide_true, Bool.true_and]
      by_cases hk32 : k < 32
      · simp only [hk32, decide_true, Bool.true_and, ↓reduceIte, hshl]
        have hpl : 32 - r + (s + 1) = 32 := by omega
        by_cases hge : 32 - r ≤ k
        · simp [r, s, hge, hpl, hk32, show k - (32 - r) < 64 by omega,
            show k - (32 - r) < 32 by omega]
        · simp [r, hge]
      · simp [hk32]
    · simp only [Bool.eq_false_iff.mpr hsr, Bool.false_eq_true, ↓reduceIte,
        show ¬ (imms % 32 ≥ immr % 32) by omega, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        hk, decide_true, Bool.true_and]
      by_cases hk32 : k < 32
      · simp only [hk32, decide_true, Bool.true_and, ↓reduceIte, hshl]
        by_cases hge : 32 - r ≤ k
        · have hksub : k - (32 - r) < 64 := by omega
          simp only [r, hge, decide_true, Bool.true_and, BitVec.getLsbD_and,
            bv64_mask_getLsbD (by omega : imms % 32 + 1 ≤ 64) hksub]
          by_cases hlt : k < 32 - r + (s + 1)
          · simp [r, s, hlt, show k - (32 - r) < s + 1 by omega,
              hksub, show k - (32 - r) < 32 by omega]
          · simp [r, s, hlt, show ¬ (k - (32 - r) < s + 1) by omega]
        · simp [r, hge]
      · simp [hk32]

private theorem evalBitfield_bfm_le_getLsbD {w : Arm64.Width} {dst src : BitVec 64}
    {immr imms : Nat} (hle : immr % widthCases 32 64 w ≤ imms % widthCases 32 64 w)
    {k : Nat} (hk : k < 64) :
    let nBits := widthCases 32 64 w
    let r := immr % nBits
    let s := imms % nBits
    let len := s - r + 1
    (Arm64.evalBitfield w .BFM dst src immr imms).getLsbD k =
      if k < nBits then
        if k < len then src.getLsbD (r + k) else dst.getLsbD k
      else false := by
  cases w with
  | W64 =>
    dsimp only [widthCases] at hle ⊢
    unfold Arm64.evalBitfield; dsimp only
    have hr64 : immr % 64 < 64 := Nat.mod_lt _ (by omega)
    have hs64 : imms % 64 < 64 := Nat.mod_lt _ (by omega)
    have hlen64 : imms % 64 - immr % 64 + 1 ≤ 64 := by omega
    simp only [show (Arm64.BitfieldOp.BFM == .UBFM) = false from rfl,
      show (Arm64.BitfieldOp.BFM == .SBFM) = false from rfl, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, show imms % 64 ≥ immr % 64 from hle]
    simp only [hk, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_ushiftRight, bv64_mask_getLsbD hlen64 hk]
    by_cases hkl : k < imms % 64 - immr % 64 + 1 <;> simp [hkl]
  | W32 =>
    dsimp only [widthCases] at hle ⊢
    unfold Arm64.evalBitfield; dsimp only
    have hr32 : immr % 32 < 32 := Nat.mod_lt _ (by omega)
    have hs32 : imms % 32 < 32 := Nat.mod_lt _ (by omega)
    have hlen32 : imms % 32 - immr % 32 + 1 ≤ 32 := by omega
    simp only [show (Arm64.BitfieldOp.BFM == .UBFM) = false from rfl,
      show (Arm64.BitfieldOp.BFM == .SBFM) = false from rfl, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, show imms % 32 ≥ immr % 32 from hle]
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases hk32 : k < 32
    · simp only [hk32, decide_true, Bool.true_and, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, bv64_mask_getLsbD (by omega : imms % 32 - immr % 32 + 1 ≤ 64) hk]
      by_cases hkl : k < imms % 32 - immr % 32 + 1
      · simp only [hkl, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true,
          ↓reduceIte, BitVec.getLsbD_setWidth, show immr % 32 + k < 64 by omega, show immr % 32 + k < 32 by omega,
          Bool.true_and]
      · simp only [hkl, decide_false, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false,
          ↓reduceIte, BitVec.getLsbD_setWidth, hk, hk32, decide_true, Bool.true_and]
    · simp [hk32]

private theorem evalBitfield_bfm_gt_getLsbD {w : Arm64.Width} {dst src : BitVec 64}
    {immr imms : Nat} (hgt : imms % widthCases 32 64 w < immr % widthCases 32 64 w)
    {k : Nat} (hk : k < 64) :
    let nBits := widthCases 32 64 w
    let r := immr % nBits
    let s := imms % nBits
    let len := s + 1
    let pos := nBits - r
    (Arm64.evalBitfield w .BFM dst src immr imms).getLsbD k =
      if k < nBits then
        if pos ≤ k ∧ k < pos + len then src.getLsbD (k - pos) else dst.getLsbD k
      else false := by
  have hshl : ∀ (x : BitVec 64) (pos : Nat),
      (x <<< pos).getLsbD k = (decide (pos ≤ k) && x.getLsbD (k - pos)) := fun x pos => by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : k < pos
    · simp [hlt, show ¬ (pos ≤ k) by omega]
    · simp [hlt, show pos ≤ k by omega, hk]
  cases w with
  | W64 =>
    dsimp only [widthCases] at hgt ⊢
    unfold Arm64.evalBitfield; dsimp only
    have hr64 : immr % 64 < 64 := Nat.mod_lt _ (by omega)
    have hlen64 : imms % 64 + 1 ≤ 64 := by omega
    have hnot : ¬ (imms % 64 ≥ immr % 64) := by omega
    simp only [show (Arm64.BitfieldOp.BFM == .UBFM) = false from rfl,
      show (Arm64.BitfieldOp.BFM == .SBFM) = false from rfl, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hnot]
    simp only [hk, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hshl]
    by_cases hge : 64 - immr % 64 ≤ k
    · have hksub : k - (64 - immr % 64) < 64 := by omega
      simp only [hge, decide_true, Bool.true_and, bv64_mask_getLsbD hlen64 hksub]
      by_cases hlt : k < 64 - immr % 64 + (imms % 64 + 1)
      · simp [hlt, show k - (64 - immr % 64) < imms % 64 + 1 by omega]
      · simp [hlt, show ¬ (k - (64 - immr % 64) < imms % 64 + 1) by omega]
    · simp [hge]
  | W32 =>
    dsimp only [widthCases] at hgt ⊢
    unfold Arm64.evalBitfield; dsimp only
    have hr32 : immr % 32 < 32 := Nat.mod_lt _ (by omega)
    have hlen64 : imms % 32 + 1 ≤ 64 := by omega
    have hnot : ¬ (imms % 32 ≥ immr % 32) := by omega
    simp only [show (Arm64.BitfieldOp.BFM == .UBFM) = false from rfl,
      show (Arm64.BitfieldOp.BFM == .SBFM) = false from rfl, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hnot]
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases hk32 : k < 32
    · simp only [hk32, decide_true, Bool.true_and, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, hshl]
      by_cases hge : 32 - immr % 32 ≤ k
      · have hksub : k - (32 - immr % 32) < 64 := by omega
        simp only [hge, decide_true, Bool.true_and, bv64_mask_getLsbD hlen64 hksub]
        by_cases hlt : k < 32 - immr % 32 + (imms % 32 + 1)
        · simp [hlt, show k - (32 - immr % 32) < imms % 32 + 1 by omega, BitVec.getLsbD_setWidth,
            show k - (32 - immr % 32) < 32 by omega, hksub]
        · simp [hlt, show ¬ (k - (32 - immr % 32) < imms % 32 + 1) by omega, BitVec.getLsbD_setWidth, hk, hk32]
      · simp [hge, BitVec.getLsbD_setWidth, hk, hk32]
    · simp [hk32]

private theorem bfmExtractByteTag_idsLt {ps : Arm64PartialFastState} {n nBytes r len : Nat}
    {td tn : RegTag} (hd : td.idsLt n) (j : Nat) :
    (bfmExtractByteTag ps nBytes r len td tn j).idsLt n := by
  unfold bfmExtractByteTag
  split
  · trivial
  · split
    · split <;> trivial
    · split
      · exact regTag_byteTag_idsLt hd j
      · split <;> trivial

private theorem bfmInsertByteTag_idsLt {ps : Arm64PartialFastState} {n nBytes pos len : Nat}
    {td tn : RegTag} (hd : td.idsLt n) (j : Nat) :
    (bfmInsertByteTag ps nBytes pos len td tn j).idsLt n := by
  unfold bfmInsertByteTag
  split
  · trivial
  · split
    · exact regTag_byteTag_idsLt hd j
    · split <;> trivial

private theorem partialBitfieldTag_idsLt {ps : Arm64PartialFastState} {n : Nat}
    {w : Arm64.Width} {op : Arm64.BitfieldOp} {td tn resTag : RegTag} {immr imms : Nat}
    (hid : td.idsLt n) (hin : tn.idsLt n)
    (htag : partialBitfieldTag ps w op td tn immr imms = some resTag) :
    resTag.idsLt n := by
  unfold partialBitfieldTag at htag
  dsimp only at htag
  split at htag
  · split at htag
    · injection htag with h; subst h
      apply regTagOfFn_idsLt; intro j _; split
      · exact regTag_byteTag_idsLt hin _
      · trivial
    · split at htag
      · injection htag with h; subst h; trivial
      · cases htag
  · split at htag
    · split at htag
      · injection htag with h; subst h
        apply regTagOfFn_idsLt; intro j _; split
        · exact regTag_byteTag_idsLt hin _
        · trivial
      · split at htag
        · injection htag with h; subst h; trivial
        · cases htag
    · split at htag
      · split at htag
        · injection htag with h; subst h; trivial
        · cases htag
      · split at htag
        · split at htag
          · injection htag with h; subst h; trivial
          · split at htag
            · injection htag with h; subst h
              apply regTagOfFn_idsLt; intro j _; split
              · exact regTag_byteTag_idsLt hin _
              · trivial
            · cases htag
        · split at htag
          · split at htag
            · split at htag
              · injection htag with h; subst h; trivial
              · split at htag
                · injection htag with h; subst h
                  apply regTagOfFn_idsLt; intro j _; split
                  · exact regTag_byteTag_idsLt hin _
                  · split
                    · exact regTag_byteTag_idsLt hid _
                    · trivial
                · injection htag with h; subst h
                  exact regTagOfFn_idsLt _ fun j _ => bfmExtractByteTag_idsLt hid j
            · split at htag
              · injection htag with h; subst h
                apply regTagOfFn_idsLt; intro j _; split
                · exact regTag_byteTag_idsLt hin _
                · split
                  · exact regTag_byteTag_idsLt hid _
                  · trivial
              · injection htag with h; subst h
                exact regTagOfFn_idsLt _ fun j _ => bfmInsertByteTag_idsLt hid j
          · cases htag

private theorem partialBitfieldTag_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.BitfieldOp}
    {td tn resTag : RegTag} {dstSh dstRe srcSh srcRe : BitVec 64} {immr imms : Nat}
    (hd : td.agrees ρ dstSh dstRe) (hn : tn.agrees ρ srcSh srcRe)
    (htag : partialBitfieldTag ps w op td tn immr imms = some resTag) :
    resTag.agrees ρ
      (Arm64.evalBitfield w op dstSh srcSh immr imms)
      (Arm64.evalBitfield w op dstRe srcRe immr imms) := by
  unfold partialBitfieldTag at htag
  let nBits : Nat := widthCases 32 64 w
  let nBytes : Nat := widthCases 4 8 w
  let r := immr % nBits
  let s := imms % nBits
  change (if bitfieldIsUbfm op && s + 1 == nBits then
      if r % 8 == 0 then
        some (regTagOfFn fun j => if decide (j + r / 8 < nBytes) then tn.byteTag (j + r / 8) else .conc)
      else if regTagBitRangeConc ps tn r (nBits - r) then some .conc else none
    else if bitfieldIsUbfm op && decide (r > s) then
      if (nBits - r) % 8 == 0 && (s + 1) % 8 == 0 then
        some (regTagOfFn fun j =>
          if decide ((nBits - r) / 8 ≤ j) && decide (j < (nBits - r) / 8 + (s + 1) / 8) then
            tn.byteTag (j - (nBits - r) / 8)
          else .conc)
      else if regTagBitRangeConc ps tn 0 (s + 1) then some .conc else none
    else if bitfieldIsSbfm op && decide (r > s) then
      if regTagBitRangeConc ps tn 0 (s + 1) then some .conc else none
    else if (bitfieldIsUbfm op || bitfieldIsSbfm op) && decide (r ≤ s) then
      if regTagBitRangeConc ps tn r (s - r + 1) then some .conc
      else if bitfieldIsUbfm op && r % 8 == 0 && (s + 1) % 8 == 0 then
        some (regTagOfFn fun j => if decide (j < (s - r + 1) / 8) then tn.byteTag (r / 8 + j) else .conc)
      else none
    else if bitfieldIsBfm op then
      if decide (r ≤ s) then
        if regTagBitRangeConc ps tn r (s - r + 1) && regTagBitRangeConc ps td (s - r + 1) (nBits - (s - r + 1)) then
          some .conc
        else if r % 8 == 0 && (s + 1) % 8 == 0 then
          some (regTagOfFn fun j =>
            if decide (j < (s - r + 1) / 8) then tn.byteTag (r / 8 + j)
            else if decide (j < nBytes) then td.byteTag j
            else .conc)
        else some (regTagOfFn (bfmExtractByteTag ps nBytes r (s - r + 1) td tn))
      else
        if (nBits - r) % 8 == 0 && (s + 1) % 8 == 0 then
          some (regTagOfFn fun j =>
            if decide ((nBits - r) / 8 ≤ j) && decide (j < (nBits - r) / 8 + (s + 1) / 8) then
              tn.byteTag (j - (nBits - r) / 8)
            else if decide (j < nBytes) then td.byteTag j
            else .conc)
        else some (regTagOfFn (bfmInsertByteTag ps nBytes (nBits - r) (s + 1) td tn))
    else none) = some resTag at htag
  have hN_eq : nBits = 8 * nBytes := by dsimp only [nBits, nBytes]; cases w <;> rfl
  have hN_pos : 0 < nBits := by dsimp only [nBits]; cases w <;> decide
  have hrN : r < nBits := Nat.mod_lt _ hN_pos
  have hsN : s < nBits := Nat.mod_lt _ hN_pos
  have hN64 : nBits ≤ 64 := by dsimp only [nBits]; cases w <;> decide
  have hnB8 : nBytes ≤ 8 := by dsimp only [nBytes]; cases w <;> decide
  -- Case 1: UBFM LSR (`s + 1 == nBits`)
  by_cases hc1 : (bitfieldIsUbfm op && s + 1 == nBits) = true
  · simp only [hc1, ↓reduceIte] at htag
    simp only [Bool.and_eq_true, bitfieldIsUbfm_iff, beq_iff_eq] at hc1
    obtain ⟨rfl, hsN1⟩ := hc1
    have hbit_lsr : ∀ (v : BitVec 64) (k : Nat), k < 64 →
        (Arm64.evalBitfield w .UBFM dstSh v immr imms).getLsbD k =
          if r + k < nBits then v.getLsbD (r + k) else false := by
      intro v k hk
      cases w with
      | W64 =>
        dsimp only [nBits, r, s, widthCases] at hsN1 ⊢
        unfold Arm64.evalBitfield
        simp only [show (Arm64.BitfieldOp.UBFM == .UBFM) = true from rfl, hsN1,
          beq_self_eq_true, Bool.and_true, ↓reduceIte, BitVec.getLsbD_ushiftRight]
        by_cases hlt : immr % 64 + k < 64
        · simp [hlt]
        · simp [hlt, BitVec.getLsbD_of_ge v (immr % 64 + k) (by omega)]
      | W32 =>
        dsimp only [nBits, r, s, widthCases] at hsN1 ⊢
        unfold Arm64.evalBitfield
        simp only [show (Arm64.BitfieldOp.UBFM == .UBFM) = true from rfl, hsN1,
          beq_self_eq_true, Bool.and_true, ↓reduceIte,
          BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hk, decide_true, Bool.true_and]
        by_cases hlt : immr % 32 + k < 32
        · simp [hlt, show k < 32 by omega, show immr % 32 + k < 64 by omega]
        · by_cases hk32 : k < 32 <;> simp [hlt, hk32]
    rw [evalBitfield_dst_indep (by intro h; cases h) dstRe dstSh]
    by_cases hmod8 : (r % 8 == 0) = true
    · simp only [hmod8, ↓reduceIte, Option.some.injEq] at htag; subst htag
      have hr8 : r % 8 = 0 := beq_iff_eq.mp hmod8
      apply regTagOfFn_agrees; intro j hj
      by_cases hjsh : j + r / 8 < nBytes
      · simp only [hjsh, decide_true, ↓reduceIte]
        have heq_byte : ∀ v : BitVec 64,
            (Arm64.evalBitfield w .UBFM dstSh v immr imms).extractLsb' (8 * j) 8 =
              v.extractLsb' (8 * (j + r / 8)) 8 := fun v => by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
          rw [hbit_lsr v (8 * j + b) (by omega)]
          have hlt : r + (8 * j + b) < nBits := by omega
          simp only [hlt, ↓reduceIte]; congr 1; omega
        rw [heq_byte srcSh, heq_byte srcRe]
        exact RegTag.agrees_byteTag hn (by omega)
      · simp only [hjsh, decide_false, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
        rw [hbit_lsr srcRe (8 * j + b) (by omega), hbit_lsr srcSh (8 * j + b) (by omega)]
        have hge : ¬ (r + (8 * j + b) < nBits) := by omega
        simp [hge]
    · simp only [Bool.eq_false_iff.mpr hmod8, Bool.false_eq_true, ↓reduceIte] at htag
      split at htag
      · rename_i hrc; injection htag with htag; subst htag
        simp only [RegTag.agrees]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [hbit_lsr srcRe k hk, hbit_lsr srcSh k hk]
        by_cases hlt : r + k < nBits
        · simp only [hlt, ↓reduceIte]
          exact regTagBitRangeConc_sound hag hn hrc (by omega) (by omega)
        · simp [hlt]
      · cases htag
  · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte] at htag
    -- Case 2: UBFM LSL / UBFIZ (`r > s`)
    by_cases hc2 : (bitfieldIsUbfm op && decide (r > s)) = true
    · simp only [hc2, ↓reduceIte] at htag
      simp only [Bool.and_eq_true, bitfieldIsUbfm_iff, decide_eq_true_eq] at hc2
      obtain ⟨rfl, hgt⟩ := hc2
      let pos := nBits - r
      let len := s + 1
      change (if pos % 8 == 0 && len % 8 == 0 then
          some (regTagOfFn fun j =>
            if decide (pos / 8 ≤ j) && decide (j < pos / 8 + len / 8) then
              tn.byteTag (j - pos / 8)
            else .conc)
        else if regTagBitRangeConc ps tn 0 len then some .conc else none) = some resTag at htag
      have hbit : ∀ (v : BitVec 64) {k : Nat}, k < 64 →
          (Arm64.evalBitfield w .UBFM dstSh v immr imms).getLsbD k =
            if k < nBits then
              if pos ≤ k ∧ k < pos + len then v.getLsbD (k - pos) else false
            else false :=
        fun v {_} hk => evalBitfield_ubfm_gt_getLsbD (w := w) (dst := dstSh) (src := v) hgt hk
      rw [evalBitfield_dst_indep (by intro h; cases h) dstRe dstSh]
      by_cases hmod8 : (pos % 8 == 0 && len % 8 == 0) = true
      · simp only [hmod8, ↓reduceIte, Option.some.injEq] at htag; subst htag
        simp only [Bool.and_eq_true, beq_iff_eq] at hmod8
        obtain ⟨hpos8, hlen8⟩ := hmod8
        apply regTagOfFn_agrees; intro j hj
        by_cases hband : (decide (pos / 8 ≤ j) && decide (j < pos / 8 + len / 8)) = true
        · simp only [hband, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
          have heq_byte : ∀ v : BitVec 64,
              (Arm64.evalBitfield w .UBFM dstSh v immr imms).extractLsb' (8 * j) 8 =
                v.extractLsb' (8 * (j - pos / 8)) 8 := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
            rw [hbit v (by omega)]
            have hkN : 8 * j + b < nBits := by omega
            have hin : pos ≤ 8 * j + b ∧ 8 * j + b < pos + len := by omega
            simp only [hkN, hin, and_self, ↓reduceIte]; congr 1; omega
          rw [heq_byte srcSh, heq_byte srcRe]
          exact RegTag.agrees_byteTag hn (by omega)
        · simp only [Bool.eq_false_iff.mpr hband, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
          have hnotB : ¬ (pos / 8 ≤ j ∧ j < pos / 8 + len / 8) := by
            intro ⟨h1', h2'⟩; exact hband (by simp [h1', h2'])
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
          rw [hbit srcRe (by omega), hbit srcSh (by omega)]
          by_cases hkN : 8 * j + b < nBits
          · have hout : ¬ (pos ≤ 8 * j + b ∧ 8 * j + b < pos + len) := by omega
            simp only [hkN, hout, ↓reduceIte]
          · simp only [hkN, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hmod8, Bool.false_eq_true, ↓reduceIte] at htag
        split at htag
        · rename_i hrc; injection htag with htag; subst htag
          simp only [RegTag.agrees]
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          rw [hbit srcRe hk, hbit srcSh hk]
          by_cases hkN : k < nBits
          · simp only [hkN, ↓reduceIte]
            by_cases hin : pos ≤ k ∧ k < pos + len
            · simp only [hin, and_self, ↓reduceIte]
              exact regTagBitRangeConc_sound hag hn hrc (by omega) (by omega)
            · simp only [hin, ↓reduceIte]
          · simp only [hkN, ↓reduceIte]
        · cases htag
    · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte] at htag
      -- Case 3: SBFM SBFIZ (`r > s`)
      by_cases hc2s : (bitfieldIsSbfm op && decide (r > s)) = true
      · simp only [hc2s, ↓reduceIte] at htag
        simp only [Bool.and_eq_true, bitfieldIsSbfm_iff, decide_eq_true_eq] at hc2s
        obtain ⟨rfl, hgt⟩ := hc2s
        split at htag
        · rename_i hrc; injection htag with htag; subst htag
          simp only [RegTag.agrees]
          have hbits : ∀ k, k < s + 1 → srcRe.getLsbD k = srcSh.getLsbD k :=
            fun k hk => regTagBitRangeConc_sound hag hn hrc (Nat.zero_le k) (by omega)
          have hlowMask_eq : ∀ (a b : BitVec 64),
              (∀ k, k < s + 1 → a.getLsbD k = b.getLsbD k) →
              (a &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (s + 1) - 1)) =
              (b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (s + 1) - 1)) := by
            intro a b hab
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.getLsbD_and, bv64_mask_getLsbD (by omega : s + 1 ≤ 64) hk]
            by_cases hkl : k < s + 1
            · simp [hkl, hab k hkl]
            · simp [hkl]
          cases w with
          | W64 =>
            dsimp only [nBits, r, s, widthCases] at hgt hbits hlowMask_eq
            unfold Arm64.evalBitfield
            have hne64 : imms % 64 + 1 ≠ 64 := by omega
            simp only [show (Arm64.BitfieldOp.SBFM == .UBFM) = false from rfl,
              show (Arm64.BitfieldOp.SBFM == .SBFM) = true from rfl,
              show (imms % 64 + 1 == 64) = false from beq_eq_false_iff_ne.mpr hne64,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              show ¬ (imms % 64 ≥ immr % 64) by omega]
            rw [hlowMask_eq srcRe srcSh hbits, hbits (imms % 64) (by omega)]
          | W32 =>
            dsimp only [nBits, r, s, widthCases] at hgt hbits hlowMask_eq
            unfold Arm64.evalBitfield
            have hne32 : imms % 32 + 1 ≠ 32 := by omega
            simp only [show (Arm64.BitfieldOp.SBFM == .UBFM) = false from rfl,
              show (Arm64.BitfieldOp.SBFM == .SBFM) = true from rfl,
              show (imms % 32 + 1 == 32) = false from beq_eq_false_iff_ne.mpr hne32,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              show ¬ (imms % 32 ≥ immr % 32) by omega]
            have hsw : ∀ k, k < imms % 32 + 1 →
                ((srcRe.truncate 32).zeroExtend 64).getLsbD k =
                ((srcSh.truncate 32).zeroExtend 64).getLsbD k := by
              intro k hk
              simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                show k < 64 by omega, show k < 32 by omega, decide_true, Bool.true_and]
              exact hbits k hk
            rw [hlowMask_eq _ _ hsw, hsw (imms % 32) (by omega)]
        · cases htag
      · simp only [Bool.eq_false_iff.mpr hc2s, Bool.false_eq_true, ↓reduceIte] at htag
        -- Case 4: UBFM / SBFM with `r ≤ s` (`UBFX`, `SBFX`, `ASR`, `UXTB/H/W`, `SXTB/H/W`)
        by_cases hc3 : ((bitfieldIsUbfm op || bitfieldIsSbfm op) && decide (r ≤ s)) = true
        · simp only [hc3, ↓reduceIte] at htag
          simp only [Bool.and_eq_true, Bool.or_eq_true, bitfieldIsUbfm_iff, bitfieldIsSbfm_iff,
            decide_eq_true_eq] at hc3
          obtain ⟨hop, hle⟩ := hc3
          by_cases hrc : regTagBitRangeConc ps tn r (s - r + 1) = true
          · simp only [hrc, ↓reduceIte, Option.some.injEq] at htag; subst htag
            simp only [RegTag.agrees]
            have hbits : ∀ k, r ≤ k → k ≤ s → srcRe.getLsbD k = srcSh.getLsbD k :=
              fun k hk1 hk2 => regTagBitRangeConc_sound hag hn hrc hk1 (by omega)
            cases w with
            | W64 =>
              dsimp only [nBits, r, s, widthCases] at hle hbits
              unfold Arm64.evalBitfield; dsimp only
              split
              · rename_i hs1; simp only [Bool.and_eq_true, beq_iff_eq] at hs1
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                simp only [BitVec.getLsbD_ushiftRight]
                by_cases hsum : immr % 64 + k < 64
                · exact hbits (immr % 64 + k) (by omega) (by omega)
                · rw [BitVec.getLsbD_of_ge srcRe _ (by omega), BitVec.getLsbD_of_ge srcSh _ (by omega)]
              · split
                · rename_i hs2; simp only [Bool.and_eq_true, beq_iff_eq] at hs2
                  apply BitVec.eq_of_getLsbD_eq; intro k hk
                  simp only [BitVec.getLsbD_sshiftRight, show ¬ (64 ≤ k) by omega, decide_false,
                    Bool.not_false, Bool.true_and]
                  by_cases hsum : immr % 64 + k < 64
                  · simp only [hsum, ↓reduceIte]; exact hbits (immr % 64 + k) (by omega) (by omega)
                  · simp only [hsum, ↓reduceIte, BitVec.msb_eq_getLsbD_last]
                    exact hbits 63 (by omega) (by omega)
                · split
                  · rename_i hs3; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs3; omega
                  · have hextr : (srcRe >>> (immr % 64) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1)) =
                        (srcSh >>> (immr % 64) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1)) := by
                      apply BitVec.eq_of_getLsbD_eq; intro k hk
                      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                        bv64_mask_getLsbD (by omega : imms % 64 - immr % 64 + 1 ≤ 64) hk]
                      by_cases hkl : k < imms % 64 - immr % 64 + 1
                      · simp only [hkl, decide_true, Bool.and_true]
                        exact hbits (immr % 64 + k) (by omega) (by omega)
                      · simp [hkl]
                    rcases hop with rfl | rfl
                    · exact hextr
                    · dsimp only; rw [hextr, hbits (imms % 64) hle (Nat.le_refl _)]
            | W32 =>
              dsimp only [nBits, r, s, widthCases] at hle hbits
              unfold Arm64.evalBitfield; dsimp only
              split
              · rename_i hs1; simp only [Bool.and_eq_true, beq_iff_eq] at hs1
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
                  hk, decide_true, Bool.true_and]
                by_cases hk32 : k < 32
                · simp only [hk32, decide_true, Bool.true_and]
                  by_cases hsum : immr % 32 + k < 32
                  · simp only [show immr % 32 + k < 64 by omega, hsum, decide_true, Bool.true_and]
                    exact hbits (immr % 32 + k) (by omega) (by omega)
                  · simp [hsum]
                · simp [hk32]
              · split
                · rename_i hs2; simp only [Bool.and_eq_true, beq_iff_eq] at hs2
                  apply BitVec.eq_of_getLsbD_eq; intro k hk
                  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
                  by_cases hk32 : k < 32
                  · simp only [BitVec.getLsbD_sshiftRight,
                      show ¬ (32 ≤ k) by omega, decide_false, Bool.not_false, Bool.true_and]
                    by_cases hsum : immr % 32 + k < 32
                    · simp only [hsum, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
                      exact hbits (immr % 32 + k) (by omega) (by omega)
                    · simp only [hsum, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
                      exact hbits 31 (by omega) (by omega)
                  · simp [show 32 ≤ k by omega]
                · split
                  · rename_i hs3; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs3; omega
                  · have hextr : ((srcRe.truncate 32).zeroExtend 64 >>> (immr % 32) &&&
                          BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 32 - immr % 32 + 1) - 1)) =
                        ((srcSh.truncate 32).zeroExtend 64 >>> (immr % 32) &&&
                          BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 32 - immr % 32 + 1) - 1)) := by
                      apply BitVec.eq_of_getLsbD_eq; intro k hk
                      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                        bv64_mask_getLsbD (by omega : imms % 32 - immr % 32 + 1 ≤ 64) hk]
                      by_cases hkl : k < imms % 32 - immr % 32 + 1
                      · simp only [hkl, decide_true, Bool.and_true, BitVec.zeroExtend, BitVec.truncate,
                          BitVec.getLsbD_setWidth, show immr % 32 + k < 64 by omega,
                          show immr % 32 + k < 32 by omega, Bool.true_and]
                        exact hbits (immr % 32 + k) (by omega) (by omega)
                      · simp [hkl]
                    have hsign : ((srcRe.truncate 32).zeroExtend 64).getLsbD (imms % 32) =
                        ((srcSh.truncate 32).zeroExtend 64).getLsbD (imms % 32) := by
                      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                        show imms % 32 < 64 by omega, show imms % 32 < 32 by omega,
                        decide_true, Bool.true_and]
                      exact hbits (imms % 32) hle (Nat.le_refl _)
                    rcases hop with rfl | rfl
                    · dsimp only; rw [hextr]
                    · dsimp only; rw [hextr, hsign]
          · simp only [Bool.eq_false_iff.mpr hrc, Bool.false_eq_true, ↓reduceIte] at htag
            by_cases hub : (bitfieldIsUbfm op && r % 8 == 0 && (s + 1) % 8 == 0) = true
            · simp only [hub, ↓reduceIte, Option.some.injEq] at htag; subst htag
              simp only [Bool.and_eq_true, bitfieldIsUbfm_iff, beq_iff_eq] at hub
              obtain ⟨⟨rfl, hr8⟩, hs8⟩ := hub
              have hs_ne : s + 1 ≠ nBits := by
                intro heq; apply hc1; simp [bitfieldIsUbfm, heq]
              have hbit_ubfx : ∀ (d v : BitVec 64) (k : Nat), k < 64 →
                  (Arm64.evalBitfield w .UBFM d v immr imms).getLsbD k =
                    if k < s - r + 1 then v.getLsbD (r + k) else false := by
                intro d v k hk
                cases w with
                | W64 =>
                  dsimp only [nBits, r, s, widthCases] at hle hs_ne ⊢
                  unfold Arm64.evalBitfield
                  simp only [show (imms % 64 + 1 == 64) = false from beq_eq_false_iff_ne.mpr hs_ne,
                    Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    show (Arm64.BitfieldOp.UBFM == .SBFM) = false from rfl, Bool.false_and,
                    show decide (immr % 64 > imms % 64) = false from decide_eq_false (by omega),
                    show imms % 64 ≥ immr % 64 from hle,
                    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                    bv64_mask_getLsbD (by omega : imms % 64 - immr % 64 + 1 ≤ 64) hk]
                  by_cases hkl : k < imms % 64 - immr % 64 + 1 <;> simp [hkl]
                | W32 =>
                  dsimp only [nBits, r, s, widthCases] at hle hs_ne ⊢
                  unfold Arm64.evalBitfield
                  simp only [show (imms % 32 + 1 == 32) = false from beq_eq_false_iff_ne.mpr hs_ne,
                    Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    show (Arm64.BitfieldOp.UBFM == .SBFM) = false from rfl, Bool.false_and,
                    show decide (immr % 32 > imms % 32) = false from decide_eq_false (by omega),
                    show imms % 32 ≥ immr % 32 from hle,
                    BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
                  by_cases hkl : k < imms % 32 - immr % 32 + 1
                  · simp only [hkl, show k < 32 by omega, decide_true, Bool.true_and, ↓reduceIte,
                      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                      bv64_mask_getLsbD (by omega : imms % 32 - immr % 32 + 1 ≤ 64) hk,
                      Bool.and_true, BitVec.getLsbD_setWidth,
                      show immr % 32 + k < 64 by omega, show immr % 32 + k < 32 by omega]
                  · by_cases hk32 : k < 32
                    · simp only [hkl, hk32, decide_true, ↓reduceIte, BitVec.getLsbD_and,
                        bv64_mask_getLsbD (by omega : imms % 32 - immr % 32 + 1 ≤ 64) hk,
                        decide_false, Bool.and_false]
                    · simp [hkl, hk32]
              apply regTagOfFn_agrees; intro j hj
              by_cases hjlen : j < (s - r + 1) / 8
              · simp only [hjlen, decide_true, ↓reduceIte]
                have heq_b : ∀ d v : BitVec 64,
                    (Arm64.evalBitfield w .UBFM d v immr imms).extractLsb' (8 * j) 8 =
                      v.extractLsb' (8 * (r / 8 + j)) 8 := fun d v => by
                  apply BitVec.eq_of_getLsbD_eq; intro b hb
                  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                  rw [hbit_ubfx d v (8 * j + b) (by omega)]
                  have hlt : 8 * j + b < s - r + 1 := by omega
                  simp only [hlt, ↓reduceIte]; congr 1; omega
                rw [heq_b dstSh srcSh, heq_b dstRe srcRe]
                exact RegTag.agrees_byteTag hn (by omega)
              · simp only [hjlen, decide_false, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
                apply BitVec.eq_of_getLsbD_eq; intro b hb
                simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                rw [hbit_ubfx dstRe srcRe (8 * j + b) (by omega), hbit_ubfx dstSh srcSh (8 * j + b) (by omega)]
                have hge : ¬ (8 * j + b < s - r + 1) := by omega
                simp [hge]
            · simp only [Bool.eq_false_iff.mpr hub, Bool.false_eq_true, ↓reduceIte] at htag
              cases htag
        · simp only [Bool.eq_false_iff.mpr hc3, Bool.false_eq_true, ↓reduceIte] at htag
          -- Case 5: BFM (`BFXIL` when `r ≤ s`, `BFI` when `r > s`)
          by_cases hc4 : bitfieldIsBfm op = true
          · simp only [hc4, ↓reduceIte] at htag
            have hop_bfm : op = .BFM := (bitfieldIsBfm_iff op).mp hc4
            subst hop_bfm
            by_cases hle : r ≤ s
            · simp only [show decide (r ≤ s) = true from decide_eq_true hle, ↓reduceIte] at htag
              let len := s - r + 1
              change (if regTagBitRangeConc ps tn r len && regTagBitRangeConc ps td len (nBits - len) then
                  some .conc
                else if r % 8 == 0 && (s + 1) % 8 == 0 then
                  some (regTagOfFn fun j =>
                    if decide (j < len / 8) then tn.byteTag (r / 8 + j)
                    else if decide (j < nBytes) then td.byteTag j
                    else .conc)
                else some (regTagOfFn (bfmExtractByteTag ps nBytes r len td tn))) = some resTag at htag
              have hbit : ∀ (d v : BitVec 64) {k : Nat}, k < 64 →
                  (Arm64.evalBitfield w .BFM d v immr imms).getLsbD k =
                    if k < nBits then if k < len then v.getLsbD (r + k) else d.getLsbD k else false :=
                fun d v {_} hk => evalBitfield_bfm_le_getLsbD (w := w) (dst := d) (src := v) hle hk
              by_cases hall : (regTagBitRangeConc ps tn r len && regTagBitRangeConc ps td len (nBits - len)) = true
              · simp only [hall, ↓reduceIte, Option.some.injEq] at htag; subst htag
                simp only [Bool.and_eq_true] at hall
                simp only [RegTag.agrees]
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                rw [hbit dstRe srcRe hk, hbit dstSh srcSh hk]
                by_cases hkN : k < nBits
                · simp only [hkN, ↓reduceIte]
                  by_cases hkl : k < len
                  · simp only [hkl, ↓reduceIte]
                    exact regTagBitRangeConc_sound hag hn hall.1 (by omega) (by omega)
                  · simp only [hkl, ↓reduceIte]
                    exact regTagBitRangeConc_sound hag hd hall.2 (by omega) (by omega)
                · simp only [hkN, ↓reduceIte]
              · simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte] at htag
                by_cases hba : (r % 8 == 0 && (s + 1) % 8 == 0) = true
                · simp only [hba, ↓reduceIte, Option.some.injEq] at htag; subst htag
                  simp only [Bool.and_eq_true, beq_iff_eq] at hba
                  obtain ⟨hr8, hs8⟩ := hba
                  apply regTagOfFn_agrees; intro j hj
                  by_cases hjlen : j < len / 8
                  · simp only [hjlen, decide_true, ↓reduceIte]
                    have heq_b : ∀ d v : BitVec 64,
                        (Arm64.evalBitfield w .BFM d v immr imms).extractLsb' (8 * j) 8 =
                          v.extractLsb' (8 * (r / 8 + j)) 8 := fun d v => by
                      apply BitVec.eq_of_getLsbD_eq; intro b hb
                      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                      rw [hbit d v (by omega)]
                      have hkN : 8 * j + b < nBits := by omega
                      have hkl : 8 * j + b < len := by omega
                      simp only [hkN, hkl, ↓reduceIte]; congr 1; omega
                    rw [heq_b dstSh srcSh, heq_b dstRe srcRe]
                    exact RegTag.agrees_byteTag hn (by omega)
                  · simp only [hjlen, decide_false, Bool.false_eq_true, ↓reduceIte]
                    by_cases hjN : j < nBytes
                    · simp only [hjN, decide_true, ↓reduceIte]
                      have heq_b : ∀ d v : BitVec 64,
                          (Arm64.evalBitfield w .BFM d v immr imms).extractLsb' (8 * j) 8 =
                            d.extractLsb' (8 * j) 8 := fun d v => by
                        apply BitVec.eq_of_getLsbD_eq; intro b hb
                        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                        rw [hbit d v (by omega)]
                        have hkN : 8 * j + b < nBits := by omega
                        have hkl : ¬ (8 * j + b < len) := by omega
                        simp only [hkN, hkl, ↓reduceIte]
                      rw [heq_b dstSh srcSh, heq_b dstRe srcRe]
                      exact RegTag.agrees_byteTag hd hj
                    · simp only [hjN, decide_false, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
                      apply BitVec.eq_of_getLsbD_eq; intro b hb
                      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                      rw [hbit dstRe srcRe (by omega), hbit dstSh srcSh (by omega)]
                      have hkN : ¬ (8 * j + b < nBits) := by omega
                      simp only [hkN, ↓reduceIte]
                · simp only [Bool.eq_false_iff.mpr hba, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at htag
                  subst htag
                  apply regTagOfFn_agrees; intro j hj
                  unfold bfmExtractByteTag
                  by_cases hjhi : nBytes ≤ j
                  · simp only [hjhi, decide_true, ↓reduceIte, ByteTag.agrees]
                    apply BitVec.eq_of_getLsbD_eq; intro b hb
                    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                    rw [hbit dstRe srcRe (by omega), hbit dstSh srcSh (by omega)]
                    have hkN : ¬ (8 * j + b < nBits) := by omega
                    simp only [hkN, ↓reduceIte]
                  · simp only [hjhi, decide_false, Bool.false_eq_true, ↓reduceIte]
                    by_cases hjlo : 8 * (j + 1) ≤ len
                    · simp only [hjlo, decide_true, ↓reduceIte]
                      split
                      · rename_i hrc; simp only [ByteTag.agrees]
                        apply BitVec.eq_of_getLsbD_eq; intro b hb
                        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                        rw [hbit dstRe srcRe (by omega), hbit dstSh srcSh (by omega)]
                        have hkN : 8 * j + b < nBits := by omega
                        have hkl : 8 * j + b < len := by omega
                        simp only [hkN, hkl, ↓reduceIte]
                        exact regTagBitRangeConc_sound hag hn hrc (by omega) (by omega)
                      · trivial
                    · simp only [hjlo, decide_false, Bool.false_eq_true, ↓reduceIte]
                      by_cases hjout : len ≤ 8 * j
                      · simp only [hjout, decide_true, ↓reduceIte]
                        have heq_b : ∀ d v : BitVec 64,
                            (Arm64.evalBitfield w .BFM d v immr imms).extractLsb' (8 * j) 8 =
                              d.extractLsb' (8 * j) 8 := fun d v => by
                          apply BitVec.eq_of_getLsbD_eq; intro b hb
                          simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                          rw [hbit d v (by omega)]
                          have hkN : 8 * j + b < nBits := by omega
                          have hkl : ¬ (8 * j + b < len) := by omega
                          simp only [hkN, hkl, ↓reduceIte]
                        rw [heq_b dstSh srcSh, heq_b dstRe srcRe]
                        exact RegTag.agrees_byteTag hd hj
                      · simp only [hjout, decide_false, Bool.false_eq_true, ↓reduceIte]
                        split
                        · rename_i hrc; simp only [Bool.and_eq_true] at hrc
                          simp only [ByteTag.agrees]
                          apply BitVec.eq_of_getLsbD_eq; intro b hb
                          simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                          rw [hbit dstRe srcRe (by omega), hbit dstSh srcSh (by omega)]
                          have hkN : 8 * j + b < nBits := by omega
                          simp only [hkN, ↓reduceIte]
                          by_cases hkl : 8 * j + b < len
                          · simp only [hkl, ↓reduceIte]
                            exact regTagBitRangeConc_sound hag hn hrc.1 (by omega) (by omega)
                          · simp only [hkl, ↓reduceIte]
                            exact regTagBitRangeConc_sound hag hd hrc.2 (by omega) (by omega)
                        · trivial
            · simp only [show decide (r ≤ s) = false from decide_eq_false hle, Bool.false_eq_true, ↓reduceIte] at htag
              have hgt : s < r := by omega
              let len := s + 1
              let pos := nBits - r
              change (if pos % 8 == 0 && len % 8 == 0 then
                  some (regTagOfFn fun j =>
                    if decide (pos / 8 ≤ j) && decide (j < pos / 8 + len / 8) then
                      tn.byteTag (j - pos / 8)
                    else if decide (j < nBytes) then td.byteTag j
                    else .conc)
                else some (regTagOfFn (bfmInsertByteTag ps nBytes pos len td tn))) = some resTag at htag
              have hbit : ∀ (d v : BitVec 64) {k : Nat}, k < 64 →
                  (Arm64.evalBitfield w .BFM d v immr imms).getLsbD k =
                    if k < nBits then if pos ≤ k ∧ k < pos + len then v.getLsbD (k - pos) else d.getLsbD k else false :=
                fun d v {_} hk => evalBitfield_bfm_gt_getLsbD (w := w) (dst := d) (src := v) hgt hk
              by_cases hba : (pos % 8 == 0 && len % 8 == 0) = true
              · simp only [hba, ↓reduceIte, Option.some.injEq] at htag; subst htag
                simp only [Bool.and_eq_true, beq_iff_eq] at hba
                obtain ⟨hpos8, hlen8⟩ := hba
                apply regTagOfFn_agrees; intro j hj
                by_cases hband : (decide (pos / 8 ≤ j) && decide (j < pos / 8 + len / 8)) = true
                · simp only [hband, ↓reduceIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
                  have heq_b : ∀ d v : BitVec 64,
                      (Arm64.evalBitfield w .BFM d v immr imms).extractLsb' (8 * j) 8 =
                        v.extractLsb' (8 * (j - pos / 8)) 8 := fun d v => by
                    apply BitVec.eq_of_getLsbD_eq; intro b hb
                    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                    rw [hbit d v (by omega)]
                    have hkN : 8 * j + b < nBits := by omega
                    have hin : pos ≤ 8 * j + b ∧ 8 * j + b < pos + len := by omega
                    simp only [hkN, hin, and_self, ↓reduceIte]; congr 1; omega
                  rw [heq_b dstSh srcSh, heq_b dstRe srcRe]
                  exact RegTag.agrees_byteTag hn (by omega)
                · simp only [Bool.eq_false_iff.mpr hband, Bool.false_eq_true, ↓reduceIte]
                  have hnotB : ¬ (pos / 8 ≤ j ∧ j < pos / 8 + len / 8) := by
                    intro ⟨h1', h2'⟩; exact hband (by simp [h1', h2'])
                  by_cases hjN : j < nBytes
                  · simp only [hjN, decide_true, ↓reduceIte]
                    have heq_b : ∀ d v : BitVec 64,
                        (Arm64.evalBitfield w .BFM d v immr imms).extractLsb' (8 * j) 8 =
                          d.extractLsb' (8 * j) 8 := fun d v => by
                      apply BitVec.eq_of_getLsbD_eq; intro b hb
                      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                      rw [hbit d v (by omega)]
                      have hkN : 8 * j + b < nBits := by omega
                      have hout : ¬ (pos ≤ 8 * j + b ∧ 8 * j + b < pos + len) := by omega
                      simp only [hkN, hout, ↓reduceIte]
                    rw [heq_b dstSh srcSh, heq_b dstRe srcRe]
                    exact RegTag.agrees_byteTag hd hj
                  · simp only [hjN, decide_false, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
                    apply BitVec.eq_of_getLsbD_eq; intro b hb
                    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                    rw [hbit dstRe srcRe (by omega), hbit dstSh srcSh (by omega)]
                    have hkN : ¬ (8 * j + b < nBits) := by omega
                    simp only [hkN, ↓reduceIte]
              · simp only [Bool.eq_false_iff.mpr hba, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at htag
                subst htag
                apply regTagOfFn_agrees; intro j hj
                unfold bfmInsertByteTag
                by_cases hjhi : nBytes ≤ j
                · simp only [hjhi, decide_true, ↓reduceIte, ByteTag.agrees]
                  apply BitVec.eq_of_getLsbD_eq; intro b hb
                  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                  rw [hbit dstRe srcRe (by omega), hbit dstSh srcSh (by omega)]
                  have hkN : ¬ (8 * j + b < nBits) := by omega
                  simp only [hkN, ↓reduceIte]
                · simp only [hjhi, decide_false, Bool.false_eq_true, ↓reduceIte]
                  by_cases hout : (decide (8 * (j + 1) ≤ pos) || decide (pos + len ≤ 8 * j)) = true
                  · simp only [hout, ↓reduceIte]
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hout
                    have heq_b : ∀ d v : BitVec 64,
                        (Arm64.evalBitfield w .BFM d v immr imms).extractLsb' (8 * j) 8 =
                          d.extractLsb' (8 * j) 8 := fun d v => by
                      apply BitVec.eq_of_getLsbD_eq; intro b hb
                      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                      rw [hbit d v (by omega)]
                      have hkN : 8 * j + b < nBits := by omega
                      have hnot : ¬ (pos ≤ 8 * j + b ∧ 8 * j + b < pos + len) := by omega
                      simp only [hkN, hnot, ↓reduceIte]
                    rw [heq_b dstSh srcSh, heq_b dstRe srcRe]
                    exact RegTag.agrees_byteTag hd hj
                  · simp only [Bool.eq_false_iff.mpr hout, Bool.false_eq_true, ↓reduceIte]
                    by_cases hbits8 :
                        (bfmInsertBitOk ps pos len td tn j 0 && bfmInsertBitOk ps pos len td tn j 1 &&
                         bfmInsertBitOk ps pos len td tn j 2 && bfmInsertBitOk ps pos len td tn j 3 &&
                         bfmInsertBitOk ps pos len td tn j 4 && bfmInsertBitOk ps pos len td tn j 5 &&
                         bfmInsertBitOk ps pos len td tn j 6 && bfmInsertBitOk ps pos len td tn j 7) = true
                    · simp only [hbits8, ↓reduceIte, ByteTag.agrees]
                      simp only [Bool.and_eq_true] at hbits8
                      apply BitVec.eq_of_getLsbD_eq; intro b hb
                      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
                      rw [hbit dstRe srcRe (by omega), hbit dstSh srcSh (by omega)]
                      have hkN : 8 * j + b < nBits := by omega
                      simp only [hkN, ↓reduceIte]
                      have hbok : bfmInsertBitOk ps pos len td tn j b = true := by
                        match b, hb with
                        | 0, _ => exact hbits8.1.1.1.1.1.1.1
                        | 1, _ => exact hbits8.1.1.1.1.1.1.2
                        | 2, _ => exact hbits8.1.1.1.1.1.2
                        | 3, _ => exact hbits8.1.1.1.1.2
                        | 4, _ => exact hbits8.1.1.1.2
                        | 5, _ => exact hbits8.1.1.2
                        | 6, _ => exact hbits8.1.2
                        | 7, _ => exact hbits8.2
                      unfold bfmInsertBitOk at hbok
                      dsimp only at hbok
                      by_cases hin : (decide (pos ≤ 8 * j + b) && decide (8 * j + b < pos + len)) = true
                      · rw [hin] at hbok; simp only [↓reduceIte] at hbok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
                        simp only [hin, and_self, ↓reduceIte]
                        exact regTagBitConc_sound hag hn hbok
                      · have hinF := Bool.eq_false_iff.mpr hin
                        rw [hinF] at hbok; simp only [Bool.false_eq_true, ↓reduceIte] at hbok
                        have hnotIn : ¬ (pos ≤ 8 * j + b ∧ 8 * j + b < pos + len) := by
                          intro ⟨h1', h2'⟩; exact hin (by simp [h1', h2'])
                        simp only [hnotIn, ↓reduceIte]
                        exact regTagBitConc_sound hag hd hbok
                    · simp only [Bool.eq_false_iff.mpr hbits8, Bool.false_eq_true, ↓reduceIte, ByteTag.agrees]
          · simp only [Bool.eq_false_iff.mpr hc4, Bool.false_eq_true, ↓reduceIte] at htag
            cases htag

private theorem evalBitfieldPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.BitfieldOp}
    {rd rn : Arm64.Reg} {immr imms : Nat}
    (hstep : evalBitfieldPartial ps w op rd rn immr imms = some ps') :
    ps'.Agrees ρ (Arm64.execBitfield w op rd rn immr imms s) := by
  unfold evalBitfieldPartial at hstep
  simp only at hstep
  have htn := getRegTagByWidth_agrees hag w rn
  have htd := getRegTagByWidth_agrees hag w rd
  have hin := getRegTagByWidth_idsLt hag w rn
  have hid := getRegTagByWidth_idsLt hag w rd
  by_cases h1 : ((getRegTagByWidth ps w rn).isConc && (!bitfieldIsBfm op || (getRegTagByWidth ps w rd).isConc)) = true
  · simp only [h1, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
    subst hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
    have hsrc := readReg_eq_of_tag_isConc hag h1.1
    have hres : Arm64.evalBitfield w op (s.readReg w rd) (s.readReg w rn) immr imms =
        Arm64.evalBitfield w op (ps.fs.readReg w rd) (ps.fs.readReg w rn) immr imms := by
      rw [hsrc]
      rcases h1.2 with hnb | hdc
      · have hne : op ≠ .BFM := fun h => by subst h; simp [bitfieldIsBfm] at hnb
        exact evalBitfield_dst_indep hne _ _ _ _ _
      · rw [readReg_eq_of_tag_isConc hag hdc]
    simpa [Arm64.execBitfield, hres] using
      Arm64PartialFastState.advancePc_agrees (setRegByWidthConc_agrees hag w rd _)
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hbf : partialBitfieldTag ps w op (getRegTagByWidth ps w rd) (getRegTagByWidth ps w rn) immr imms with
    | none =>
      rw [hbf] at hstep
      cases hset : setRegByWidthChecked ps w rd 0#64 .unknown with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have h1' := setRegByWidthChecked_agrees hag w rd
          (aval := Arm64.evalBitfield w op (s.readReg w rd) (s.readReg w rn) immr imms)
          (tag := .unknown) trivial trivial hset
        simpa [Arm64.execBitfield] using Arm64PartialFastState.advancePc_agrees h1'
    | some tag' =>
      rw [hbf] at hstep
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps w rd
          (Arm64.evalBitfield w op (ps.fs.readReg w rd) (ps.fs.readReg w rn) immr imms) tag' with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htag' := partialBitfieldTag_sound hag htd htn hbf
        have hids' := partialBitfieldTag_idsLt hid hin hbf
        have h1' := setRegByWidthChecked_agrees hag w rd htag' hids' hset
        simpa [Arm64.execBitfield] using Arm64PartialFastState.advancePc_agrees h1'

private theorem evalCondSelectElse_sound {ρ : Nat → BitVec 64} {n : Nat}
    (w : Arm64.Width) (op : Arm64.CondSelectOp) {v av : BitVec 64} {t : RegTag}
    (hv : t.agrees ρ v av) (hi : t.idsLt n) :
    let aRes :=
      match op with
      | .CSEL => av
      | .CSINC => av + 1#64
      | .CSINV => ~~~av
      | .CSNEG => 0#64 - av
    (evalCondSelectElse w op v t).2.agrees ρ (evalCondSelectElse w op v t).1 aRes ∧
    (evalCondSelectElse w op v t).2.idsLt n := by
  cases op with
  | CSEL => exact ⟨hv, hi⟩
  | CSINC =>
    simp only [evalCondSelectElse]
    split
    · rename_i hc
      rw [regTag_eq_conc_of_isConc hc] at hv
      simp only [RegTag.agrees] at hv
      exact ⟨by simp [RegTag.agrees, hv], trivial⟩
    · cases w with
      | W32 => exact ⟨trivial, trivial⟩
      | W64 => exact ⟨RegTag.agrees_addOff hv, regTag_idsLt_addOff hi 1#64⟩
  | CSINV =>
    simp only [evalCondSelectElse]
    split
    · rename_i hc
      rw [regTag_eq_conc_of_isConc hc] at hv
      simp only [RegTag.agrees] at hv
      exact ⟨by simp [RegTag.agrees, hv], trivial⟩
    · exact ⟨trivial, trivial⟩
  | CSNEG =>
    simp only [evalCondSelectElse]
    split
    · rename_i hc
      rw [regTag_eq_conc_of_isConc hc] at hv
      simp only [RegTag.agrees] at hv
      exact ⟨by simp [RegTag.agrees, hv], trivial⟩
    · exact ⟨trivial, trivial⟩

private theorem evalCondSelectPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (hag : ps.Agrees ρ s)
    {w : Arm64.Width} {op : Arm64.CondSelectOp} {rd rn rm : Arm64.Reg} {cond : Arm64.CondCode}
    (hstep : evalCondSelectPartial ps w op rd rn rm cond = some ps') :
    ps'.Agrees ρ (Arm64.execCondSelect w op rd rn rm cond s) := by
  unfold evalCondSelectPartial at hstep
  by_cases hbad : (ps.pstatePoison && !condIsAlways cond) = true
  · simp [hbad] at hstep
  · have hok : (ps.pstatePoison && !condIsAlways cond) = false := Bool.eq_false_iff.mpr hbad
    simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep
    have hcond := conditionHolds_eq hag hok
    unfold Arm64.execCondSelect
    rw [hcond]
    by_cases hh : Arm64.ConditionHolds cond ps.fs.pstate = true
    · simp only [hh, ↓reduceIte] at hstep ⊢
      cases hset : setRegByWidthChecked ps w rd (ps.fs.readReg w rn) (getRegTagByWidth ps w rn) with
      | none => simp [hset] at hstep
      | some ps1 =>
        simp only [hset] at hstep
        injection hstep with hps'; subst hps'
        have h1 := setRegByWidthChecked_agrees hag w rd
          (getRegTagByWidth_agrees hag w rn) (getRegTagByWidth_idsLt hag w rn) hset
        exact Arm64PartialFastState.advancePc_agrees h1
    · have hhf : Arm64.ConditionHolds cond ps.fs.pstate = false := Bool.eq_false_iff.mpr hh
      simp only [hhf, Bool.false_eq_true, ↓reduceIte, forceBv64_eq] at hstep ⊢
      cases hset : setRegByWidthChecked ps w rd
          (evalCondSelectElse w op (ps.fs.readReg w rm) (getRegTagByWidth ps w rm)).1
          (evalCondSelectElse w op (ps.fs.readReg w rm) (getRegTagByWidth ps w rm)).2 with
      | none => simp [hset] at hstep
      | some ps1 =>
        simp only [hset] at hstep
        injection hstep with hps'; subst hps'
        obtain ⟨htag', hids'⟩ := evalCondSelectElse_sound w op
          (getRegTagByWidth_agrees hag w rm) (getRegTagByWidth_idsLt hag w rm)
        have h1 := setRegByWidthChecked_agrees hag w rd htag' hids' hset
        exact Arm64PartialFastState.advancePc_agrees h1

private theorem fromZRBits_ne_sp (b : BitVec 5) : Arm64.Reg.fromZRBits b ≠ .sp := by
  unfold Arm64.Reg.fromZRBits
  split <;> intro h <;> cases h

private theorem evalFmovGprVecPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (hag : ps.Agrees ρ s)
    {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : BitVec 5}
    (hstep : evalFmovGprVecPartial ps sf ftype rmode opcode rn rd = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s) ∧
    (Arm64.execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s).mem = s.mem := by
  unfold evalFmovGprVecPartial at hstep
  unfold Arm64.execInstPure
  simp only
  by_cases hop6 : (opcode == 0b110#3) = true
  · simp only [hop6, ↓reduceIte] at hstep ⊢
    by_cases hc1 : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
    · simp only [hc1, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep
      have hlo := VRegTag.agrees_toLoRegTag (hag.readVReg_agrees rn)
      have hids := vregTag_idsLt_toLoRegTag (hag.vregTagsIdsLt rn)
      have h1 := Arm64PartialFastState.setReg32_agrees hag (Arm64.Reg.fromZRBits rd) hlo hids
        (fun hsp => absurd hsp (fromZRBits_ne_sp rd))
      simp only [truncate_extractLsb_0_64_32] at h1
      exact ⟨by simpa [Arm64FastState.readVReg32, Arm64.CpuState.readVReg32] using Arm64PartialFastState.advancePc_agrees h1, rfl⟩
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      by_cases hc2 : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
      · simp only [hc2, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        have hlo := VRegTag.agrees_toLoRegTag (hag.readVReg_agrees rn)
        have hids := vregTag_idsLt_toLoRegTag (hag.vregTagsIdsLt rn)
        rw [← truncate_eq_extractLsb_0_64, ← truncate_eq_extractLsb_0_64] at hlo
        have h1 := Arm64PartialFastState.setReg64_agrees hag (Arm64.Reg.fromZRBits rd) hlo hids
          (fun hsp => absurd hsp (fromZRBits_ne_sp rd))
        exact ⟨by simpa [Arm64FastState.readVReg64, Arm64.CpuState.readVReg64] using Arm64PartialFastState.advancePc_agrees h1, rfl⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        by_cases hc3 : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true
        · simp only [hc3, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          have hhi := VRegTag.agrees_toHiRegTag (hag.readVReg_agrees rn)
          have hids := vregTag_idsLt_toHiRegTag (hag.vregTagsIdsLt rn)
          have h1 := Arm64PartialFastState.setReg64_agrees hag (Arm64.Reg.fromZRBits rd) hhi hids
            (fun hsp => absurd hsp (fromZRBits_ne_sp rd))
          exact ⟨Arm64PartialFastState.advancePc_agrees h1, rfl⟩
        · simp [hc3] at hstep
  · simp only [hop6, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    by_cases hop7 : (opcode == 0b111#3) = true
    · simp only [hop7, ↓reduceIte] at hstep ⊢
      by_cases hc1 : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
      · simp only [hc1, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        have htr := RegTag.agrees_trunc32_zeroExtend (hag.readReg64_agrees (Arm64.Reg.fromZRBits rn))
        have hvt := VRegTag.agrees_ofLo64 htr
        have hids := vregTag_idsLt_ofLo64
          (Arm64PartialFastState.RegTag.idsLt_trunc32 (hag.readReg64_idsLt (Arm64.Reg.fromZRBits rn)))
        rw [← zeroExtend128_32_eq_append, ← zeroExtend128_32_eq_append] at hvt
        have h1 := Arm64PartialFastState.setVReg_agrees hag rd hvt hids
        exact ⟨by simpa [Arm64FastState.readReg32, Arm64.CpuState.readReg32, Arm64.CpuState.writeVReg32] using Arm64PartialFastState.advancePc_agrees h1, rfl⟩
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        by_cases hc2 : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
        · simp only [hc2, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          have hvt := VRegTag.agrees_ofLo64 (hag.readReg64_agrees (Arm64.Reg.fromZRBits rn))
          have hids := vregTag_idsLt_ofLo64 (hag.readReg64_idsLt (Arm64.Reg.fromZRBits rn))
          rw [← zeroExtend128_eq_append, ← zeroExtend128_eq_append] at hvt
          have h1 := Arm64PartialFastState.setVReg_agrees hag rd hvt hids
          exact ⟨by simpa [Arm64.CpuState.writeVReg64] using Arm64PartialFastState.advancePc_agrees h1, rfl⟩
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases hc3 : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true
          · simp only [hc3, ↓reduceIte, Option.some.injEq] at hstep ⊢
            subst hstep
            have hlo : (ps.getVRegTag rd).lo8.agrees ρ
                ((ps.fs.readVReg rd).truncate 64) ((s.readVReg128 rd).truncate 64) := by
              rw [truncate_eq_extractLsb_0_64, truncate_eq_extractLsb_0_64]
              exact ((VRegTag.agrees_iff_halves ρ _ _ _).mp (hag.readVReg_agrees rd)).1
            have hhi : (ps.getGprTag (Arm64.Reg.fromZRBits rn)).toByteTag8.agrees ρ
                (ps.fs.readReg64 (Arm64.Reg.fromZRBits rn))
                (s.readReg64 (Arm64.Reg.fromZRBits rn)) :=
              RegTag.agrees_toByteTag8 (hag.readReg64_agrees (Arm64.Reg.fromZRBits rn))
            have hvt : (VRegTag.ofByteTag8s (ps.getVRegTag rd).lo8
                (ps.getGprTag (Arm64.Reg.fromZRBits rn)).toByteTag8).agrees ρ
                (ps.fs.readReg64 (Arm64.Reg.fromZRBits rn) ++ (ps.fs.readVReg rd).truncate 64)
                (s.readReg64 (Arm64.Reg.fromZRBits rn) ++ (s.readVReg128 rd).truncate 64) := by
              rw [VRegTag.agrees_ofByteTag8s_iff, extractLsb_0_64_append, extractLsb_0_64_append,
                extractLsb_64_64_append, extractLsb_64_64_append]
              exact ⟨hlo, hhi⟩
            have hids := Arm64PartialFastState.VRegTag.idsLt_ofByteTag8s
              (hag.vregTagsIdsLt rd).1
              (Arm64PartialFastState.RegTag.idsLt_toByteTag8
                (hag.readReg64_idsLt (Arm64.Reg.fromZRBits rn)))
            have h1 := Arm64PartialFastState.setVReg_agrees hag rd hvt hids
            exact ⟨Arm64PartialFastState.advancePc_agrees h1, rfl⟩
          · simp [hc3] at hstep
    · simp [hop7] at hstep

private theorem evalCbzPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {isNonZero : Bool}
    {rt : Arm64.Reg} {offset : BitVec 64}
    (hstep : evalCbzPartial ps w isNonZero rt offset = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.cbz w isNonZero rt offset) s) := by
  unfold evalCbzPartial at hstep
  simp only at hstep
  by_cases hc : (getRegTagByWidth ps w rt).isConc = true
  · simp only [hc, ↓reduceIte] at hstep
    have hval := readReg_eq_of_tag_isConc hag hc
    simp only [Arm64.execInstPure, hval, hag.pc]
    by_cases htk : (if isNonZero then (ps.fs.readReg w rt == 0#64) != true
                    else (ps.fs.readReg w rt == 0#64)) = true
    · simp only [htk, ↓reduceIte, forceBv64_eq] at hstep ⊢
      injection hstep with hps'; subst hps'
      exact Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
    · simp only [htk] at hstep ⊢
      injection hstep with hps'; subst hps'
      exact Arm64PartialFastState.advancePc_agrees hag
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep
    cases w with
    | W32 =>
      simp only [widthCases] at hstep
      cases ht : ps.getGprTag rt with
      | conc | unknown | relPtr _ _ | negRelPtr _ _ => simp [ht] at hstep
      | bytes bs =>
        simp only [ht] at hstep
        by_cases hok : (byteTagIsConcVal ps bs.b0 && byteTagIsConcVal ps bs.b1 &&
            byteTagIsConcVal ps bs.b2 && byteTagIsConcVal ps bs.b3) = true
        · simp only [hok, ↓reduceIte] at hstep
          simp only [Bool.and_eq_true] at hok
          obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hok
          have hreg := hag.readReg64_agrees rt
          rw [ht] at hreg
          have hval : s.readReg .W32 rt = ps.fs.readReg .W32 rt := by
            apply BitVec.eq_of_getLsbD_eq
            intro k hk
            simp only [Arm64.CpuState.readReg, Arm64.CpuState.readReg32,
              Arm64FastState.readReg, Arm64FastState.readReg32,
              BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true,
              Bool.true_and]
            by_cases hk32 : k < 32
            · simp only [hk32, decide_true, Bool.true_and]
              have hj : k / 8 < 4 := by omega
              have hr : k % 8 < 8 := Nat.mod_lt _ (by omega)
              have hcb : byteTagIsConcVal ps (bs.get (k / 8)) = true := by
                match hq : k / 8, hj with
                | 0, _ => exact hb0 | 1, _ => exact hb1
                | 2, _ => exact hb2 | 3, _ => exact hb3
              have hbyte := byteTagIsConcVal_eq hag (hreg (k / 8) (by omega)) hcb
              have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) hbyte
              simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and] at hbit
              have hmul : 8 * (k / 8) + k % 8 = k := by omega
              rwa [hmul] at hbit
            · simp [hk32]
          simp only [Arm64.execInstPure, hval, hag.pc]
          by_cases htk : (if isNonZero then (ps.fs.readReg .W32 rt == 0#64) != true
                          else (ps.fs.readReg .W32 rt == 0#64)) = true
          · simp only [htk, ↓reduceIte, forceBv64_eq] at hstep ⊢
            injection hstep with hps'; subst hps'
            exact Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
          · simp only [htk] at hstep ⊢
            injection hstep with hps'; subst hps'
            exact Arm64PartialFastState.advancePc_agrees hag
        · simp [hok] at hstep
    | W64 =>
      simp only [widthCases] at hstep
      cases ht : ps.getGprTag rt with
      | conc | unknown | negRelPtr _ _ => simp [ht] at hstep
      | relPtr id off =>
        simp only [ht] at hstep
        by_cases hin : isActiveRelPtrInBounds ps id off = true
        · simp only [hin, ↓reduceIte] at hstep
          have hreg := hag.readReg64_agrees rt
          rw [ht] at hreg
          have hne := relPtr_ne_zero_of_inBounds hag hin
          have hnz : (s.readReg .W64 rt == 0#64) = false := by
            rw [beq_eq_false_iff_ne]
            simpa [Arm64.CpuState.readReg, hreg.2] using hne
          simp only [Arm64.execInstPure, hnz, hag.pc]
          cases isNonZero
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            simpa using Arm64PartialFastState.advancePc_agrees hag
          · simp only [↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
            subst hstep
            simpa using Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
        · simp [hin] at hstep
      | bytes bs =>
        simp only [ht] at hstep
        by_cases hok : byteTag8AllConcVal ps bs = true
        · simp only [hok, ↓reduceIte] at hstep
          have hreg := hag.readReg64_agrees rt
          rw [ht] at hreg
          have hval : s.readReg .W64 rt = ps.fs.readReg .W64 rt :=
            byteTag8AllConcVal_eq hag hreg hok
          simp only [Arm64.execInstPure, hval, hag.pc]
          by_cases htk : (if isNonZero then (ps.fs.readReg .W64 rt == 0#64) != true
                          else (ps.fs.readReg .W64 rt == 0#64)) = true
          · simp only [htk, ↓reduceIte, forceBv64_eq] at hstep ⊢
            injection hstep with hps'; subst hps'
            exact Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
          · simp only [htk] at hstep ⊢
            injection hstep with hps'; subst hps'
            exact Arm64PartialFastState.advancePc_agrees hag
        · simp [hok] at hstep

private theorem evalTbzPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {isNonZero : Bool}
    {rt : Arm64.Reg} {bitPos : Nat} {offset : BitVec 64}
    (hstep : evalTbzPartial ps isNonZero rt bitPos offset = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.tbz w isNonZero rt bitPos offset) s) := by
  unfold evalTbzPartial at hstep
  by_cases hok : canResolveBit ps (ps.getGprTag rt) bitPos = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    have hbit := canResolveBit_sound hag hok
    simp only [Arm64.execInstPure, hbit, hag.pc]
    cases htk : ((ps.fs.readReg64 rt).getLsbD bitPos == isNonZero)
    · simp only [htk, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      injection hstep with hps'; subst hps'
      exact Arm64PartialFastState.advancePc_agrees hag
    · simp only [htk, ↓reduceIte, forceBv64_eq] at hstep ⊢
      injection hstep with hps'; subst hps'
      exact Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
  · simp [hok] at hstep

private theorem evalSysRegPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {isRead : Bool} {sysreg : BitVec 15}
    {rt : Arm64.Reg}
    (hstep : evalSysRegPartial ps isRead sysreg rt = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.sysReg isRead sysreg rt) s) ∧
    (Arm64.execInstPure (.sysReg isRead sysreg rt) s).mem = s.mem := by
  unfold evalSysRegPartial at hstep
  unfold Arm64.execInstPure
  simp only
  by_cases h1 : (sysreg == 0x5e82#15) = true
  · simp only [h1, ↓reduceIte] at hstep ⊢
    cases isRead
    · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      by_cases hc : (ps.getGprTag rt).isConc = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hv := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hc)
        rw [hv]
        exact ⟨Arm64PartialFastState.advancePc_agrees (setTpidrEl0_agrees hag _), rfl⟩
      · simp [hc] at hstep
    · simp only [↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep
      rw [hag.tpidrEl0]
      exact ⟨Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setReg64Conc_agrees hag rt _), rfl⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    by_cases h2 : (sysreg == 0x5a21#15) = true
    · have hn10 : (sysreg == 0x5a10#15) = false := by
        rw [beq_iff_eq] at h2; subst h2; decide
      have hn20 : (sysreg == 0x5a20#15) = false := by
        rw [beq_iff_eq] at h2; subst h2; decide
      simp only [h2, hn10, hn20, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases isRead
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        by_cases hc : (getRegTagByWidth ps .W32 rt).isConc = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          have h32 := regTag_lo32_eq_of_trunc32_conc (hag.readReg64_agrees rt) hc
          rw [h32]
          exact ⟨Arm64PartialFastState.advancePc_agrees
            (Arm64PartialFastState.setFpsr_agrees hag _), rfl⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          exact ⟨Arm64PartialFastState.advancePc_agrees
            (Arm64PartialFastState.poisonFpsr_agrees hag _), rfl⟩
      · simp only [↓reduceIte] at hstep ⊢
        by_cases hp : ps.fpsrPoison = false
        · simp only [hp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          rw [hag.fpsr hp]
          exact ⟨Arm64PartialFastState.advancePc_agrees
            (Arm64PartialFastState.setReg64Conc_agrees hag rt _), rfl⟩
        · have hpt : ps.fpsrPoison = true := by cases h : ps.fpsrPoison <;> simp_all
          simp only [hpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hset : setRegByWidthChecked ps .W32 rt 0#64 .unknown with
          | none => simp [hset] at hstep
          | some ps1 =>
            simp only [hset, Option.some.injEq] at hstep
            subst hstep
            have h1 := setRegByWidthChecked_agrees hag .W32 rt
              (aval := s.fpsr.zeroExtend 64) (tag := .unknown) trivial trivial hset
            have htr : ((s.fpsr.zeroExtend 64).truncate 32).zeroExtend 64 = s.fpsr.zeroExtend 64 := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
            refine ⟨by simpa [Arm64.CpuState.writeReg, htr] using Arm64PartialFastState.advancePc_agrees h1, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      by_cases h3 : (sysreg == 0x5a10#15) = true
      · simp only [h3, ↓reduceIte] at hstep ⊢
        cases isRead
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases hc : (getRegTagByWidth ps .W32 rt).isConc = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have h32 := regTag_lo32_eq_of_trunc32_conc (hag.readReg64_agrees rt) hc
            have hex : (s.readReg64 rt).extractLsb' 28 4 = (ps.fs.readReg64 rt).extractLsb' 28 4 := by
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              have hbit := congrArg (fun b : BitVec 32 => b.getLsbD (28 + i)) h32
              simp only [BitVec.truncate, BitVec.getLsbD_setWidth, show 28 + i < 32 by omega, decide_true,
                Bool.true_and] at hbit
              simpa [BitVec.getLsbD_extractLsb', hi] using hbit
            rw [hex]
            refine ⟨by simpa [canonPState_eq] using Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setPState_agrees hag _), rfl⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            exact ⟨Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.poisonPState_agrees hag _), rfl⟩
        · simp only [↓reduceIte] at hstep ⊢
          by_cases hp : ps.pstatePoison = false
          · simp only [hp, Bool.not_false, ↓reduceIte, forceBv64_eq, Option.some.injEq] at hstep
            subst hstep
            rw [hag.pstate hp]
            exact ⟨Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setReg64Conc_agrees hag rt _), rfl⟩
          · simp [hp] at hstep
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        by_cases h4 : (sysreg == 0x5a20#15) = true
        · simp only [h4, ↓reduceIte] at hstep ⊢
          cases isRead
          · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            by_cases hc : ((ps.getGprTag rt).isConc && (ps.fs.readReg64 rt == 0#64)) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              have hv := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hc.1)
              simp only [hv, hc.2, beq_self_eq_true, ↓reduceIte]
              exact ⟨Arm64PartialFastState.advancePc_agrees hag, rfl⟩
            · simp [hc] at hstep
          · simp only [↓reduceIte, Option.some.injEq] at hstep ⊢
            subst hstep
            exact ⟨Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setReg64Conc_agrees hag rt 0#64), rfl⟩
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases h5 : (sysreg == 0x5807#15) = true
          · simp only [h5, ↓reduceIte] at hstep ⊢
            cases isRead
            · simp at hstep
            · simp only [↓reduceIte, Option.some.injEq] at hstep ⊢
              subst hstep
              exact ⟨Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setReg64Conc_agrees hag rt 4#64), rfl⟩
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            by_cases h6 : (sysreg == 0x5a15#15) = true
            · simp only [h6, ↓reduceIte] at hstep ⊢
              cases isRead
              · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                by_cases hb : canResolveBit ps (ps.getGprTag rt) 24 = true
                · simp only [hb, ↓reduceIte, Option.some.injEq] at hstep
                  subst hstep
                  rw [canResolveBit_sound hag hb]
                  exact ⟨Arm64PartialFastState.advancePc_agrees
                    (Arm64PartialFastState.setDit_agrees hag _), rfl⟩
                · simp [hb] at hstep
              · simp only [↓reduceIte] at hstep ⊢
                by_cases hdit : ps.ditPoison = false
                · simp only [hdit, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
                  subst hstep
                  rw [hag.dit hdit]
                  exact ⟨Arm64PartialFastState.advancePc_agrees
                    (Arm64PartialFastState.setReg64Conc_agrees hag rt _), rfl⟩
                · have hdt : ps.ditPoison = true := by cases h : ps.ditPoison <;> simp_all
                  simp [hdt] at hstep
            · simp [h6] at hstep

private theorem setPState_opt_mem (s : Arm64.State) (optPs : Option Arm64.PState) :
    (match optPs with | some p => s.setPState p | none => s).mem = s.mem := by
  cases optPs <;> rfl

private theorem evalAddSubImmPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.AddSubOp}
    {rd rn : Arm64.Reg} {imm12 : BitVec 12} {shift12 : Bool}
    (hstep : evalAddSubImmPartial ps w op rd rn imm12 shift12 = some ps') :
    ps'.Agrees ρ (Arm64.execAddSubImm w op rd rn imm12 shift12 s) ∧
    (Arm64.execAddSubImm w op rd rn imm12 shift12 s).mem = s.mem := by
  have hag' := evalAddSubCore_sound hag w op rd
    (getRegTagByWidth_agrees hag w rn) (ty := .conc) rfl
    (getRegTagByWidth_idsLt hag w rn) trivial (fun h => Bool.noConfusion h) hstep
  exact ⟨hag', setPState_opt_mem _ _⟩

private theorem evalAddSubShiftPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.AddSubOp}
    {rd rn rm : Arm64.Reg} {shift : Arm64.ShiftType} {amount : Nat}
    (hstep : evalAddSubShiftPartial ps w op rd rn rm shift amount = some ps') :
    ps'.Agrees ρ (Arm64.execAddSubShift w op rd rn rm shift amount s) ∧
    (Arm64.execAddSubShift w op rd rn rm shift amount s).mem = s.mem := by
  have hw : w = .W32 → s.readReg w rm = ((s.readReg w rm).truncate 32).zeroExtend 64 := by
    intro h; subst h
    apply BitVec.eq_of_toNat_eq
    simp [Arm64.CpuState.readReg, Arm64.CpuState.readReg32, BitVec.truncate, BitVec.zeroExtend,
      BitVec.toNat_setWidth]
  obtain ⟨hy, hiy⟩ := evalShiftOperand_sound w (getRegTagByWidth_agrees hag w rm)
    (getRegTagByWidth_idsLt hag w rm) hw shift amount
  have hsame : (rn == rm && shift == Arm64.ShiftType.LSL && amount == 0) = true →
      s.readReg w rn = Arm64.shiftVal w (s.readReg w rm) shift amount := by
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hr, hs⟩, ha⟩ := h
    have := reg_eq_of_beq hr; subst this
    have := shiftType_eq_of_beq hs; subst this
    have := beq_iff_eq.mp ha; subst this
    rw [shiftVal_LSL_zero]
    cases w with
    | W32 => exact hw rfl
    | W64 => rfl
  have hag' := evalAddSubCore_sound hag w op rd
    (getRegTagByWidth_agrees hag w rn) hy
    (getRegTagByWidth_idsLt hag w rn) hiy hsame hstep
  exact ⟨hag', setPState_opt_mem _ _⟩

private theorem evalAddSubExtPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.AddSubOp}
    {rd rn rm : Arm64.Reg} {ext : Arm64.ExtendType} {amount : Nat}
    (hstep : evalAddSubExtPartial ps w op rd rn rm ext amount = some ps') :
    ps'.Agrees ρ (Arm64.execAddSubExt w op rd rn rm ext amount s) ∧
    (Arm64.execAddSubExt w op rd rn rm ext amount s).mem = s.mem := by
  obtain ⟨hy, hiy⟩ := evalExtendOperand_sound w (hag.readReg64_agrees rm)
    (hag.readReg64_idsLt rm) ext amount
  have hsame :
      (rn == rm && amount == 0 &&
        (ext == .UXTX || ext == .SXTX || widthCases (ext == .UXTW) false w)) = true →
      s.readReg w rn = Arm64.extendVal w (s.readReg64 rm) ext amount := by
    intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hr, ha⟩, he⟩ := h
    have := reg_eq_of_beq hr; subst this
    have := beq_iff_eq.mp ha; subst this
    cases w with
    | W32 =>
      simp only [widthCases] at he
      rcases he with (h1 | h1) | h1
      · have := extendType_eq_of_beq h1; subst this
        simp [Arm64.extendVal, Arm64.CpuState.readReg, Arm64.CpuState.readReg32]
      · have := extendType_eq_of_beq h1; subst this
        simp [Arm64.extendVal, Arm64.CpuState.readReg, Arm64.CpuState.readReg32]
      · have := extendType_eq_of_beq h1; subst this
        simp only [Arm64.extendVal, Arm64.CpuState.readReg, Arm64.CpuState.readReg32,
          BitVec.shiftLeft_zero]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    | W64 =>
      simp only [widthCases] at he
      rcases he with (h1 | h1) | hfalse
      · have := extendType_eq_of_beq h1; subst this; simp [Arm64.extendVal, Arm64.CpuState.readReg]
      · have := extendType_eq_of_beq h1; subst this; simp [Arm64.extendVal, Arm64.CpuState.readReg]
      · cases hfalse
  have hag' := evalAddSubCore_sound hag w op rd
    (getRegTagByWidth_agrees hag w rn) hy
    (getRegTagByWidth_idsLt hag w rn) hiy hsame hstep
  exact ⟨hag', setPState_opt_mem _ _⟩

private theorem evalLogicalImmPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.LogicalOp}
    {rd rn : Arm64.Reg} {mask : BitVec 64}
    (hstep : evalLogicalImmPartial ps w op rd rn mask = some ps') :
    ps'.Agrees ρ (Arm64.execLogicalImm w op rd rn mask s) ∧
    (Arm64.execLogicalImm w op rd rn mask s).mem = s.mem := by
  have hag' := evalLogicalCore_sound hag w op rd
    (getRegTagByWidth_agrees hag w rn) (ty := .conc) rfl
    (getRegTagByWidth_idsLt hag w rn) trivial (fun h => Bool.noConfusion h) hstep
  exact ⟨hag', setPState_opt_mem _ _⟩

private theorem evalLogicalShiftPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (hag : ps.Agrees ρ s) {w : Arm64.Width} {op : Arm64.LogicalOp}
    {rd rn rm : Arm64.Reg} {shift : Arm64.ShiftType} {amount : Nat}
    (hstep : evalLogicalShiftPartial ps w op rd rn rm shift amount = some ps') :
    ps'.Agrees ρ (Arm64.execLogicalShift w op rd rn rm shift amount s) ∧
    (Arm64.execLogicalShift w op rd rn rm shift amount s).mem = s.mem := by
  unfold evalLogicalShiftPartial at hstep
  simp only at hstep
  by_cases hcomb :
      widthCases false
        (op == .ORR && shift == Arm64.ShiftType.LSL && amount == 32 &&
         regTagHi32Conc (getRegTagByWidth ps w rn) && ps.fs.readReg w rn >>> 32 == 0#64 &&
         !((getRegTagByWidth ps w rn).isConc && (getRegTagByWidth ps w rm).isConc)) w = true
  · simp only [hcomb, ↓reduceIte] at hstep
    cases w with
    | W32 => simp [widthCases] at hcomb
    | W64 =>
      simp only [widthCases, Bool.and_eq_true] at hcomb
      obtain ⟨⟨⟨⟨⟨hop, hsh⟩, ha⟩, hhi⟩, h0⟩, _⟩ := hcomb
      have := logicalOp_eq_of_beq hop; subst this
      have := shiftType_eq_of_beq hsh; subst this
      have := beq_iff_eq.mp ha; subst this
      have h0 := beq_iff_eq.mp h0
      simp only [forceBv64_eq] at hstep
      cases hset : setRegByWidthChecked ps .W64 rd
          (ps.fs.readReg .W64 rn ||| (ps.fs.readReg .W64 rm <<< 32))
          (RegTag.combineLoHi32 (getRegTagByWidth ps .W64 rn) (getRegTagByWidth ps .W64 rm)) with
      | none => rw [hset] at hstep; cases hstep
      | some ps1 =>
        rw [hset] at hstep; injection hstep with hps'; subst hps'
        have htn := getRegTagByWidth_agrees hag .W64 rn
        have htm := getRegTagByWidth_agrees hag .W64 rm
        have haxHi : s.readReg .W64 rn >>> 32 = 0#64 := by
          rw [regTag_hi32_eq_of_hi32Conc htn hhi, h0]
        have htag' := RegTag.agrees_combineLoHi32 htn htm
        rw [bv64_eq_and_lo32_of_hi_zero h0, bv64_eq_and_lo32_of_hi_zero haxHi] at htag'
        have hids' := regTag_idsLt_combineLoHi32
          (getRegTagByWidth_idsLt hag .W64 rn) (getRegTagByWidth_idsLt hag .W64 rm)
        have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hids' hset
        refine ⟨?_, rfl⟩
        simpa [Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64,
          Arm64.evalLogical] using Arm64PartialFastState.advancePc_agrees h1
  · simp only [hcomb] at hstep
    have hw : w = .W32 → s.readReg w rm = ((s.readReg w rm).truncate 32).zeroExtend 64 := by
      intro h; subst h
      apply BitVec.eq_of_toNat_eq
      simp [Arm64.CpuState.readReg, Arm64.CpuState.readReg32, BitVec.truncate, BitVec.zeroExtend,
        BitVec.toNat_setWidth]
    obtain ⟨hy, hiy⟩ := evalShiftOperand_sound w (getRegTagByWidth_agrees hag w rm)
      (getRegTagByWidth_idsLt hag w rm) hw shift amount
    have hsame : (rn == rm && shift == Arm64.ShiftType.LSL && amount == 0) = true →
        s.readReg w rn = Arm64.shiftVal w (s.readReg w rm) shift amount := by
      intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hr, hs⟩, ha⟩ := h
      have := reg_eq_of_beq hr; subst this
      have := shiftType_eq_of_beq hs; subst this
      have := beq_iff_eq.mp ha; subst this
      rw [shiftVal_LSL_zero]
      cases w with
      | W32 => exact hw rfl
      | W64 => rfl
    have hag' := evalLogicalCore_sound hag w op rd
      (getRegTagByWidth_agrees hag w rn) hy
      (getRegTagByWidth_idsLt hag w rn) hiy hsame hstep
    exact ⟨hag', setPState_opt_mem _ _⟩

private theorem evalCondCompareImmPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (hag : ps.Agrees ρ s)
    {w : Arm64.Width} {isSub : Bool} {rn : Arm64.Reg} {imm5 : BitVec 5}
    {nzcv : BitVec 4} {cond : Arm64.CondCode}
    (hstep : evalCondCompareImmPartial ps w isSub rn imm5 nzcv cond = some ps') :
    ps'.Agrees ρ (Arm64.execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s) ∧
    (Arm64.execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s).mem = s.mem := by
  unfold evalCondCompareImmPartial at hstep
  by_cases hbad : (ps.pstatePoison && !condIsAlways cond) = true
  · simp [hbad] at hstep
  · have hok : (ps.pstatePoison && !condIsAlways cond) = false := Bool.eq_false_iff.mpr hbad
    simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep
    have hcond := conditionHolds_eq hag hok
    unfold Arm64.execCondCompare
    rw [hcond]
    by_cases hh : Arm64.ConditionHolds cond ps.fs.pstate = true
    · simp only [hh, ↓reduceIte] at hstep ⊢
      have hmem :
          (let x := s.readReg w rn
           let op : Arm64.AddSubOp := if isSub then .SUBS else .ADDS
           let (_, optPs) := Arm64.evalAddSub w op x (imm5.zeroExtend 64) none
           let s1 := match optPs with | some p => s.setPState p | none => s
           s1.advancePC).mem = s.mem := setPState_opt_mem s _
      by_cases hxc : (getRegTagByWidth ps w rn).isConc = true
      · simp only [hxc, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hx := readReg_eq_of_tag_isConc hag hxc
        refine ⟨?_, hmem⟩
        rw [hx]
        cases hev : Arm64.evalAddSub w (if isSub then .SUBS else .ADDS)
            (ps.fs.readReg w rn) (imm5.zeroExtend 64) none with
        | mk res optPs =>
          exact Arm64PartialFastState.advancePc_agrees (applyOptPState_agrees hag optPs)
      · have hxcf := Bool.eq_false_iff.mpr hxc
        simp only [hxcf, Bool.false_eq_true, ↓reduceIte] at hstep
        cases w with
        | W32 => simp [widthCases] at hstep
        | W64 =>
          simp only [widthCases] at hstep
          have htn := getRegTagByWidth_agrees hag .W64 rn
          cases ht : getRegTagByWidth ps .W64 rn with
          | conc | unknown | negRelPtr _ _ | bytes _ => simp [ht] at hstep
          | relPtr id off =>
            simp only [ht] at hstep
            rw [ht] at htn
            by_cases hin : isActiveRelPtrInBounds ps id off = true
            · simp only [hin, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              obtain ⟨_, hmin, hlim, _, _⟩ := activeRelPtrInBounds_bounds hag hin
              have himm_lt : (imm5.zeroExtend 64).toNat < 32 := by
                have h5 := imm5.isLt
                simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
              have ha_min : MMAP_MIN_ADDR ≤ (s.readReg .W64 rn).toNat := by
                rw [htn.2]; exact hmin
              have ha_lim : (s.readReg .W64 rn).toNat ≤ Arm64.USER_VA_LIMIT := by
                rw [htn.2]; exact hlim
              refine ⟨?_, hmem⟩
              cases isSub
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hlo : 0 < (s.readReg .W64 rn).toNat := by unfold MMAP_MIN_ADDR at ha_min; omega
                have hsum : (s.readReg .W64 rn).toNat + (imm5.zeroExtend 64).toNat < 2 ^ 63 := by
                  unfold Arm64.USER_VA_LIMIT at ha_lim; omega
                rw [evalAddSub_adds_relPtr_small hlo hsum]
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setPState_agrees hag _)
              · simp only [↓reduceIte]
                have hlt : (imm5.zeroExtend 64).toNat < (s.readReg .W64 rn).toNat := by
                  unfold MMAP_MIN_ADDR at ha_min; omega
                have hhi : (s.readReg .W64 rn).toNat < 2 ^ 63 := by
                  unfold Arm64.USER_VA_LIMIT at ha_lim; omega
                rw [evalAddSub_subs_relPtr_small hlt hhi]
                exact Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setPState_agrees hag _)
            · simp [hin] at hstep
    · have hhf : Arm64.ConditionHolds cond ps.fs.pstate = false := Bool.eq_false_iff.mpr hh
      simp only [hhf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep
      refine ⟨?_, rfl⟩
      simpa [canonPState_eq] using
        Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setPState_agrees hag _)

private theorem evalDataProc3Partial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} (hag : ps.Agrees ρ s)
    {w : Arm64.Width} {op : Arm64.DataProc3Op} {rd rn rm ra : Arm64.Reg}
    (hstep : evalDataProc3Partial ps w op rd rn rm ra = some ps') :
    ps'.Agrees ρ (Arm64.execDataProc3 w op rd rn rm ra s) ∧
    (Arm64.execDataProc3 w op rd rn rm ra s).mem = s.mem := by
  unfold evalDataProc3Partial at hstep
  cases w with
  | W32 => simp [widthCases] at hstep
  | W64 =>
    simp only [widthCases] at hstep
    cases op with
    | MADD =>
      simp only [evalDataProc3MaddSub64] at hstep
      by_cases hnm : ((ps.getGprTag rn).isConc && (ps.getGprTag rm).isConc) = true
      · simp only [hnm, ↓reduceIte] at hstep
        simp only [Bool.and_eq_true] at hnm
        have hn := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hnm.1)
        have hm := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hnm.2)
        have hra := hag.readReg64_agrees ra
        have hia := hag.readReg64_idsLt ra
        cases ht : ps.getGprTag ra with
        | unknown | bytes _ => simp [ht] at hstep
        | conc =>
          simp only [ht, forceBv64_eq, Option.some.injEq] at hstep
          subst hstep
          rw [ht] at hra; simp only [RegTag.agrees] at hra
          refine ⟨?_, rfl⟩
          simpa [Arm64.execDataProc3, Arm64.CpuState.writeReg, hn, hm, hra] using
            Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setReg64Conc_agrees hag rd _)
        | relPtr id off =>
          simp only [ht, forceBv64_eq] at hstep
          rw [ht] at hra hia
          cases hset : setRegByWidthChecked ps .W64 rd
              (ps.fs.readReg64 ra + ps.fs.readReg64 rn * ps.fs.readReg64 rm)
              (.relPtr id (off + ps.fs.readReg64 rn * ps.fs.readReg64 rm)) with
          | none => rw [hset] at hstep; cases hstep
          | some ps1 =>
            rw [hset] at hstep; injection hstep with hps'; subst hps'
            have htag' : (RegTag.relPtr id (off + ps.fs.readReg64 rn * ps.fs.readReg64 rm)).agrees ρ
                (ps.fs.readReg64 ra + ps.fs.readReg64 rn * ps.fs.readReg64 rm)
                (s.readReg64 ra + s.readReg64 rn * s.readReg64 rm) := by
              simp only [RegTag.agrees, hra.1, hra.2, hn, hm]
              exact ⟨bv64_add_assoc_right _ _ _, bv64_add_assoc_right _ _ _⟩
            have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hia hset
            exact ⟨Arm64PartialFastState.advancePc_agrees h1, rfl⟩
        | negRelPtr id off =>
          simp only [ht, forceBv64_eq] at hstep
          rw [ht] at hra hia
          cases hset : setRegByWidthChecked ps .W64 rd
              (ps.fs.readReg64 ra + ps.fs.readReg64 rn * ps.fs.readReg64 rm)
              (.negRelPtr id (off + ps.fs.readReg64 rn * ps.fs.readReg64 rm)) with
          | none => rw [hset] at hstep; cases hstep
          | some ps1 =>
            rw [hset] at hstep; injection hstep with hps'; subst hps'
            have htag' : (RegTag.negRelPtr id (off + ps.fs.readReg64 rn * ps.fs.readReg64 rm)).agrees ρ
                (ps.fs.readReg64 ra + ps.fs.readReg64 rn * ps.fs.readReg64 rm)
                (s.readReg64 ra + s.readReg64 rn * s.readReg64 rm) := by
              simp only [RegTag.agrees, hra.1, hra.2, hn, hm]
              exact ⟨bv64_sub_add_assoc _ _ _, bv64_sub_add_assoc _ _ _⟩
            have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hia hset
            exact ⟨Arm64PartialFastState.advancePc_agrees h1, rfl⟩
      · simp [hnm] at hstep
    | MSUB =>
      simp only [evalDataProc3MaddSub64] at hstep
      by_cases hnm : ((ps.getGprTag rn).isConc && (ps.getGprTag rm).isConc) = true
      · simp only [hnm, ↓reduceIte] at hstep
        simp only [Bool.and_eq_true] at hnm
        have hn := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hnm.1)
        have hm := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hnm.2)
        have hra := hag.readReg64_agrees ra
        have hia := hag.readReg64_idsLt ra
        cases ht : ps.getGprTag ra with
        | unknown | bytes _ => simp [ht] at hstep
        | conc =>
          simp only [ht, forceBv64_eq, Option.some.injEq] at hstep
          subst hstep
          rw [ht] at hra; simp only [RegTag.agrees] at hra
          refine ⟨?_, rfl⟩
          simpa [Arm64.execDataProc3, Arm64.CpuState.writeReg, hn, hm, hra] using
            Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setReg64Conc_agrees hag rd _)
        | relPtr id off =>
          simp only [ht, forceBv64_eq] at hstep
          rw [ht] at hra hia
          cases hset : setRegByWidthChecked ps .W64 rd
              (ps.fs.readReg64 ra - ps.fs.readReg64 rn * ps.fs.readReg64 rm)
              (.relPtr id (off - ps.fs.readReg64 rn * ps.fs.readReg64 rm)) with
          | none => rw [hset] at hstep; cases hstep
          | some ps1 =>
            rw [hset] at hstep; injection hstep with hps'; subst hps'
            have htag' : (RegTag.relPtr id (off - ps.fs.readReg64 rn * ps.fs.readReg64 rm)).agrees ρ
                (ps.fs.readReg64 ra - ps.fs.readReg64 rn * ps.fs.readReg64 rm)
                (s.readReg64 ra - s.readReg64 rn * s.readReg64 rm) := by
              simp only [RegTag.agrees, hra.1, hra.2, hn, hm]
              exact ⟨bv64_add_sub_assoc _ _ _, bv64_add_sub_assoc _ _ _⟩
            have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hia hset
            exact ⟨Arm64PartialFastState.advancePc_agrees h1, rfl⟩
        | negRelPtr id off =>
          simp only [ht, forceBv64_eq] at hstep
          rw [ht] at hra hia
          cases hset : setRegByWidthChecked ps .W64 rd
              (ps.fs.readReg64 ra - ps.fs.readReg64 rn * ps.fs.readReg64 rm)
              (.negRelPtr id (off - ps.fs.readReg64 rn * ps.fs.readReg64 rm)) with
          | none => rw [hset] at hstep; cases hstep
          | some ps1 =>
            rw [hset] at hstep; injection hstep with hps'; subst hps'
            have htag' : (RegTag.negRelPtr id (off - ps.fs.readReg64 rn * ps.fs.readReg64 rm)).agrees ρ
                (ps.fs.readReg64 ra - ps.fs.readReg64 rn * ps.fs.readReg64 rm)
                (s.readReg64 ra - s.readReg64 rn * s.readReg64 rm) := by
              simp only [RegTag.agrees, hra.1, hra.2, hn, hm]
              exact ⟨bv64_sub_sub_assoc _ _ _, bv64_sub_sub_assoc _ _ _⟩
            have h1 := setRegByWidthChecked_agrees hag .W64 rd htag' hia hset
            exact ⟨Arm64PartialFastState.advancePc_agrees h1, rfl⟩
      · simp [hnm] at hstep
    | _ => simp [evalDataProc3MaddSub64] at hstep

private theorem bv128_laneMask_toNat {esize : Nat} (hes : esize ≤ 64) :
    ((1#128 <<< esize) - 1#128).toNat = 2 ^ esize - 1 := by
  have hpow : 2 ^ esize < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ esize := Nat.one_le_two_pow
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (show 1 < 2 ^ 128 by decide),
    Nat.mod_eq_of_lt hpow]
  omega

private theorem bv128_laneMask_getLsbD {esize : Nat} (hes : esize ≤ 64) (k : Nat) :
    ((1#128 <<< esize) - 1#128).getLsbD k = decide (k < esize) := by
  change ((1#128 <<< esize) - 1#128).toNat.testBit k = decide (k < esize)
  rw [bv128_laneMask_toNat hes, Nat.testBit_two_pow_sub_one]

private theorem foldl_range_dup_getLsbD (esize n : Nat) (val : BitVec 64)
    (hes : 0 < esize) (hes64 : esize ≤ 64) (i : Nat) (hi : i < 128) :
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    let elem : BitVec 128 := (val.zeroExtend 128) &&& mask
    ((List.range n).foldl
      (fun acc j => acc ||| ((elem &&& mask) <<< (j * esize))) 0#128).getLsbD i =
      (decide (i < n * esize) && val.getLsbD (i % esize)) := by
  intro mask elem
  have hbit : ∀ k, k < 128 →
      (elem &&& mask).getLsbD k = (decide (k < esize) && val.getLsbD k) := by
    intro k hk
    simp only [elem, mask, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      bv128_laneMask_getLsbD hes64]
    by_cases hlt : k < esize
    · have hk64 : k < 64 := by omega
      simp [hlt, hk64, hk]
    · simp [hlt]
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.not_lt_zero,
      decide_false, Bool.false_and, BitVec.getLsbD_zero]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft]
    by_cases h1 : i < m * esize
    · have hlt2 : i < (m + 1) * esize := by rw [Nat.add_mul, Nat.one_mul]; omega
      simp [h1, hlt2, hi]
    · by_cases h2 : i < (m + 1) * esize
      · have hsub_lt : i - m * esize < esize := by
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hmod : i % esize = i - m * esize := by
          have hstep : ((i - m * esize) + m * esize) % esize = i - m * esize := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
          rwa [show (i - m * esize) + m * esize = i by omega] at hstep
        rw [hbit (i - m * esize) (by omega)]
        simp [h1, h2, hi, hsub_lt, hmod]
      · have hsub_ge : ¬(i - m * esize < esize) := by
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        rw [hbit (i - m * esize) (by omega)]
        simp [h1, h2, hi, hsub_ge]

private theorem bv_append_rep_getLsbD {w1 w2 d : Nat} {a : BitVec w1} {b : BitVec w2}
    {val : BitVec 64} (hd : d ∣ w2)
    (ha : ∀ k, k < w1 → a.getLsbD k = val.getLsbD (k % d))
    (hb : ∀ k, k < w2 → b.getLsbD k = val.getLsbD (k % d))
    (k : Nat) (hk : k < w1 + w2) :
    (a ++ b).getLsbD k = val.getLsbD (k % d) := by
  rw [BitVec.getLsbD_append]
  by_cases hlt : k < w2
  · simp only [hlt, ↓reduceIte]; exact hb k hlt
  · simp only [hlt, ↓reduceIte]
    rw [ha (k - w2) (by omega)]
    rcases hd with ⟨m, rfl⟩
    have hmod : k % d = (k - d * m) % d := by
      have hstep : ((k - d * m) + d * m) % d = (k - d * m) % d := Nat.add_mul_mod_self_left _ _ _
      rwa [show (k - d * m) + d * m = k by omega] at hstep
    rw [hmod]

private theorem bv_trunc_rep_getLsbD {d : Nat} (val : BitVec 64) (k : Nat) (hk : k < d) :
    (val.truncate d).getLsbD k = val.getLsbD (k % d) := by
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt hk]

private theorem replicateSimdElem_getLsbD (q : Bool) (msz : AsmCore.MemWidth) (val : BitVec 64)
    (i : Nat) (hi : i < 128) :
    (AsmCore.replicateSimdElem q msz val).getLsbD i =
      (decide (i < (if q then 128 else 64)) && val.getLsbD (i % (msz.bytes * 8))) := by
  have hv64 : ∀ (v : BitVec 64) (d : Nat),
      (d ∣ 64) → (∀ k, k < 64 → v.getLsbD k = val.getLsbD (k % d)) →
      (if q then v ++ v else v.zeroExtend 128).getLsbD i =
        (decide (i < (if q then 128 else 64)) && val.getLsbD (i % d)) := by
    intro v d hd hv
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
      by_cases h64 : i < 64
      · simp only [h64, decide_true, Bool.true_and, hi]; exact hv i h64
      · simp only [h64, decide_false, Bool.false_and]
        rw [BitVec.getLsbD_of_ge v i (by omega), Bool.and_false]
    · simp only [↓reduceIte, hi, decide_true, Bool.true_and]
      exact bv_append_rep_getLsbD hd hv hv i hi
  cases msz with
  | B8 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 8 (by decide)
    intro k hk
    have hb : ∀ j, j < 8 → (val.truncate 8).getLsbD j = val.getLsbD (j % 8) :=
      bv_trunc_rep_getLsbD val
    have h2 : ∀ j, j < 16 → (val.truncate 8 ++ val.truncate 8).getLsbD j = val.getLsbD (j % 8) :=
      bv_append_rep_getLsbD (by decide) hb hb
    have h3 : ∀ j, j < 24 →
        (val.truncate 8 ++ val.truncate 8 ++ val.truncate 8).getLsbD j = val.getLsbD (j % 8) :=
      bv_append_rep_getLsbD (by decide) h2 hb
    have h4 : ∀ j, j < 32 →
        (val.truncate 8 ++ val.truncate 8 ++ val.truncate 8 ++ val.truncate 8).getLsbD j =
          val.getLsbD (j % 8) :=
      bv_append_rep_getLsbD (by decide) h3 hb
    have h5 : ∀ j, j < 40 →
        (val.truncate 8 ++ val.truncate 8 ++ val.truncate 8 ++ val.truncate 8 ++
          val.truncate 8).getLsbD j = val.getLsbD (j % 8) :=
      bv_append_rep_getLsbD (by decide) h4 hb
    have h6 : ∀ j, j < 48 →
        (val.truncate 8 ++ val.truncate 8 ++ val.truncate 8 ++ val.truncate 8 ++
          val.truncate 8 ++ val.truncate 8).getLsbD j = val.getLsbD (j % 8) :=
      bv_append_rep_getLsbD (by decide) h5 hb
    have h7 : ∀ j, j < 56 →
        (val.truncate 8 ++ val.truncate 8 ++ val.truncate 8 ++ val.truncate 8 ++
          val.truncate 8 ++ val.truncate 8 ++ val.truncate 8).getLsbD j = val.getLsbD (j % 8) :=
      bv_append_rep_getLsbD (by decide) h6 hb
    exact bv_append_rep_getLsbD (by decide) h7 hb k hk
  | H16 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 16 (by decide)
    intro k hk
    have hh : ∀ j, j < 16 → (val.truncate 16).getLsbD j = val.getLsbD (j % 16) :=
      bv_trunc_rep_getLsbD val
    have h2 : ∀ j, j < 32 →
        (val.truncate 16 ++ val.truncate 16).getLsbD j = val.getLsbD (j % 16) :=
      bv_append_rep_getLsbD (by decide) hh hh
    have h3 : ∀ j, j < 48 →
        (val.truncate 16 ++ val.truncate 16 ++ val.truncate 16).getLsbD j = val.getLsbD (j % 16) :=
      bv_append_rep_getLsbD (by decide) h2 hh
    exact bv_append_rep_getLsbD (by decide) h3 hh k hk
  | W32 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 32 (by decide)
    intro k hk
    have hw : ∀ j, j < 32 → (val.truncate 32).getLsbD j = val.getLsbD (j % 32) :=
      bv_trunc_rep_getLsbD val
    exact bv_append_rep_getLsbD (by decide) hw hw k hk
  | X64 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 64 (by decide)
    intro k hk
    rw [Nat.mod_eq_of_lt hk]

private theorem mapSimdLanes_dup_eq_replicate (q : Bool) (msz : AsmCore.MemWidth) (val : BitVec 64)
    (hq : !(msz == .X64 && !q) = true) :
    let esize := msz.bytes * 8
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    AsmCore.mapSimdLanes q esize 0#128 (fun _ => (val.zeroExtend 128) &&& mask) =
      AsmCore.replicateSimdElem q msz val := by
  cases q <;> cases msz
  · -- false, B8
    have hfold :
        AsmCore.mapSimdLanes false 8 0#128 (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)) =
          (List.range 8).foldl
            (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)) &&&
              ((1#128 <<< 8) - 1#128)) <<< (j * 8))) 0#128 := by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [AsmCore.MemWidth.bytes]
    rw [hfold, foldl_range_dup_getLsbD 8 8 val (by decide) (by decide) i hi,
      replicateSimdElem_getLsbD false .B8 val i hi]
    rfl
  · -- false, H16
    have hfold :
        AsmCore.mapSimdLanes false 16 0#128 (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) =
          (List.range 4).foldl
            (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) &&&
              ((1#128 <<< 16) - 1#128)) <<< (j * 16))) 0#128 := by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [AsmCore.MemWidth.bytes]
    rw [hfold, foldl_range_dup_getLsbD 16 4 val (by decide) (by decide) i hi,
      replicateSimdElem_getLsbD false .H16 val i hi]
    rfl
  · -- false, W32
    have hfold :
        AsmCore.mapSimdLanes false 32 0#128 (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< 32) - 1#128)) =
          (List.range 2).foldl
            (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< 32) - 1#128)) &&&
              ((1#128 <<< 32) - 1#128)) <<< (j * 32))) 0#128 := by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [AsmCore.MemWidth.bytes]
    rw [hfold, foldl_range_dup_getLsbD 32 2 val (by decide) (by decide) i hi,
      replicateSimdElem_getLsbD false .W32 val i hi]
    rfl
  · -- false, X64 (impossible)
    cases hq
  · -- true, B8
    have hfold :
        AsmCore.mapSimdLanes true 8 0#128 (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)) =
          (List.range 16).foldl
            (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)) &&&
              ((1#128 <<< 8) - 1#128)) <<< (j * 8))) 0#128 := by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [AsmCore.MemWidth.bytes]
    rw [hfold, foldl_range_dup_getLsbD 8 16 val (by decide) (by decide) i hi,
      replicateSimdElem_getLsbD true .B8 val i hi]
    rfl
  · -- true, H16
    have hfold :
        AsmCore.mapSimdLanes true 16 0#128 (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) =
          (List.range 8).foldl
            (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) &&&
              ((1#128 <<< 16) - 1#128)) <<< (j * 16))) 0#128 := by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [AsmCore.MemWidth.bytes]
    rw [hfold, foldl_range_dup_getLsbD 16 8 val (by decide) (by decide) i hi,
      replicateSimdElem_getLsbD true .H16 val i hi]
    rfl
  · -- true, W32
    have hfold :
        AsmCore.mapSimdLanes true 32 0#128 (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< 32) - 1#128)) =
          (List.range 4).foldl
            (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< 32) - 1#128)) &&&
              ((1#128 <<< 32) - 1#128)) <<< (j * 32))) 0#128 := by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [AsmCore.MemWidth.bytes]
    rw [hfold, foldl_range_dup_getLsbD 32 4 val (by decide) (by decide) i hi,
      replicateSimdElem_getLsbD true .W32 val i hi]
    rfl
  · -- true, X64
    have hfold :
        AsmCore.mapSimdLanes true 64 0#128 (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) =
          (List.range 2).foldl
            (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) &&&
              ((1#128 <<< 64) - 1#128)) <<< (j * 64))) 0#128 := by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [AsmCore.MemWidth.bytes]
    rw [hfold, foldl_range_dup_getLsbD 64 2 val (by decide) (by decide) i hi,
      replicateSimdElem_getLsbD true .X64 val i hi]
    rfl

private theorem evalSimdInsDupPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalSimdInsDupPartial ps q op imm5 imm4 rn rd = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s) ∧
    (Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s).mem = s.mem := by
  unfold evalSimdInsDupPartial at hstep
  by_cases hguard : (op || imm4 != 0b0001#4 || (imm5.extractLsb' 0 4 == 0#4)) = true
  · simp [hguard] at hstep
  · have hguardF : (op || imm4 != 0b0001#4 || (imm5.extractLsb' 0 4 == 0#4)) = false :=
      Bool.eq_false_iff.mpr hguard
    have hop : op = false := by cases op <;> simp at hguardF ⊢
    have himm4 : imm4 = 0b0001#4 := by
      have hne : (imm4 != 0b0001#4) = false := by
        cases h : (imm4 != 0b0001#4) <;> simp [hop, h] at hguardF ⊢
      have heq : (imm4 == 0b0001#4) = true := by
        simp only [bne, Bool.not_eq_false'] at hne; exact hne
      exact eq_of_beq heq
    have himm5 : (imm5.extractLsb' 0 4 == 0#4) = false := by
      simp only [hop, himm4, bne_self_eq_false, Bool.false_or] at hguardF; exact hguardF
    simp only [hguardF, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hc : (ps.getGprTag (Arm64.Reg.fromZRBits rn)).isConc = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have hv : s.readReg64 (Arm64.Reg.fromZRBits rn) = ps.fs.readReg64 (Arm64.Reg.fromZRBits rn) :=
        hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hc)
      have hids : VRegTag.conc.idsLt ps.nextMmapId := by
        simp [VRegTag.idsLt, VRegTag.lo8, VRegTag.hi8, ByteTag8.idsLt, ByteTag.idsLt]
      by_cases h1 : (imm5.extractLsb' 0 1 == 1#1) = true
      · simp only [h1, ↓reduceIte, forceBv128_eq] at hstep
        injection hstep with hps'; subst hps'
        have hexec : Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s =
            (s.writeVReg128 rd (AsmCore.replicateSimdElem q .B8 (ps.fs.readReg64 (Arm64.Reg.fromZRBits rn)))).advancePC := by
          change (if (imm5.extractLsb' 0 4) == 0#4 then _ else _) = _
          simp only [himm5, Bool.false_eq_true, ↓reduceIte, h1, hop, himm4, Bool.not_false,
            beq_self_eq_true, Bool.true_and, hv]
          simp only [show (8 == 64) = false from rfl, Bool.false_and, Bool.not_false, ↓reduceIte]
          congr 2; exact mapSimdLanes_dup_eq_replicate q .B8 _ rfl
        rw [hexec]
        exact ⟨Arm64PartialFastState.advancePc_agrees
          (Arm64PartialFastState.setVReg_agrees hag rd (rfl : VRegTag.conc.agrees ρ _ _) hids), rfl⟩
      · have h1f : (imm5.extractLsb' 0 1 == 1#1) = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases h2 : (imm5.extractLsb' 0 2 == 2#2) = true
        · simp only [h2, ↓reduceIte, forceBv128_eq] at hstep
          injection hstep with hps'; subst hps'
          have hexec : Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s =
              (s.writeVReg128 rd (AsmCore.replicateSimdElem q .H16 (ps.fs.readReg64 (Arm64.Reg.fromZRBits rn)))).advancePC := by
            change (if (imm5.extractLsb' 0 4) == 0#4 then _ else _) = _
            simp only [himm5, h1f, Bool.false_eq_true, ↓reduceIte, h2, hop, himm4, Bool.not_false,
              beq_self_eq_true, Bool.true_and, hv]
            simp only [show (16 == 64) = false from rfl, Bool.false_and, Bool.not_false, ↓reduceIte]
            congr 2; exact mapSimdLanes_dup_eq_replicate q .H16 _ rfl
          rw [hexec]
          exact ⟨Arm64PartialFastState.advancePc_agrees
            (Arm64PartialFastState.setVReg_agrees hag rd (rfl : VRegTag.conc.agrees ρ _ _) hids), rfl⟩
        · have h2f : (imm5.extractLsb' 0 2 == 2#2) = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases h3 : (imm5.extractLsb' 0 3 == 4#3) = true
          · simp only [h3, ↓reduceIte, forceBv128_eq] at hstep
            injection hstep with hps'; subst hps'
            have hexec : Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s =
                (s.writeVReg128 rd (AsmCore.replicateSimdElem q .W32 (ps.fs.readReg64 (Arm64.Reg.fromZRBits rn)))).advancePC := by
              change (if (imm5.extractLsb' 0 4) == 0#4 then _ else _) = _
              simp only [himm5, h1f, h2f, Bool.false_eq_true, ↓reduceIte, h3, hop, himm4,
                Bool.not_false, beq_self_eq_true, Bool.true_and, hv]
              simp only [show (32 == 64) = false from rfl, Bool.false_and, Bool.not_false, ↓reduceIte]
              congr 2; exact mapSimdLanes_dup_eq_replicate q .W32 _ rfl
            rw [hexec]
            exact ⟨Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setVReg_agrees hag rd (rfl : VRegTag.conc.agrees ρ _ _) hids), rfl⟩
          · have h3f : (imm5.extractLsb' 0 3 == 4#3) = false := Bool.eq_false_iff.mpr h3
            simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hstep
            cases q with
            | false => simp at hstep
            | true =>
              simp only [↓reduceIte, forceBv128_eq] at hstep
              injection hstep with hps'; subst hps'
              have hexec : Arm64.execInstPure (.simdInsDup true op imm5 imm4 rn rd) s =
                  (s.writeVReg128 rd (AsmCore.replicateSimdElem true .X64 (ps.fs.readReg64 (Arm64.Reg.fromZRBits rn)))).advancePC := by
                change (if (imm5.extractLsb' 0 4) == 0#4 then _ else _) = _
                simp only [himm5, h1f, h2f, h3f, Bool.false_eq_true, ↓reduceIte, hop, himm4,
                  Bool.not_false, Bool.not_true, Bool.and_false, beq_self_eq_true, Bool.true_and, hv]
                congr 2; exact mapSimdLanes_dup_eq_replicate true .X64 _ rfl
              rw [hexec]
              exact ⟨Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setVReg_agrees hag rd (rfl : VRegTag.conc.agrees ρ _ _) hids), rfl⟩
    · have hcf : (ps.getGprTag (Arm64.Reg.fromZRBits rn)).isConc = false := Bool.eq_false_iff.mpr hc
      simp [hcf] at hstep

/-! ### 4.3 Master Soundness Theorem -/

/-- Master soundness theorem for Tier 1 hot ALU, move, bitfield, conditional select, GPR↔SIMD
    move, `DUP`, branch, and system partial evaluation: every successful step preserves `Agrees`,
    leaves frozen memory untouched (`KeepsFrozen`), and guarantees `inst` is not `SVC #0`. -/
theorem evalHotAluPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalHotAluPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  cases inst with
  | adr page rd offset =>
    exact ⟨evalAdrPartial_sound hag hstep, keepsFrozen_refl s.mem, by intro h; cases h⟩
  | moveWide w op rd imm16 hw =>
    exact ⟨evalMoveWidePartial_sound hag hstep, keepsFrozen_refl s.mem, by intro h; cases h⟩
  | addSubImm w op rd rn imm12 shift12 =>
    obtain ⟨h1, hmem⟩ := evalAddSubImmPartial_sound hag hstep
    exact ⟨h1, by change s.mem.KeepsFrozen (Arm64.execAddSubImm w op rd rn imm12 shift12 s).mem; rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | addSubShift w op rd rn rm shift amount =>
    obtain ⟨h1, hmem⟩ := evalAddSubShiftPartial_sound hag hstep
    exact ⟨h1, by change s.mem.KeepsFrozen (Arm64.execAddSubShift w op rd rn rm shift amount s).mem; rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | addSubExt w op rd rn rm ext amount =>
    obtain ⟨h1, hmem⟩ := evalAddSubExtPartial_sound hag hstep
    exact ⟨h1, by change s.mem.KeepsFrozen (Arm64.execAddSubExt w op rd rn rm ext amount s).mem; rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | logicalImm w op rd rn mask =>
    obtain ⟨h1, hmem⟩ := evalLogicalImmPartial_sound hag hstep
    exact ⟨h1, by change s.mem.KeepsFrozen (Arm64.execLogicalImm w op rd rn mask s).mem; rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | logicalShift w op rd rn rm shift amount =>
    obtain ⟨h1, hmem⟩ := evalLogicalShiftPartial_sound hag hstep
    exact ⟨h1, by change s.mem.KeepsFrozen (Arm64.execLogicalShift w op rd rn rm shift amount s).mem; rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | bitfield w op rd rn immr imms =>
    exact ⟨evalBitfieldPartial_sound hag hstep, keepsFrozen_refl s.mem, by intro h; cases h⟩
  | condCompareImm w isSub rn imm5 nzcv cond =>
    obtain ⟨h1, hmem⟩ := evalCondCompareImmPartial_sound hag hstep
    exact ⟨h1, by change s.mem.KeepsFrozen (Arm64.execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s).mem; rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | condSelect w op rd rn rm cond =>
    exact ⟨evalCondSelectPartial_sound hag hstep, keepsFrozen_refl s.mem, by intro h; cases h⟩
  | dataProc3 w op rd rn rm ra =>
    obtain ⟨h1, hmem⟩ := evalDataProc3Partial_sound hag hstep
    exact ⟨h1, by change s.mem.KeepsFrozen (Arm64.execDataProc3 w op rd rn rm ra s).mem; rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | fmovGprVec sf ftype rmode opcode rn rd =>
    obtain ⟨h1, hmem⟩ := evalFmovGprVecPartial_sound hag hstep
    exact ⟨h1, by rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | simdInsDup q op imm5 imm4 rn rd =>
    obtain ⟨h1, hmem⟩ := evalSimdInsDupPartial_sound hag hstep
    exact ⟨h1, by rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | b offset =>
    change forceBv64 (ps.fs.pc + offset) (fun target => some (ps.setPc target)) = some ps' at hstep
    rw [forceBv64_eq] at hstep; injection hstep with hps'; subst hps'
    refine ⟨?_, keepsFrozen_refl s.mem, by intro h; cases h⟩
    simpa [Arm64.execInstPure, hag.pc] using Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
  | bl offset =>
    change forceBv64 (ps.fs.pc + 4#64) (fun link =>
      forceBv64 (ps.fs.pc + offset) (fun target =>
        some ((ps.setReg64Conc Arm64.Reg.lr link).setPc target))) = some ps' at hstep
    rw [forceBv64_eq, forceBv64_eq] at hstep; injection hstep with hps'; subst hps'
    have h1 := Arm64PartialFastState.setReg64Conc_agrees hag Arm64.Reg.lr (ps.fs.pc + 4#64)
    have h2 := Arm64PartialFastState.setPc_agrees h1 (ps.fs.pc + offset)
    refine ⟨?_, keepsFrozen_refl s.mem, by intro h; cases h⟩
    simpa [Arm64.execInstPure, hag.pc] using h2
  | bCond cond offset =>
    change (if ps.pstatePoison && !condIsAlways cond then none
      else if Arm64.ConditionHolds cond ps.fs.pstate then
        forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
      else some ps.advancePc) = some ps' at hstep
    by_cases hbad : (ps.pstatePoison && !condIsAlways cond) = true
    · simp only [hbad, ↓reduceIte] at hstep; cases hstep
    · have hok : (ps.pstatePoison && !condIsAlways cond) = false := Bool.eq_false_iff.mpr hbad
      simp only [hbad] at hstep
      have hcond := conditionHolds_eq hag hok
      by_cases hh : Arm64.ConditionHolds cond ps.fs.pstate = true
      · simp only [hh, ↓reduceIte, forceBv64_eq] at hstep; injection hstep with hps'; subst hps'
        have hmem : (Arm64.execInstPure (.bCond cond offset) s).mem = s.mem := by
          change (if Arm64.ConditionHolds cond s.pstate then s.setPC (s.pc + offset) else s.advancePC).mem = s.mem
          split <;> rfl
        refine ⟨?_, by rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
        simpa [Arm64.execInstPure, hcond, hh, hag.pc] using
          Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
      · simp only [hh] at hstep; injection hstep with hps'; subst hps'
        have hmem : (Arm64.execInstPure (.bCond cond offset) s).mem = s.mem := by
          change (if Arm64.ConditionHolds cond s.pstate then s.setPC (s.pc + offset) else s.advancePC).mem = s.mem
          split <;> rfl
        refine ⟨?_, by rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
        simpa [Arm64.execInstPure, hcond, hh] using Arm64PartialFastState.advancePc_agrees hag
  | br rn =>
    change (if (ps.getGprTag rn).isConc then some (ps.setPc (ps.fs.readReg64 rn)) else none) = some ps' at hstep
    by_cases hc : (ps.getGprTag rn).isConc = true
    · simp only [hc, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hv := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hc)
      refine ⟨?_, keepsFrozen_refl s.mem, by intro h; cases h⟩
      simpa [Arm64.execInstPure, hv] using Arm64PartialFastState.setPc_agrees hag (ps.fs.readReg64 rn)
    · simp only [hc] at hstep; cases hstep
  | blr rn =>
    change (if (ps.getGprTag rn).isConc then
      let target := ps.fs.readReg64 rn
      forceBv64 (ps.fs.pc + 4#64) fun link =>
        some ((ps.setReg64Conc Arm64.Reg.lr link).setPc target)
      else none) = some ps' at hstep
    by_cases hc : (ps.getGprTag rn).isConc = true
    · simp only [hc, ↓reduceIte] at hstep
      simp only [forceBv64_eq] at hstep; injection hstep with hps'; subst hps'
      have hv := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hc)
      have h1 := Arm64PartialFastState.setReg64Conc_agrees hag Arm64.Reg.lr (ps.fs.pc + 4#64)
      have h2 := Arm64PartialFastState.setPc_agrees h1 (ps.fs.readReg64 rn)
      refine ⟨?_, keepsFrozen_refl s.mem, by intro h; cases h⟩
      simpa [Arm64.execInstPure, hv, hag.pc] using h2
    · simp only [hc] at hstep; cases hstep
  | ret rn =>
    change (if (ps.getGprTag rn).isConc then some (ps.setPc (ps.fs.readReg64 rn)) else none) = some ps' at hstep
    by_cases hc : (ps.getGprTag rn).isConc = true
    · simp only [hc, ↓reduceIte] at hstep; injection hstep with hps'; subst hps'
      have hv := hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hc)
      refine ⟨?_, keepsFrozen_refl s.mem, by intro h; cases h⟩
      simpa [Arm64.execInstPure, hv] using Arm64PartialFastState.setPc_agrees hag (ps.fs.readReg64 rn)
    · simp only [hc] at hstep; cases hstep
  | cbz w isNonZero rt offset =>
    have hmem : (Arm64.execInstPure (.cbz w isNonZero rt offset) s).mem = s.mem := by
      change (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)
        then s.setPC (s.pc + offset) else s.advancePC).mem = s.mem
      cases (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) <;> rfl
    exact ⟨evalCbzPartial_sound hag hstep, by rw [hmem]; exact keepsFrozen_refl s.mem,
      by intro h; cases h⟩
  | tbz w isNonZero rt bitPos offset =>
    have hmem : (Arm64.execInstPure (.tbz w isNonZero rt bitPos offset) s).mem = s.mem := by
      change (if (s.readReg64 rt).getLsbD bitPos == isNonZero then s.setPC (s.pc + offset)
        else s.advancePC).mem = s.mem
      split <;> rfl
    exact ⟨evalTbzPartial_sound hag hstep, by rw [hmem]; exact keepsFrozen_refl s.mem,
      by intro h; cases h⟩
  | nop =>
    change some ps.advancePc = some ps' at hstep
    injection hstep with hps'; subst hps'
    exact ⟨Arm64PartialFastState.advancePc_agrees hag, keepsFrozen_refl s.mem, by intro h; cases h⟩
  | hint _ =>
    change some ps.advancePc = some ps' at hstep
    injection hstep with hps'; subst hps'
    exact ⟨Arm64PartialFastState.advancePc_agrees hag, keepsFrozen_refl s.mem, by intro h; cases h⟩
  | barrier _ _ =>
    change some ps.advancePc = some ps' at hstep
    injection hstep with hps'; subst hps'
    exact ⟨Arm64PartialFastState.advancePc_agrees hag, keepsFrozen_refl s.mem, by intro h; cases h⟩
  | sysReg isRead sysreg rt =>
    obtain ⟨h1, hmem⟩ := evalSysRegPartial_sound hag hstep
    exact ⟨h1, by rw [hmem]; exact keepsFrozen_refl s.mem, by intro h; cases h⟩
  | msrDitImm imm4 =>
    change some (ps.setDit (imm4.getLsbD 0)).advancePc = some ps' at hstep
    injection hstep with hps'; subst hps'
    exact ⟨Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setDit_agrees hag _),
      keepsFrozen_refl s.mem, by intro h; cases h⟩
  | _ => cases hstep

private theorem setRegByWidthConc_same (ps : Arm64PartialFastState) (w : Arm64.Width)
    (rd : Arm64.Reg) (val : BitVec 64) :
    (setRegByWidthConc ps w rd val).fs.mem = ps.fs.mem ∧
    (setRegByWidthConc ps w rd val).guardedStatic = ps.guardedStatic := by
  cases w <;> simp [setRegByWidthConc]

private theorem setRegByWidthChecked_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {rd : Arm64.Reg} {val : BitVec 64} {tag : RegTag}
    (h : setRegByWidthChecked ps w rd val tag = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  cases w with
  | W32 =>
    simp only [setRegByWidthChecked] at h
    split at h
    · cases h
    · injection h with h'; subst h'; simp
  | W64 =>
    simp only [setRegByWidthChecked] at h
    split at h
    · cases h
    · injection h with h'; subst h'; simp

private theorem applyOptPState_same (ps : Arm64PartialFastState) (opt : Option Arm64.PState) :
    (applyOptPState ps opt).fs.mem = ps.fs.mem ∧
    (applyOptPState ps opt).guardedStatic = ps.guardedStatic := by
  cases opt <;> simp [applyOptPState]

private theorem setTpidrEl0_same (ps : Arm64PartialFastState) (val : BitVec 64) :
    (setTpidrEl0 ps val).fs.mem = ps.fs.mem ∧
    (setTpidrEl0 ps val).guardedStatic = ps.guardedStatic := by
  simp [setTpidrEl0, forceBv64_eq]

private theorem ite_same {c : Prop} [Decidable c] {a b ps : Arm64PartialFastState}
    (ha : a.fs.mem = ps.fs.mem ∧ a.guardedStatic = ps.guardedStatic)
    (hb : b.fs.mem = ps.fs.mem ∧ b.guardedStatic = ps.guardedStatic) :
    (if c then a else b).fs.mem = ps.fs.mem ∧ (if c then a else b).guardedStatic = ps.guardedStatic := by
  split <;> assumption

private theorem advancePc_same_of {a ps : Arm64PartialFastState}
    (h : a.fs.mem = ps.fs.mem ∧ a.guardedStatic = ps.guardedStatic) :
    a.advancePc.fs.mem = ps.fs.mem ∧ a.advancePc.guardedStatic = ps.guardedStatic :=
  ⟨(Arm64PartialFastState.advancePc_fs_mem a).trans h.1,
   (Arm64PartialFastState.advancePc_guardedStatic a).trans h.2⟩

private theorem setPState_same_of {a ps : Arm64PartialFastState} {p : Arm64.PState}
    (h : a.fs.mem = ps.fs.mem ∧ a.guardedStatic = ps.guardedStatic) :
    (a.setPState p).fs.mem = ps.fs.mem ∧ (a.setPState p).guardedStatic = ps.guardedStatic :=
  ⟨(Arm64PartialFastState.setPState_fs_mem a p).trans h.1,
   (Arm64PartialFastState.setPState_guardedStatic a p).trans h.2⟩

private theorem poisonPState_same_of {a ps : Arm64PartialFastState}
    (h : a.fs.mem = ps.fs.mem ∧ a.guardedStatic = ps.guardedStatic) :
    a.poisonPState.fs.mem = ps.fs.mem ∧ a.poisonPState.guardedStatic = ps.guardedStatic :=
  ⟨(Arm64PartialFastState.poisonPState_fs_mem a).trans h.1,
   (Arm64PartialFastState.poisonPState_guardedStatic a).trans h.2⟩

private theorem optCases_setChecked_same {ps ps' : Arm64PartialFastState}
    {w : Arm64.Width} {rd : Arm64.Reg} {val : BitVec 64} {tag : RegTag}
    {f : Arm64PartialFastState → Arm64PartialFastState}
    (hf : ∀ x, (f x).fs.mem = x.fs.mem ∧ (f x).guardedStatic = x.guardedStatic)
    (h : Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd val tag) none (fun ps1 => some (f ps1)) = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  cases hchk : setRegByWidthChecked ps w rd val tag with
  | none => rw [hchk] at h; cases h
  | some ps1 =>
    rw [hchk] at h; injection h with h'; subst h'
    obtain ⟨h1, h2⟩ := setRegByWidthChecked_same hchk
    obtain ⟨h3, h4⟩ := hf ps1
    exact ⟨h3.trans h1, h4.trans h2⟩

private theorem evalAdrPartial_same {ps ps' : Arm64PartialFastState} {page : Bool}
    {rd : Arm64.Reg} {offset : BitVec 64}
    (h : evalAdrPartial ps page rd offset = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  simp only [evalAdrPartial, forceBv64_eq] at h; injection h with h'; subst h'; simp

private theorem evalMoveWidePartial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {rd : Arm64.Reg} {imm16 : BitVec 16} {hw : Nat} {op : Arm64.MoveWideOp}
    (h : evalMoveWidePartial ps w rd imm16 hw op = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  cases op with
  | MOVZ | MOVN =>
    simp only [evalMoveWidePartial, forceBv64_eq] at h; injection h with h'; subst h'
    exact advancePc_same_of (setRegByWidthConc_same ps w rd _)
  | MOVK =>
    simp only [evalMoveWidePartial] at h
    split at h
    · simp only [forceBv64_eq] at h; injection h with h'; subst h'
      exact advancePc_same_of (setRegByWidthConc_same ps w rd _)
    · split at h
      · simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun x => advancePc_same_of ⟨rfl, rfl⟩) h
      · exact optCases_setChecked_same (fun x => advancePc_same_of ⟨rfl, rfl⟩) h

private theorem evalAddSubRelPtr64Sub_same {ps ps' : Arm64PartialFastState}
    {op : Arm64.AddSubOp} {rd : Arm64.Reg} {x : BitVec 64} {tx : RegTag}
    {y : BitVec 64} {ty : RegTag}
    (h : evalAddSubRelPtr64Sub ps op rd x tx y ty = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalAddSubRelPtr64Sub at h
  cases tx with
  | conc =>
    dsimp only at h
    split at h
    · cases ty with
      | conc | unknown | bytes _ => cases h
      | relPtr id off =>
        simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun s0 =>
          advancePc_same_of (ite_same
            (ite_same (setPState_same_of ⟨rfl, rfl⟩) (poisonPState_same_of ⟨rfl, rfl⟩))
            ⟨rfl, rfl⟩)) h
      | negRelPtr id off =>
        simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun s0 =>
          advancePc_same_of (ite_same (poisonPState_same_of ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) h
    · cases h
  | unknown | bytes _ => cases h
  | relPtr id1 off1 =>
    dsimp only at h
    cases ty with
    | unknown | negRelPtr _ _ | bytes _ => cases h
    | conc =>
      simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun s0 =>
        advancePc_same_of (ite_same
          (ite_same (setPState_same_of ⟨rfl, rfl⟩) (poisonPState_same_of ⟨rfl, rfl⟩))
          ⟨rfl, rfl⟩)) h
    | relPtr id2 off2 =>
      dsimp only at h; split at h
      · simp only [forceBv64_eq] at h; injection h with h'; subst h'
        have hc := setRegByWidthConc_same ps .W64 rd (off1 - off2)
        exact advancePc_same_of (ite_same
          (ite_same (setPState_same_of hc) (poisonPState_same_of hc)) hc)
      · cases h
  | negRelPtr id1 off1 =>
    dsimp only at h
    cases ty with
    | unknown | relPtr _ _ | bytes _ => cases h
    | conc =>
      simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun s0 =>
        advancePc_same_of (ite_same (poisonPState_same_of ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) h
    | negRelPtr id2 off2 =>
      dsimp only at h; split at h
      · simp only [forceBv64_eq] at h; injection h with h'; subst h'
        have hc := setRegByWidthConc_same ps .W64 rd (off1 - off2)
        exact advancePc_same_of (ite_same (poisonPState_same_of hc) hc)
      · cases h

private theorem evalAddSubRelPtr64Add_same {ps ps' : Arm64PartialFastState}
    {op : Arm64.AddSubOp} {rd : Arm64.Reg} {x : BitVec 64} {tx : RegTag}
    {y : BitVec 64} {ty : RegTag}
    (h : evalAddSubRelPtr64Add ps op rd x tx y ty = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalAddSubRelPtr64Add at h
  cases tx with
  | conc =>
    dsimp only at h
    cases ty with
    | conc | unknown | bytes _ => cases h
    | relPtr id off =>
      simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun s0 =>
        advancePc_same_of (ite_same
          (ite_same (setPState_same_of ⟨rfl, rfl⟩) (poisonPState_same_of ⟨rfl, rfl⟩))
          ⟨rfl, rfl⟩)) h
    | negRelPtr id off =>
      simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun s0 =>
        advancePc_same_of (ite_same (poisonPState_same_of ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) h
  | unknown | bytes _ => cases h
  | relPtr id1 off1 =>
    dsimp only at h
    cases ty with
    | unknown | relPtr _ _ | bytes _ => cases h
    | conc =>
      simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun s0 =>
        advancePc_same_of (ite_same
          (ite_same (setPState_same_of ⟨rfl, rfl⟩) (poisonPState_same_of ⟨rfl, rfl⟩))
          ⟨rfl, rfl⟩)) h
    | negRelPtr id2 off2 =>
      dsimp only at h; split at h
      · simp only [forceBv64_eq] at h; injection h with h'; subst h'
        have hc := setRegByWidthConc_same ps .W64 rd (off1 + off2)
        exact advancePc_same_of (ite_same
          (ite_same (setPState_same_of hc)
            (ite_same (setPState_same_of hc) (poisonPState_same_of hc))) hc)
      · cases h
  | negRelPtr id1 off1 =>
    dsimp only at h
    cases ty with
    | unknown | negRelPtr _ _ | bytes _ => cases h
    | conc =>
      simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun s0 =>
        advancePc_same_of (ite_same (poisonPState_same_of ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) h
    | relPtr id2 off2 =>
      dsimp only at h; split at h
      · simp only [forceBv64_eq] at h; injection h with h'; subst h'
        have hc := setRegByWidthConc_same ps .W64 rd (off1 + off2)
        exact advancePc_same_of (ite_same
          (ite_same (setPState_same_of hc)
            (ite_same (setPState_same_of hc) (poisonPState_same_of hc))) hc)
      · cases h

private theorem evalAddSubCore_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.AddSubOp} {rd : Arm64.Reg} {x : BitVec 64} {tx : RegTag}
    {y : BitVec 64} {ty : RegTag} {sameSrc : Bool}
    (h : evalAddSubCore ps w op rd x tx y ty sameSrc = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalAddSubCore at h
  split at h
  · simp only [forceBv64_eq] at h; injection h with h'; subst h'
    obtain ⟨h1, h2⟩ := setRegByWidthConc_same ps w rd (Arm64.evalAddSub w op x y none).1
    obtain ⟨h3, h4⟩ := applyOptPState_same
      (setRegByWidthConc ps w rd (Arm64.evalAddSub w op x y none).1)
      (Arm64.evalAddSub w op x y none).2
    exact advancePc_same_of ⟨h3.trans h1, h4.trans h2⟩
  · split at h
    · injection h with h'; subst h'
      have hc := setRegByWidthConc_same ps w rd 0#64
      exact advancePc_same_of (ite_same (setPState_same_of hc) hc)
    · split at h
      · exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
      · split at h
        · exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
        · dsimp only at h
          cases w with
          | W32 =>
            dsimp only [widthCases] at h
            exact optCases_setChecked_same (fun _ =>
              advancePc_same_of (ite_same (poisonPState_same_of ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) h
          | W64 =>
            dsimp only [widthCases] at h
            cases hrel : evalAddSubRelPtr64 ps op rd x tx y ty with
            | none =>
              rw [hrel] at h
              exact optCases_setChecked_same (fun _ =>
                advancePc_same_of (ite_same (poisonPState_same_of ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) h
            | some ps1 =>
              rw [hrel] at h; injection h with h'; subst h'
              unfold evalAddSubRelPtr64 at hrel
              split at hrel
              · exact evalAddSubRelPtr64Sub_same hrel
              · exact evalAddSubRelPtr64Add_same hrel

private theorem evalLogicalRelPtrMask64_same {ps ps' : Arm64PartialFastState}
    {op : Arm64.LogicalOp} {rd : Arm64.Reg} {x : BitVec 64} {id : Nat}
    {off mask : BitVec 64}
    (h : evalLogicalRelPtrMask64 ps op rd x id off mask = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalLogicalRelPtrMask64 at h
  split at h
  · cases h
  · split at h
    · dsimp only at h; split at h
      · cases h
      · simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun _ =>
          advancePc_same_of (ite_same
            (ite_same (setPState_same_of ⟨rfl, rfl⟩)
              (ite_same (setPState_same_of ⟨rfl, rfl⟩) (poisonPState_same_of ⟨rfl, rfl⟩)))
            ⟨rfl, rfl⟩)) h
    · split at h
      · dsimp only at h; split at h
        · cases h
        · simp only [forceBv64_eq] at h
          exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
      · dsimp only at h; split at h
        · cases h
        · simp only [forceBv64_eq] at h
          exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h

private theorem evalLogicalRelPtr64_same {ps ps' : Arm64PartialFastState}
    {op : Arm64.LogicalOp} {rd : Arm64.Reg} {x : BitVec 64} {tx : RegTag}
    {y : BitVec 64} {ty : RegTag}
    (h : evalLogicalRelPtr64 ps op rd x tx y ty = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalLogicalRelPtr64 at h
  split at h
  · cases tx with
    | conc | unknown | negRelPtr _ _ | bytes _ => cases h
    | relPtr id off => exact evalLogicalRelPtrMask64_same h
  · split at h
    · cases ty with
      | conc | unknown | negRelPtr _ _ | bytes _ => cases h
      | relPtr id off => exact evalLogicalRelPtrMask64_same h
    · split at h
      · cases ty with
        | conc | unknown | bytes _ => cases h
        | relPtr id off =>
          simp only [forceBv64_eq] at h
          exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
        | negRelPtr id off =>
          simp only [forceBv64_eq] at h
          exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
      · cases h

private theorem evalLogicalByteWise_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.LogicalOp} {rd : Arm64.Reg} {x : BitVec 64} {tx : RegTag}
    {y : BitVec 64} {ty : RegTag}
    (h : evalLogicalByteWise ps w op rd x tx y ty = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalLogicalByteWise at h
  simp only [forceBv64_eq] at h
  exact optCases_setChecked_same (fun _ =>
    advancePc_same_of (ite_same
      (ite_same (setPState_same_of ⟨rfl, rfl⟩) (poisonPState_same_of ⟨rfl, rfl⟩))
      ⟨rfl, rfl⟩)) h

private theorem ite_opt_same {c : Prop} [Decidable c] {a b : Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (ha : a = some ps' → ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic)
    (hb : b = some ps' → ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic)
    (h : (if c then a else b) = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ha h
  · simp only [hc, ↓reduceIte] at h; exact hb h

private theorem evalLogicalCore_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.LogicalOp} {rd : Arm64.Reg} {x : BitVec 64} {tx : RegTag}
    {y : BitVec 64} {ty : RegTag} {sameSrc : Bool}
    (h : evalLogicalCore ps w op rd x tx y ty sameSrc = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalLogicalCore at h
  refine ite_opt_same (fun h => ?_) (fun h => ?_) h
  · simp only [forceBv64_eq] at h; injection h with h'; subst h'
    obtain ⟨h1, h2⟩ := setRegByWidthConc_same ps w rd (Arm64.evalLogical w op x y ps.fs.pstate).1
    obtain ⟨h3, h4⟩ := applyOptPState_same
      (setRegByWidthConc ps w rd (Arm64.evalLogical w op x y ps.fs.pstate).1)
      (Arm64.evalLogical w op x y ps.fs.pstate).2
    exact advancePc_same_of ⟨h3.trans h1, h4.trans h2⟩
  refine ite_opt_same (optCases_setChecked_same fun _ => advancePc_same_of ⟨rfl, rfl⟩) (fun h => ?_) h
  refine ite_opt_same (optCases_setChecked_same fun _ => advancePc_same_of ⟨rfl, rfl⟩) (fun h => ?_) h
  refine ite_opt_same (optCases_setChecked_same fun _ => advancePc_same_of ⟨rfl, rfl⟩) (fun h => ?_) h
  refine ite_opt_same (optCases_setChecked_same fun _ => advancePc_same_of ⟨rfl, rfl⟩) (fun h => ?_) h
  refine ite_opt_same (fun h => by
    injection h with h'; subst h'
    have hc := setRegByWidthConc_same ps w rd 0#64
    exact advancePc_same_of (ite_same (setPState_same_of hc) hc)) (fun h => ?_) h
  refine ite_opt_same (optCases_setChecked_same fun _ => advancePc_same_of ⟨rfl, rfl⟩) (fun h => ?_) h
  refine ite_opt_same (fun h => by
    injection h with h'; subst h'
    exact advancePc_same_of (setRegByWidthConc_same ps w rd (allOnesAtWidth w))) (fun h => ?_) h
  refine ite_opt_same (fun h => by
    injection h with h'; subst h'
    have hc := setRegByWidthConc_same ps w rd 0#64
    exact advancePc_same_of (ite_same (setPState_same_of hc) hc)) (fun h => ?_) h
  refine ite_opt_same (fun h => by
    injection h with h'; subst h'
    exact advancePc_same_of (setRegByWidthConc_same ps w rd (allOnesAtWidth w))) (fun h => ?_) h
  refine ite_opt_same (optCases_setChecked_same fun _ => advancePc_same_of ⟨rfl, rfl⟩) (fun h => ?_) h
  dsimp only at h
  cases w with
  | W32 =>
    dsimp only [widthCases] at h
    exact evalLogicalByteWise_same h
  | W64 =>
    dsimp only [widthCases] at h
    cases hrel : evalLogicalRelPtr64 ps op rd x tx y ty with
    | none => rw [hrel] at h; exact evalLogicalByteWise_same h
    | some ps1 =>
      rw [hrel] at h; injection h with h'; subst h'
      exact evalLogicalRelPtr64_same hrel

private theorem evalLogicalShiftPartial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.LogicalOp} {rd rn rm : Arm64.Reg} {shift : Arm64.ShiftType} {amount : Nat}
    (h : evalLogicalShiftPartial ps w op rd rn rm shift amount = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalLogicalShiftPartial at h
  dsimp only at h
  split at h
  · simp only [forceBv64_eq] at h
    exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
  · exact evalLogicalCore_same h

private theorem evalBitfieldPartial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.BitfieldOp} {rd rn : Arm64.Reg} {immr imms : Nat}
    (h : evalBitfieldPartial ps w op rd rn immr imms = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalBitfieldPartial at h
  dsimp only at h
  split at h
  · simp only [forceBv64_eq] at h; injection h with h'; subst h'
    exact advancePc_same_of (setRegByWidthConc_same ps w rd _)
  · cases hpt : partialBitfieldTag ps w op (getRegTagByWidth ps w rd) (getRegTagByWidth ps w rn) immr imms with
    | none => rw [hpt] at h; exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
    | some tag' =>
      rw [hpt] at h; simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h

private theorem evalCondSelectPartial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.CondSelectOp} {rd rn rm : Arm64.Reg} {cond : Arm64.CondCode}
    (h : evalCondSelectPartial ps w op rd rn rm cond = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalCondSelectPartial at h
  split at h
  · cases h
  · dsimp only at h; split at h
    · exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
    · simp only [forceBv64_eq] at h
      exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h

private theorem evalFmovGprVecPartial_same {ps ps' : Arm64PartialFastState} {sf : Bool}
    {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : BitVec 5}
    (h : evalFmovGprVecPartial ps sf ftype rmode opcode rn rd = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalFmovGprVecPartial at h
  split at h
  · split at h
    · injection h with h'; subst h'; simp
    · split at h
      · injection h with h'; subst h'; simp
      · split at h
        · injection h with h'; subst h'; simp
        · cases h
  · split at h
    · split at h
      · injection h with h'; subst h'; simp
      · split at h
        · injection h with h'; subst h'; simp
        · split at h
          · injection h with h'; subst h'; simp
          · cases h
    · cases h

private theorem evalCbzPartial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {isNonZero : Bool} {rt : Arm64.Reg} {offset : BitVec 64}
    (h : evalCbzPartial ps w isNonZero rt offset = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  have hbr : ∀ (b : Bool),
      (if b = true then forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
       else some ps.advancePc) = some ps' →
      ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := fun b hb =>
    ite_opt_same
      (fun h => by rw [forceBv64_eq] at h; injection h with h'; subst h'; simp)
      (fun h => by injection h with h'; subst h'; simp) hb
  unfold evalCbzPartial at h; dsimp only at h
  refine ite_opt_same (hbr _) (fun h => ?_) h
  cases w with
  | W32 =>
    dsimp only [widthCases] at h
    cases htag : ps.getGprTag rt with
    | conc | unknown | relPtr _ _ | negRelPtr _ _ => rw [htag] at h; cases h
    | bytes bs =>
      rw [htag] at h; dsimp only at h
      exact ite_opt_same (hbr _) (fun h => by cases h) h
  | W64 =>
    dsimp only [widthCases] at h
    cases htag : ps.getGprTag rt with
    | conc | unknown | negRelPtr _ _ => rw [htag] at h; cases h
    | relPtr id off =>
      rw [htag] at h; dsimp only at h
      exact ite_opt_same (hbr _) (fun h => by cases h) h
    | bytes bs =>
      rw [htag] at h; dsimp only at h
      exact ite_opt_same (hbr _) (fun h => by cases h) h

private theorem evalTbzPartial_same {ps ps' : Arm64PartialFastState} {isNonZero : Bool}
    {rt : Arm64.Reg} {bitPos : Nat} {offset : BitVec 64}
    (h : evalTbzPartial ps isNonZero rt bitPos offset = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalTbzPartial at h; split at h
  · cases h
  · dsimp only at h; split at h
    · simp only [forceBv64_eq] at h; injection h with h'; subst h'; simp
    · injection h with h'; subst h'; simp

private theorem evalSysRegPartial_same {ps ps' : Arm64PartialFastState} {isRead : Bool}
    {sysreg : BitVec 15} {rt : Arm64.Reg}
    (h : evalSysRegPartial ps isRead sysreg rt = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalSysRegPartial at h
  split at h
  · split at h
    · injection h with h'; subst h'; simp
    · split at h
      · injection h with h'; subst h'
        exact advancePc_same_of (setTpidrEl0_same ps (ps.fs.readReg64 rt))
      · cases h
  · split at h
    · split at h
      · split at h
        · injection h with h'; subst h'; simp
        · exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
      · split at h <;> (injection h with h'; subst h'; simp)
    · split at h
      · split at h
        · split at h
          · simp only [forceBv64_eq] at h; injection h with h'; subst h'; simp
          · cases h
        · split at h <;> (injection h with h'; subst h'; simp)
      · split at h
        · split at h
          · injection h with h'; subst h'; simp
          · split at h
            · injection h with h'; subst h'; simp
            · cases h
        · split at h
          · split at h
            · injection h with h'; subst h'; simp
            · cases h
          · split at h
            · split at h
              · split at h
                · injection h with h'; subst h'; simp
                · cases h
              · split at h
                · injection h with h'; subst h'; simp
                · cases h
            · cases h

private theorem evalCondCompareImmPartial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {isSub : Bool} {rn : Arm64.Reg} {imm5 : BitVec 5} {nzcv : BitVec 4} {cond : Arm64.CondCode}
    (h : evalCondCompareImmPartial ps w isSub rn imm5 nzcv cond = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalCondCompareImmPartial at h
  split at h
  · cases h
  · split at h
    · dsimp only at h; split at h
      · injection h with h'; subst h'
        exact advancePc_same_of (applyOptPState_same ps _)
      · cases w with
        | W32 => cases h
        | W64 =>
          dsimp only [widthCases] at h
          cases htag : getRegTagByWidth ps .W64 rn with
          | conc | unknown | negRelPtr _ _ | bytes _ => rw [htag] at h; cases h
          | relPtr id off =>
            rw [htag] at h; dsimp only at h; split at h
            · injection h with h'; subst h'; simp
            · cases h
    · injection h with h'; subst h'; simp

private theorem evalDataProc3Partial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.DataProc3Op} {rd rn rm ra : Arm64.Reg}
    (h : evalDataProc3Partial ps w op rd rn rm ra = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalDataProc3Partial at h
  cases w with
  | W32 => cases h
  | W64 =>
    dsimp only [widthCases] at h
    cases op with
    | MADD =>
      dsimp only [evalDataProc3MaddSub64] at h
      refine ite_opt_same (fun h => ?_) (fun h => by cases h) h
      cases htag : ps.getGprTag ra with
      | conc =>
        rw [htag] at h; simp only [forceBv64_eq] at h; injection h with h'; subst h'; simp
      | unknown | bytes _ => rw [htag] at h; cases h
      | relPtr id off =>
        rw [htag] at h; simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
      | negRelPtr id off =>
        rw [htag] at h; simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
    | MSUB =>
      dsimp only [evalDataProc3MaddSub64] at h
      refine ite_opt_same (fun h => ?_) (fun h => by cases h) h
      cases htag : ps.getGprTag ra with
      | conc =>
        rw [htag] at h; simp only [forceBv64_eq] at h; injection h with h'; subst h'; simp
      | unknown | bytes _ => rw [htag] at h; cases h
      | relPtr id off =>
        rw [htag] at h; simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
      | negRelPtr id off =>
        rw [htag] at h; simp only [forceBv64_eq] at h
        exact optCases_setChecked_same (fun _ => advancePc_same_of ⟨rfl, rfl⟩) h
    | _ => cases h

private theorem evalSimdInsDupPartial_same {ps ps' : Arm64PartialFastState} {q op : Bool}
    {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (h : evalSimdInsDupPartial ps q op imm5 imm4 rn rd = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold evalSimdInsDupPartial at h
  refine ite_opt_same (fun h => by cases h) (fun h => ?_) h
  dsimp only at h
  refine ite_opt_same (fun h => by cases h) (fun h => ?_) h
  refine ite_opt_same (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) (fun h => ?_) h
  refine ite_opt_same (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) (fun h => ?_) h
  refine ite_opt_same (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) (fun h => ?_) h
  exact ite_opt_same
    (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp)
    (fun h => by cases h) h

private theorem evalHotAluPartial_same {ps ps' : Arm64PartialFastState} {inst : Arm64.Instr}
    (hstep : evalHotAluPartial ps inst = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  cases inst with
  | adr => exact evalAdrPartial_same hstep
  | moveWide => exact evalMoveWidePartial_same hstep
  | addSubImm => exact evalAddSubCore_same hstep
  | addSubShift => exact evalAddSubCore_same hstep
  | addSubExt => exact evalAddSubCore_same hstep
  | logicalImm => exact evalLogicalCore_same hstep
  | logicalShift => exact evalLogicalShiftPartial_same hstep
  | bitfield => exact evalBitfieldPartial_same hstep
  | condCompareImm => exact evalCondCompareImmPartial_same hstep
  | condSelect => exact evalCondSelectPartial_same hstep
  | dataProc3 => exact evalDataProc3Partial_same hstep
  | fmovGprVec => exact evalFmovGprVecPartial_same hstep
  | simdInsDup => exact evalSimdInsDupPartial_same hstep
  | b offset =>
    change forceBv64 (ps.fs.pc + offset) (fun target => some (ps.setPc target)) = some ps' at hstep
    rw [forceBv64_eq] at hstep; injection hstep with h'; subst h'; simp
  | bl offset =>
    change forceBv64 (ps.fs.pc + 4#64) (fun link =>
      forceBv64 (ps.fs.pc + offset) (fun target =>
        some ((ps.setReg64Conc Arm64.Reg.lr link).setPc target))) = some ps' at hstep
    rw [forceBv64_eq, forceBv64_eq] at hstep; injection hstep with h'; subst h'; simp
  | bCond cond offset =>
    change (if ps.pstatePoison && !condIsAlways cond then none
      else if Arm64.ConditionHolds cond ps.fs.pstate then
        forceBv64 (ps.fs.pc + offset) fun target => some (ps.setPc target)
      else some ps.advancePc) = some ps' at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · rw [forceBv64_eq] at hstep; injection hstep with h'; subst h'; simp
      · injection hstep with h'; subst h'; simp
  | br rn =>
    change (if (ps.getGprTag rn).isConc then some (ps.setPc (ps.fs.readReg64 rn)) else none) = some ps' at hstep
    split at hstep
    · injection hstep with h'; subst h'; simp
    · cases hstep
  | blr rn =>
    change (if (ps.getGprTag rn).isConc then
      let target := ps.fs.readReg64 rn
      forceBv64 (ps.fs.pc + 4#64) fun link =>
        some ((ps.setReg64Conc Arm64.Reg.lr link).setPc target)
      else none) = some ps' at hstep
    split at hstep
    · rw [forceBv64_eq] at hstep; injection hstep with h'; subst h'; simp
    · cases hstep
  | ret rn =>
    change (if (ps.getGprTag rn).isConc then some (ps.setPc (ps.fs.readReg64 rn)) else none) = some ps' at hstep
    split at hstep
    · injection hstep with h'; subst h'; simp
    · cases hstep
  | cbz => exact evalCbzPartial_same hstep
  | tbz => exact evalTbzPartial_same hstep
  | nop =>
    change some ps.advancePc = some ps' at hstep
    injection hstep with h'; subst h'; simp
  | hint _ =>
    change some ps.advancePc = some ps' at hstep
    injection hstep with h'; subst h'; simp
  | barrier _ _ =>
    change some ps.advancePc = some ps' at hstep
    injection hstep with h'; subst h'; simp
  | sysReg => exact evalSysRegPartial_same hstep
  | msrDitImm imm4 =>
    change some (ps.setDit (imm4.getLsbD 0)).advancePc = some ps' at hstep
    injection hstep with h'; subst h'; simp
  | _ => cases hstep

private theorem evalHotAluPartial_exec_mem_eq {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalHotAluPartial ps inst = some ps') :
    (Arm64.execInstPure inst s).mem = s.mem := by
  cases inst with
  | adr | moveWide | bitfield | condSelect | b | bl | br | blr | ret
  | nop | hint _ | barrier _ _ | msrDitImm => rfl
  | addSubImm => exact (evalAddSubImmPartial_sound hag hstep).2
  | addSubShift => exact (evalAddSubShiftPartial_sound hag hstep).2
  | addSubExt => exact (evalAddSubExtPartial_sound hag hstep).2
  | logicalImm => exact (evalLogicalImmPartial_sound hag hstep).2
  | logicalShift => exact (evalLogicalShiftPartial_sound hag hstep).2
  | condCompareImm => exact (evalCondCompareImmPartial_sound hag hstep).2
  | dataProc3 => exact (evalDataProc3Partial_sound hag hstep).2
  | fmovGprVec => exact (evalFmovGprVecPartial_sound hag hstep).2
  | simdInsDup => exact (evalSimdInsDupPartial_sound hag hstep).2
  | bCond cond offset =>
    change (if Arm64.ConditionHolds cond s.pstate then s.setPC (s.pc + offset) else s.advancePC).mem = s.mem
    split <;> rfl
  | cbz w isNonZero rt offset =>
    change (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)
      then s.setPC (s.pc + offset) else s.advancePC).mem = s.mem
    cases (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) <;> rfl
  | tbz w isNonZero rt bitPos offset =>
    change (if (s.readReg64 rt).getLsbD bitPos == isNonZero then s.setPC (s.pc + offset)
      else s.advancePC).mem = s.mem
    split <;> rfl
  | sysReg => exact (evalSysRegPartial_sound hag hstep).2
  | _ => cases hstep

/-- Guarded master soundness theorem for `evalHotAluPartial`: in addition to `evalHotAluPartial_sound`,
    preserves `ps.guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved` (trivially, since
    Tier 1 ALU/branch/system instructions never modify memory). -/
theorem evalHotAluPartial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalHotAluPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  obtain ⟨h1, h2, h3⟩ := evalHotAluPartial_sound hag hstep
  obtain ⟨hfm, hgs⟩ := evalHotAluPartial_same hstep
  have hmem := evalHotAluPartial_exec_mem_eq hag hstep
  exact ⟨h1, h2, h3, hgs, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
     GuardedPreserved.of_eq hmem⟩⟩

end ProofLib.Arm64.FastExec
