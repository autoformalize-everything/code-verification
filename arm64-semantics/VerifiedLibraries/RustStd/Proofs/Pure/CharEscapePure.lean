/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.UnicodePure
public import VerifiedLibraries.RustStd.Proofs.Pure.Hex
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure

/-!
# Pure Models & Bitvector Lemmas for `white_space::lookup`, `<char>::is_assigned`, & `<char>::escape_debug_ext`

Pure mathematical foundation (`Proofs/Pure`, importing only `ProofLib.Pure` and sibling `Pure.*`
modules) for Rust `libcore`'s character classification and debug-escaping routines:
1. `escapeGraphemeFlag`, `escapeSingleFlag`, `escapeDoubleFlag` — ABI bit extractors for
   `core::char::EscapeDebugExtArgs` packed in `w2`.
2. `charIsAssignedPure`, `escapeDebugNonAsciiPrintablePure`, `escapeDebugIsPrintablePure`,
   `escapeDebugHexBytes`, `escapeDebugAsciiBytes`, and `escapeDebugSpecBytesPure` — exact pure
   models of `<char>::is_assigned` and `<char>::escape_debug_ext`.
3. Bitvector equivalence lemmas for `white_space::lookup` (`whiteSpaceLookup_bv_eq`),
   `<char>::is_assigned` (`charIsAssigned_high_bv_eq`), the 4-lane SIMD range check in
   `escape_debug_ext` (`escapeDebugSimdHit_iff`), and the `clz`-indexed `\u{...}` hex buffer
   construction (`clz32_or1_lsr2_spec`, `escapeDebugHexBuf_slice_eq`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

open AtomSep.Pure

/-! ## 1. `EscapeDebugExtArgs` Flag Extractors -/

/-- Bit 0 of `w2`: `escape_grapheme_extended`. -/
@[expose] def escapeGraphemeFlag (flags : BitVec 32) : Bool :=
  flags.getLsbD 0

/-- Bit 8 of `w2`: `escape_single_quote`. -/
@[expose] def escapeSingleFlag (flags : BitVec 32) : Bool :=
  flags.getLsbD 8

/-- Bits 16..23 of `w2` nonzero: `escape_double_quote` (`(w2 &&& 0xffffff) ≥ 0x10000`). -/
@[expose] def escapeDoubleFlag (flags : BitVec 32) : Bool :=
  decide (0x10000 ≤ (flags &&& 0xffffff#32).toNat)

theorem escapeFlags_strDebug :
    escapeSingleFlag 0x10001#32 = false ∧
    escapeDoubleFlag 0x10001#32 = true ∧
    escapeGraphemeFlag 0x10001#32 = true := by
  decide

theorem escapeFlags_charDebug :
    escapeSingleFlag 0x00101#32 = true ∧
    escapeDoubleFlag 0x00101#32 = false ∧
    escapeGraphemeFlag 0x00101#32 = true := by
  decide

theorem escapeFlags_all :
    escapeSingleFlag 0x10101#32 = true ∧
    escapeDoubleFlag 0x10101#32 = true ∧
    escapeGraphemeFlag 0x10101#32 = true := by
  decide

theorem escapeDoubleFlag_eq_not_ult (flags : BitVec 32) :
    (!BitVec.ult (flags &&& 0xffffff#32) 0x10000#32) = escapeDoubleFlag flags := by
  unfold escapeDoubleFlag
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq,
    BitVec.toNat_ofNat]
  omega

/-! ## 2. Pure Models for `is_assigned` & `escape_debug_ext` -/

/-- Pure model of `core::char::methods::<impl char>::is_assigned`, parameterized by the
    `cn_planes_0_3::lookup_slow` predicate. -/
@[expose] def charIsAssignedPure (cnLookup : Nat → Bool) (c : Nat) : Bool :=
  if c < 0x378 then true
  else if c < 0x3fffe then !cnLookup c
  else if c == 0xe0001 then true
  else if 0xe0020 ≤ c && c < 0xe0080 then true
  else if 0xe0100 ≤ c && c < 0xe01f0 then true
  else if 0xf0000 ≤ c && c < 0xffffe then true
  else if 0x100000 ≤ c && c < 0x10fffe then true
  else false

/-- Pure non-ASCII printability decision computed by `core::char::methods::<impl char>::escape_debug_ext`,
    parameterized by the four compressed Unicode lookup predicates and `escapeGrapheme`. -/
@[expose] def escapeDebugNonAsciiPrintablePure
    (cnLookup graphemeLookup defIgnLookup cfLookup : Nat → Bool)
    (escapeGrapheme : Bool) (c : Nat) : Bool :=
  if c < 0x20 then false
  else if 0x7f ≤ c && c < 0xa0 then false
  else if 0xe000 ≤ c && c < 0xf900 then false
  else if 0xf0000 ≤ c && c < 0xffffe then false
  else if c == 0x20 then false
  else if 0x100000 ≤ c && c < 0x10fffe then false
  else if c < 0x85 then charIsAssignedPure cnLookup c
  else if rustWhiteSpaceNonAscii c then false
  else if 0x2ff < c then
    if escapeGrapheme && graphemeLookup c then false
    else if defIgnLookup c then false
    else if cfLookup c then false
    else charIsAssignedPure cnLookup c
  else if c ≤ 0xac then charIsAssignedPure cnLookup c
  else if defIgnLookup c then false
  else if cfLookup c then false
  else charIsAssignedPure cnLookup c

/-- Flag-parametric printability predicate for `core::char::methods::<impl char>::escape_debug_ext`,
    parameterized by the non-ASCII printability oracle `nonAsciiPrintable`. -/
@[expose] def escapeDebugIsPrintablePure (nonAsciiPrintable : Bool → Nat → Bool)
    (escapeSingle escapeDouble escapeGrapheme : Bool) (cp : Nat) : Bool :=
  if cp == 0x00 || cp == 0x09 || cp == 0x0A || cp == 0x0D || cp == 0x5C then false
  else if cp == 0x22 then !escapeDouble
  else if cp == 0x27 then !escapeSingle
  else if 0x20 ≤ cp && cp < 0x7F then true
  else nonAsciiPrintable escapeGrapheme cp

/-- Canonical Unicode hex escape `\u{<lowerhex>}` for code point `cp`. -/
@[expose] def escapeDebugHexBytes (cp : Nat) : List (BitVec 8) :=
  [0x5c#8, 0x75#8, 0x7b#8] ++ formatLowerHexNat cp ++ [0x7d#8]

/-- Exact ASCII escape bytes produced by `core::char::methods::<impl char>::escape_debug_ext`
    whenever `cp` is escaped rather than emitted literally as `EscapeIterInner::Char(c)`. -/
@[expose] def escapeDebugAsciiBytes (cp : Nat) : List (BitVec 8) :=
  if cp == 0x00 then [0x5c#8, 0x30#8]
  else if cp == 0x09 then [0x5c#8, 0x74#8]
  else if cp == 0x0A then [0x5c#8, 0x6e#8]
  else if cp == 0x0D then [0x5c#8, 0x72#8]
  else if cp == 0x22 then [0x5c#8, 0x22#8]
  else if cp == 0x27 then [0x5c#8, 0x27#8]
  else if cp == 0x5C then [0x5c#8, 0x5c#8]
  else escapeDebugHexBytes cp

/-- Complete rendered UTF-8 / ASCII byte sequence for `escape_debug_ext(c, flags)`. -/
@[expose] def escapeDebugSpecBytesPure (nonAsciiPrintable : Bool → Nat → Bool)
    (escapeSingle escapeDouble escapeGrapheme : Bool) (c : Char) : List (BitVec 8) :=
  if escapeDebugIsPrintablePure nonAsciiPrintable escapeSingle escapeDouble escapeGrapheme c.toNat
  then utf8Char c
  else escapeDebugAsciiBytes c.toNat

theorem escapeDebugAsciiBytes_length_bounds {cp : Nat} (hcp : cp ≤ 0x10FFFF) :
    2 ≤ (escapeDebugAsciiBytes cp).length ∧ (escapeDebugAsciiBytes cp).length ≤ 10 := by
  have hhex : 1 ≤ (formatLowerHexNat cp).length ∧ (formatLowerHexNat cp).length ≤ 6 := by
    refine ⟨formatLowerHexNat_length_pos cp, ?_⟩
    have haux : ∀ k m, m < 16 ^ k → 1 ≤ k → (formatLowerHexNat m).length ≤ k := by
      intro k
      induction k with
      | zero => intro _ _ hk; omega
      | succ k' ih =>
        intro m hm _
        by_cases hlt : m < 16
        · rw [formatLowerHexNat_lt16 hlt]; simp
        · rw [formatLowerHexNat_ge16 (by omega), List.length_append, List.length_singleton]
          cases k' with
          | zero => simp at hm; omega
          | succ k'' =>
            have hdiv : m / 16 < 16 ^ (k'' + 1) := by
              rw [Nat.pow_succ] at hm; exact Nat.div_lt_of_lt_mul (by omega)
            have := ih (m / 16) hdiv (by omega)
            omega
    exact haux 6 cp (by omega) (by decide)
  unfold escapeDebugAsciiBytes
  repeat (split; · simp)
  simp only [escapeDebugHexBytes, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## 3. Bitvector Equivalence Lemmas for `white_space::lookup` -/

theorem rustWhitespaceMapBytes_bit1_eq (lo : Nat) (hlo : lo < 256) :
    (((rustWhitespaceMapBytes.getD lo 0#8).zeroExtend 32 >>> 1) &&& 1#32) =
      if rustWhiteSpaceNonAscii (0x2000 + lo) then 1#32 else 0#32 := by
  revert hlo
  suffices ∀ i : Fin 256,
      (((rustWhitespaceMapBytes.getD i.val 0#8).zeroExtend 32 >>> 1) &&& 1#32) =
        if rustWhiteSpaceNonAscii (0x2000 + i.val) then 1#32 else 0#32 by
    intro hlo; exact this ⟨lo, hlo⟩
  decide +kernel

theorem whiteSpaceLookup_lowPages_eq (c : BitVec 32) (hhi : (c >>> 8).toNat ≤ 0x1f) :
    (let hi := c >>> 8
     let lo := c &&& 0xff#32
     let b0 : BitVec 32 := if lo == 0x85#32 || lo == 0xa0#32 then 1#32 else 0#32
     let b16 : BitVec 32 := if hi == 0x16#32 then (if c == 0x1680#32 then 1#32 else 0#32) else 0#32
     if hi == 0#32 then b0 else b16) =
    if rustWhiteSpaceNonAscii c.toNat then 1#32 else 0#32 := by
  have hhi_eq : (c >>> 8).toNat = c.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo_eq : (c &&& 0xff#32).toNat = c.toNat % 256 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 8
  have hc_lt : c.toNat < 0x2000 := by omega
  dsimp only []
  unfold rustWhiteSpaceNonAscii
  by_cases h0 : c.toNat / 256 = 0
  · have hhi0 : (c >>> 8 == 0#32) = true := by
      apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; simp [hhi_eq, h0]
    have hlo_c : (c &&& 0xff#32).toNat = c.toNat := by omega
    have h85 : (c &&& 0xff#32 == 0x85#32) = (c.toNat == 0x85) := by
      apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq, hlo_c]
    have ha0 : (c &&& 0xff#32 == 0xa0#32) = (c.toNat == 0xa0) := by
      apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq, hlo_c]
    simp only [hhi0, ↓reduceIte, h85, ha0]
    have hno : (c.toNat == 0x1680) = false ∧
        (decide (0x2000 ≤ c.toNat) && decide (c.toNat ≤ 0x200a)) = false ∧
        (c.toNat == 0x2028) = false ∧ (c.toNat == 0x2029) = false ∧
        (c.toNat == 0x202f) = false ∧ (c.toNat == 0x205f) = false ∧
        (c.toNat == 0x3000) = false := by
      refine ⟨by simp; omega, ?_, by simp; omega, by simp; omega, by simp; omega,
        by simp; omega, by simp; omega⟩
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1, hno.2.2.2.2.2.1,
      hno.2.2.2.2.2.2, Bool.or_false]
  · have hhi0 : (c >>> 8 == 0#32) = false := by
      simp [beq_eq_false_iff_ne, BitVec.toNat_eq, hhi_eq, h0]
    simp only [hhi0, Bool.false_eq_true, ↓reduceIte]
    by_cases h16 : c.toNat / 256 = 0x16
    · have hhi16 : (c >>> 8 == 0x16#32) = true := by
        apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; simp [hhi_eq, h16]
      have hc1680 : (c == 0x1680#32) = (c.toNat == 0x1680) := by
        apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]
      simp only [hhi16, ↓reduceIte, hc1680]
      have hno : (c.toNat == 0x85) = false ∧ (c.toNat == 0xa0) = false ∧
          (decide (0x2000 ≤ c.toNat) && decide (c.toNat ≤ 0x200a)) = false ∧
          (c.toNat == 0x2028) = false ∧ (c.toNat == 0x2029) = false ∧
          (c.toNat == 0x202f) = false ∧ (c.toNat == 0x205f) = false ∧
          (c.toNat == 0x3000) = false := by
        refine ⟨by simp; omega, by simp; omega, ?_, by simp; omega, by simp; omega,
          by simp; omega, by simp; omega, by simp; omega⟩
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1, hno.2.2.2.2.2.1,
        hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, Bool.false_or, Bool.or_false]
    · have hhi16 : (c >>> 8 == 0x16#32) = false := by
        simp [beq_eq_false_iff_ne, BitVec.toNat_eq, hhi_eq, h16]
      simp only [hhi16, Bool.false_eq_true, ↓reduceIte]
      have hfalse : (c.toNat == 0x85 || c.toNat == 0xa0 || c.toNat == 0x1680 ||
          (decide (0x2000 ≤ c.toNat) && decide (c.toNat ≤ 0x200a)) ||
          c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x202f ||
          c.toNat == 0x205f || c.toNat == 0x3000) = false := by
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
          decide_eq_false_iff_not]
        omega
      simp [hfalse]

theorem whiteSpaceLookup_page30_eq (c : BitVec 32) (hhi : (c >>> 8).toNat = 0x30) :
    (if c == 0x3000#32 then 1#32 else 0#32) =
      if rustWhiteSpaceNonAscii c.toNat then 1#32 else 0#32 := by
  have hhi_eq : (c >>> 8).toNat = c.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hc3000 : (c == 0x3000#32) = (c.toNat == 0x3000) := by
    apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]
  rw [hc3000]
  unfold rustWhiteSpaceNonAscii
  have hno : (c.toNat == 0x85) = false ∧ (c.toNat == 0xa0) = false ∧ (c.toNat == 0x1680) = false ∧
      (decide (0x2000 ≤ c.toNat) && decide (c.toNat ≤ 0x200a)) = false ∧
      (c.toNat == 0x2028) = false ∧ (c.toNat == 0x2029) = false ∧
      (c.toNat == 0x202f) = false ∧ (c.toNat == 0x205f) = false := by
    refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_,
      by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1, hno.2.2.2.2.2.1,
    hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, Bool.false_or]

theorem whiteSpaceLookup_otherPage_false (c : BitVec 32)
    (hgt : 0x1f < (c >>> 8).toNat) (hne20 : (c >>> 8).toNat ≠ 0x20) (hne30 : (c >>> 8).toNat ≠ 0x30) :
    rustWhiteSpaceNonAscii c.toNat = false := by
  have hhi_eq : (c >>> 8).toNat = c.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold rustWhiteSpaceNonAscii
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not]
  omega

/-! ## 4. Bitvector Range Lemmas for `<char>::is_assigned` -/

theorem bv32_sub_ult_iff {c lo len : BitVec 32}
    (hsum : lo.toNat + len.toNat < 2 ^ 32) :
    BitVec.ult (c - lo) len = true ↔ lo.toNat ≤ c.toNat ∧ c.toNat < lo.toNat + len.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]
  have hc := c.isLt
  have hlo := lo.isLt
  have hlen := len.isLt
  omega

theorem charIsAssigned_sub_e0020_iff (c : BitVec 32) :
    BitVec.ult (((c - 0xe0000#32) - 0x100#32) + 0xe0#32) 0x60#32 = true ↔
      0xe0020 ≤ c.toNat ∧ c.toNat < 0xe0080 := by
  have hrew : ((c - 0xe0000#32) - 0x100#32) + 0xe0#32 = c - 0xe0020#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := c.isLt; omega
  rw [hrew]
  simpa using bv32_sub_ult_iff (c := c) (lo := 0xe0020#32) (len := 0x60#32) (by decide)

theorem charIsAssigned_sub_e0100_iff (c : BitVec 32) :
    BitVec.ult ((c - 0xe0000#32) - 0x100#32) 0xf0#32 = true ↔
      0xe0100 ≤ c.toNat ∧ c.toNat < 0xe01f0 := by
  have hrew : (c - 0xe0000#32) - 0x100#32 = c - 0xe0100#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := c.isLt; omega
  rw [hrew]
  simpa using bv32_sub_ult_iff (c := c) (lo := 0xe0100#32) (len := 0xf0#32) (by decide)

theorem charIsAssigned_sub_f0000_iff (c : BitVec 32) :
    BitVec.ult (c - 0xf0000#32) 0xfffe#32 = true ↔
      0xf0000 ≤ c.toNat ∧ c.toNat < 0xffffe := by
  simpa using bv32_sub_ult_iff (c := c) (lo := 0xf0000#32) (len := 0xfffe#32) (by decide)

theorem charIsAssigned_sub_100000_iff (c : BitVec 32) :
    BitVec.ult (c - 0x100000#32) 0xfffe#32 = true ↔
      0x100000 ≤ c.toNat ∧ c.toNat < 0x10fffe := by
  simpa using bv32_sub_ult_iff (c := c) (lo := 0x100000#32) (len := 0xfffe#32) (by decide)

/-! ## 5. SIMD 4-Lane Range Check Constants & Equivalence (`escape_debug_ext`) -/

/-- Exact 16-byte constant `cst16_off0`: 4×u32 LE `[0, -0x7f, -0xe000, -0xf0000]`. -/
@[expose] def escapeDebugCst16Off0Bytes : List (BitVec 8) :=
  Arm64.leBytes32 0#32 ++ Arm64.leBytes32 (0#32 - 0x7f#32) ++
  Arm64.leBytes32 (0#32 - 0xe000#32) ++ Arm64.leBytes32 (0#32 - 0xf0000#32)

/-- Exact 16-byte constant `cst16_off10`: 4×u32 LE `[0x20, 0x21, 0x1900, 0xfffe]`. -/
@[expose] def escapeDebugCst16Off10Bytes : List (BitVec 8) :=
  Arm64.leBytes32 0x20#32 ++ Arm64.leBytes32 0x21#32 ++
  Arm64.leBytes32 0x1900#32 ++ Arm64.leBytes32 0xfffe#32

/-- 128-bit little-endian vector value of `escapeDebugCst16Off0Bytes`. -/
@[expose] def escapeDebugCst16Off0Vec : BitVec 128 :=
  0xfff10000#32 ++ 0xffff2000#32 ++ 0xffffff81#32 ++ 0#32

/-- 128-bit little-endian vector value of `escapeDebugCst16Off10Bytes`. -/
@[expose] def escapeDebugCst16Off10Vec : BitVec 128 :=
  0xfffe#32 ++ 0x1900#32 ++ 0x21#32 ++ 0x20#32

/-- Replicate a 32-bit value across all four 32-bit lanes of a 128-bit vector (`dup v.4s, w`). -/
@[expose] def dup4s (w : BitVec 32) : BitVec 128 :=
  w ++ w ++ w ++ w

/-- Extract 32-bit lane `i` (`0..3`) from a 128-bit vector. -/
@[expose] def lane32 (v : BitVec 128) (i : Nat) : BitVec 32 :=
  (v >>> (32 * i)).truncate 32

/-- Lane-wise 32-bit `add v.4s`. -/
@[expose] def add4s (a b : BitVec 128) : BitVec 128 :=
  (lane32 a 3 + lane32 b 3) ++ (lane32 a 2 + lane32 b 2) ++
  (lane32 a 1 + lane32 b 1) ++ (lane32 a 0 + lane32 b 0)

/-- Lane-wise unsigned greater-than `cmhi v.4s, hi, lo` (`hi >_u lo`). -/
@[expose] def cmhi4s (hi lo : BitVec 128) : BitVec 128 :=
  let m := fun i => if BitVec.ult (lane32 lo i) (lane32 hi i) then 0xffffffff#32 else 0#32
  m 3 ++ m 2 ++ m 1 ++ m 0

/-- Unsigned maximum across 4×u32 lanes (`umaxv s, v.4s`). -/
@[expose] def umaxv4s (v : BitVec 128) : BitVec 32 :=
  let m01 := if BitVec.ult (lane32 v 0) (lane32 v 1) then lane32 v 1 else lane32 v 0
  let m23 := if BitVec.ult (lane32 v 2) (lane32 v 3) then lane32 v 3 else lane32 v 2
  if BitVec.ult m01 m23 then m23 else m01

/-- Pure 4-lane SIMD range-hit predicate in `escape_debug_ext`:
    true iff `c ∈ [0, 0x20) ∪ [0x7f, 0xa0) ∪ [0xe000, 0xf900) ∪ [0xf0000, 0xffffe)`. -/
@[expose] def escapeDebugSimdRangeHit (c : Nat) : Bool :=
  c < 0x20 || (0x7f ≤ c && c < 0xa0) || (0xe000 ≤ c && c < 0xf900) || (0xf0000 ≤ c && c < 0xffffe)

private theorem lane32_pack4_0 (w3 w2 w1 w0 : BitVec 32) :
    lane32 (w3 ++ w2 ++ w1 ++ w0) 0 = w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Nat.mul_zero,
    hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]
  simp [hi]

private theorem lane32_pack4_1 (w3 w2 w1 w0 : BitVec 32) :
    lane32 (w3 ++ w2 ++ w1 ++ w0) 1 = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
    Bool.true_and]
  rw [BitVec.getLsbD_append]
  simp only [show ¬(32 * 1 + i < 32) by omega, ↓reduceIte]
  rw [BitVec.getLsbD_append]
  have h1 : 32 * 1 + i - 32 = i := by omega
  simp [h1, hi]

private theorem lane32_pack4_2 (w3 w2 w1 w0 : BitVec 32) :
    lane32 (w3 ++ w2 ++ w1 ++ w0) 2 = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
    Bool.true_and]
  rw [BitVec.getLsbD_append]
  simp only [show ¬(32 * 2 + i < 32) by omega, ↓reduceIte]
  rw [BitVec.getLsbD_append]
  simp only [show ¬(32 * 2 + i - 32 < 32) by omega, ↓reduceIte]
  rw [BitVec.getLsbD_append]
  have h1 : 32 * 2 + i - 32 - 32 = i := by omega
  simp [h1, hi]

private theorem lane32_pack4_3 (w3 w2 w1 w0 : BitVec 32) :
    lane32 (w3 ++ w2 ++ w1 ++ w0) 3 = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
    Bool.true_and]
  rw [BitVec.getLsbD_append]
  simp only [show ¬(32 * 3 + i < 32) by omega, ↓reduceIte]
  rw [BitVec.getLsbD_append]
  simp only [show ¬(32 * 3 + i - 32 < 32) by omega, ↓reduceIte]
  rw [BitVec.getLsbD_append]
  have h1 : 32 * 3 + i - 32 - 32 - 32 = i := by omega
  simp [show ¬(32 * 3 + i - 32 - 32 < 32) by omega, h1]

private theorem add4s_pack4 (a3 a2 a1 a0 b3 b2 b1 b0 : BitVec 32) :
    add4s (a3 ++ a2 ++ a1 ++ a0) (b3 ++ b2 ++ b1 ++ b0) =
      (a3 + b3) ++ (a2 + b2) ++ (a1 + b1) ++ (a0 + b0) := by
  unfold add4s
  rw [lane32_pack4_0, lane32_pack4_1, lane32_pack4_2, lane32_pack4_3,
      lane32_pack4_0, lane32_pack4_1, lane32_pack4_2, lane32_pack4_3]

private theorem cmhi4s_pack4 (a3 a2 a1 a0 b3 b2 b1 b0 : BitVec 32) :
    cmhi4s (a3 ++ a2 ++ a1 ++ a0) (b3 ++ b2 ++ b1 ++ b0) =
      (if BitVec.ult b3 a3 then 0xffffffff#32 else 0#32) ++
      (if BitVec.ult b2 a2 then 0xffffffff#32 else 0#32) ++
      (if BitVec.ult b1 a1 then 0xffffffff#32 else 0#32) ++
      (if BitVec.ult b0 a0 then 0xffffffff#32 else 0#32) := by
  dsimp only [cmhi4s]
  rw [lane32_pack4_0, lane32_pack4_1, lane32_pack4_2, lane32_pack4_3,
      lane32_pack4_0, lane32_pack4_1, lane32_pack4_2, lane32_pack4_3]

private theorem umaxv4s_masks (b0 b1 b2 b3 : Bool) :
    umaxv4s ((if b3 then 0xffffffff#32 else 0#32) ++
             (if b2 then 0xffffffff#32 else 0#32) ++
             (if b1 then 0xffffffff#32 else 0#32) ++
             (if b0 then 0xffffffff#32 else 0#32)) =
      if (b0 || b1 || b2 || b3) then 0xffffffff#32 else 0#32 := by
  have hlt : BitVec.ult 0#32 0xffffffff#32 = true := by decide
  have hgt : BitVec.ult 0xffffffff#32 0#32 = false := by decide
  have heq0 : BitVec.ult 0#32 0#32 = false := by decide
  have heq1 : BitVec.ult 0xffffffff#32 0xffffffff#32 = false := by decide
  unfold umaxv4s
  rw [lane32_pack4_0, lane32_pack4_1, lane32_pack4_2, lane32_pack4_3]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [hlt, hgt, heq0, heq1]

theorem escapeDebugSimd_umaxv_eq (c : BitVec 32) :
    umaxv4s (cmhi4s escapeDebugCst16Off10Vec (add4s (dup4s c) escapeDebugCst16Off0Vec)) =
      if escapeDebugSimdRangeHit c.toNat then 0xffffffff#32 else 0#32 := by
  have hneg1 : (0xffffff81#32 : BitVec 32) = -0x7f#32 := by decide
  have hneg2 : (0xffff2000#32 : BitVec 32) = -0xe000#32 := by decide
  have hneg3 : (0xfff10000#32 : BitVec 32) = -0xf0000#32 := by decide
  have h1 : c + 0xffffff81#32 = c - 0x7f#32 := by rw [hneg1, ← BitVec.sub_eq_add_neg]
  have h2 : c + 0xffff2000#32 = c - 0xe000#32 := by rw [hneg2, ← BitVec.sub_eq_add_neg]
  have h3 : c + 0xfff10000#32 = c - 0xf0000#32 := by rw [hneg3, ← BitVec.sub_eq_add_neg]
  have hcm0 : BitVec.ult c 0x20#32 = decide (c.toNat < 0x20) := by
    apply Bool.eq_iff_iff.mpr; simp [BitVec.ult]
  have hcm1 : BitVec.ult (c - 0x7f#32) 0x21#32 = (decide (0x7f ≤ c.toNat) && decide (c.toNat < 0xa0)) := by
    apply Bool.eq_iff_iff.mpr
    have h := bv32_sub_ult_iff (c := c) (lo := 0x7f#32) (len := 0x21#32) (by decide)
    simpa [Bool.and_eq_true, decide_eq_true_eq] using h
  have hcm2 : BitVec.ult (c - 0xe000#32) 0x1900#32 = (decide (0xe000 ≤ c.toNat) && decide (c.toNat < 0xf900)) := by
    apply Bool.eq_iff_iff.mpr
    have h := bv32_sub_ult_iff (c := c) (lo := 0xe000#32) (len := 0x1900#32) (by decide)
    simpa [Bool.and_eq_true, decide_eq_true_eq] using h
  have hcm3 : BitVec.ult (c - 0xf0000#32) 0xfffe#32 = (decide (0xf0000 ≤ c.toNat) && decide (c.toNat < 0xffffe)) := by
    apply Bool.eq_iff_iff.mpr
    have h := bv32_sub_ult_iff (c := c) (lo := 0xf0000#32) (len := 0xfffe#32) (by decide)
    simpa [Bool.and_eq_true, decide_eq_true_eq] using h
  rw [dup4s, escapeDebugCst16Off0Vec, escapeDebugCst16Off10Vec, add4s_pack4,
      BitVec.add_zero, h1, h2, h3, cmhi4s_pack4, hcm0, hcm1, hcm2, hcm3]
  unfold escapeDebugSimdRangeHit
  exact umaxv4s_masks _ _ _ _

/-! ## 6. `clz`-Indexed `\u{...}` Hex Buffer Lemmas -/

theorem clz32_or1_lsr2_spec (c : BitVec 32) (hc : c.toNat ≤ 0x10FFFF) :
    let k := ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat
    (c.toNat < 0x10 ∧ k = 7) ∨
    (0x10 ≤ c.toNat ∧ c.toNat < 0x100 ∧ k = 6) ∨
    (0x100 ≤ c.toNat ∧ c.toNat < 0x1000 ∧ k = 5) ∨
    (0x1000 ≤ c.toNat ∧ c.toNat < 0x10000 ∧ k = 4) ∨
    (0x10000 ≤ c.toNat ∧ c.toNat < 0x100000 ∧ k = 3) ∨
    (0x100000 ≤ c.toNat ∧ c.toNat ≤ 0x10FFFF ∧ k = 2) := by
  dsimp only []
  have hor_lt : (c ||| 1#32).toNat < 2 ^ (32 - (BitVec.clz (c ||| 1#32)).toNat) :=
    BitVec.toNat_lt_two_pow_sub_clz
  have hor_or1 : (c ||| 1#32).toNat = if c.toNat % 2 = 1 then c.toNat else c.toNat + 1 := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat]
    have h1 : (1 % 2 ^ 32 : Nat) = 1 := rfl
    rw [h1]
    have hshift : (c.toNat / 2) * 2 = (c.toNat / 2) <<< 1 := by simp [Nat.shiftLeft_eq]
    have hor_add : ((c.toNat / 2) <<< 1) + 1 = ((c.toNat / 2) <<< 1) ||| 1 :=
      Nat.shiftLeft_add_eq_or_of_lt (by omega : 1 < 2 ^ 1) (c.toNat / 2)
    by_cases hodd : c.toNat % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hce : c.toNat = ((c.toNat / 2) <<< 1) ||| 1 := by omega
      rw [hce, Nat.or_assoc, Nat.or_self]
    · simp only [hodd, ↓reduceIte]
      have hce : c.toNat = (c.toNat / 2) <<< 1 := by omega
      have h1' : ((c.toNat / 2) <<< 1) ||| 1 = ((c.toNat / 2) <<< 1) + 1 := hor_add.symm
      rw [← hce] at h1'
      exact h1'
  have hor_pos : 1 ≤ (c ||| 1#32).toNat := by rw [hor_or1]; split <;> omega
  have hor_ge_c : c.toNat ≤ (c ||| 1#32).toNat := by rw [hor_or1]; split <;> omega
  have hor_lt_pow : ∀ b, 1 ≤ b → c.toNat < 2 ^ b → (c ||| 1#32).toNat < 2 ^ b := by
    intro b hb hlt
    have heven : 2 ∣ 2 ^ b := by
      cases b with
      | zero => omega
      | succ b' => exact ⟨2 ^ b', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hmod2 : (2 ^ b) % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
    rw [hor_or1]; split <;> omega
  have hclz_le : (BitVec.clz (c ||| 1#32)).toNat ≤ 31 := by
    have hne : (c ||| 1#32) ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; omega
    have hlt := (BitVec.clz_lt_iff_ne_zero (x := c ||| 1#32)).mpr hne
    have : (BitVec.clz (c ||| 1#32)).toNat < 32 := BitVec.lt_def.mp hlt
    omega
  have hlow : ∀ b, b < 32 → (c ||| 1#32).toNat < 2 ^ b → 32 - b ≤ (BitVec.clz (c ||| 1#32)).toNat := by
    intro b hb hlt
    have hpow_le : ∀ n, (BitVec.clz (c ||| 1#32)).toNat < 32 - n → 2 ^ n ≤ (c ||| 1#32).toNat := by
      intro n hn
      by_cases hge : 2 ^ n ≤ (c ||| 1#32).toNat
      · exact hge
      · exfalso
        have hxlt : (c ||| 1#32).toNat < 2 ^ n := by omega
        have hzero : ∀ i, n ≤ i → (c ||| 1#32).getLsbD i = false := by
          intro i hi
          change Nat.testBit (c ||| 1#32).toNat i = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by omega) hi))
        have haux : ∀ m, m < 32 → (∀ i, m < i → (c ||| 1#32).getLsbD i = false) →
            32 - 1 - m ≤ ((c ||| 1#32).clzAuxRec m).toNat := by
          intro m hm hgt
          induction m with
          | zero =>
            simp only [BitVec.clzAuxRec_zero]
            split <;> simp
          | succ m' ihm =>
            simp only [BitVec.clzAuxRec_succ]
            by_cases hbit : (c ||| 1#32).getLsbD (m' + 1) = true
            · simp [hbit]; omega
            · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
              have := ihm (by omega) (fun i hi => by
                by_cases heq : i = m' + 1
                · subst heq; cases h : (c ||| 1#32).getLsbD (m' + 1) <;> simp_all
                · exact hgt i (by omega))
              omega
        have hclz_eq : (BitVec.clz (c ||| 1#32)).toNat = ((c ||| 1#32).clzAuxRec 31).toNat := by
          simp [BitVec.clz]
        have hge' : 32 - n ≤ ((c ||| 1#32).clzAuxRec 31).toNat := by
          cases n with
          | zero => omega
          | succ n' =>
            have h31 : ∀ k, k < 32 → n' ≤ k →
                ((c ||| 1#32).clzAuxRec k).toNat = ((c ||| 1#32).clzAuxRec n').toNat := by
              intro k hk hnk
              induction k with
              | zero => rcases Nat.eq_zero_of_le_zero hnk with rfl; rfl
              | succ k' ihk =>
                by_cases heq : k' + 1 = n'
                · subst heq; rfl
                · simp only [BitVec.clzAuxRec_succ, hzero (k' + 1) (by omega),
                    Bool.false_eq_true, ↓reduceIte]
                  exact ihk (by omega) (by omega)
            rw [h31 31 (by omega) (by omega)]
            have := haux n' (by omega) (fun i hi => hzero i (by omega))
            omega
        omega
    by_cases hle : 32 - b ≤ (BitVec.clz (c ||| 1#32)).toNat
    · exact hle
    · have := hpow_le b (by omega); omega
  have hdiv4 : ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat =
      (BitVec.clz (c ||| 1#32)).toNat / 4 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    have : (BitVec.clz (c ||| 1#32)).toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
  rw [hdiv4]
  have hhi : ∀ b, 2 ^ b ≤ (c ||| 1#32).toNat → (BitVec.clz (c ||| 1#32)).toNat < 32 - b := by
    intro b hge
    by_cases hlt' : (BitVec.clz (c ||| 1#32)).toNat < 32 - b
    · exact hlt'
    · have hpow_le : 2 ^ (32 - (BitVec.clz (c ||| 1#32)).toNat) ≤ 2 ^ b :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  by_cases h1 : c.toNat < 0x10
  · left
    have hclz_ge := hlow 4 (by omega) (hor_lt_pow 4 (by omega) (by omega))
    exact ⟨h1, by omega⟩
  · right
    by_cases h2 : c.toNat < 0x100
    · left
      have hclz_ge := hlow 8 (by omega) (hor_lt_pow 8 (by omega) (by omega))
      have hclz_lt := hhi 4 (by omega)
      exact ⟨by omega, h2, by omega⟩
    · right
      by_cases h3 : c.toNat < 0x1000
      · left
        have hclz_ge := hlow 12 (by omega) (hor_lt_pow 12 (by omega) (by omega))
        have hclz_lt := hhi 8 (by omega)
        exact ⟨by omega, h3, by omega⟩
      · right
        by_cases h4 : c.toNat < 0x10000
        · left
          have hclz_ge := hlow 16 (by omega) (hor_lt_pow 16 (by omega) (by omega))
          have hclz_lt := hhi 12 (by omega)
          exact ⟨by omega, h4, by omega⟩
        · right
          by_cases h5 : c.toNat < 0x100000
          · left
            have hclz_ge := hlow 20 (by omega) (hor_lt_pow 20 (by omega) (by omega))
            have hclz_lt := hhi 16 (by omega)
            exact ⟨by omega, h5, by omega⟩
          · right
            have hclz_ge := hlow 24 (by omega) (hor_lt_pow 24 (by omega) (by omega))
            have hclz_lt := hhi 20 (by omega)
            exact ⟨by omega, hc, by omega⟩

/-- Exact 10-byte `\u{...}` hex buffer written at `[sp+4..sp+14)` and copied to `[x0..x0+10)`. -/
@[expose] def escapeDebugHexBuf (c : BitVec 32) : List (BitVec 8) :=
  let d5 := lowerHexDigit ((c.toNat / 0x100000) % 16)
  let d4 := lowerHexDigit ((c.toNat / 0x10000) % 16)
  let d3 := lowerHexDigit ((c.toNat / 0x1000) % 16)
  let d2 := lowerHexDigit ((c.toNat / 0x100) % 16)
  let d1 := lowerHexDigit ((c.toNat / 0x10) % 16)
  let d0 := lowerHexDigit (c.toNat % 16)
  let base : List (BitVec 8) := [0#8, 0#8, 0#8, d5, d4, d3, d2, d1, d0, 0x7d#8]
  let k := ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat
  ((base.set (k - 2) 0x5c#8).set (k - 1) 0x75#8).set k 0x7b#8

theorem escapeDebugHexBuf_length (c : BitVec 32) : (escapeDebugHexBuf c).length = 10 := by
  simp [escapeDebugHexBuf]

theorem escapeDebugHexBuf_slice_eq (c : BitVec 32) (hc : c.toNat ≤ 0x10FFFF) :
    let k := ((BitVec.clz (c ||| 1#32)).zeroExtend 64 >>> 2).toNat
    k - 2 ≤ 5 ∧
    ((escapeDebugHexBuf c).drop (k - 2)).take (10 - (k - 2)) = escapeDebugHexBytes c.toNat := by
  have hspec := clz32_or1_lsr2_spec c hc
  dsimp only [] at hspec ⊢
  rcases hspec with ⟨h1, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩ | ⟨h1, h2, hk⟩
  · refine ⟨by omega, ?_⟩
    simp only [escapeDebugHexBuf, hk, escapeDebugHexBytes]
    rw [formatLowerHexNat_lt16 h1]
    simp [Nat.mod_eq_of_lt h1]
  · refine ⟨by omega, ?_⟩
    simp only [escapeDebugHexBuf, hk, escapeDebugHexBytes]
    rw [formatLowerHexNat_ge16 (by omega), formatLowerHexNat_lt16 (by omega)]
    simp [Nat.mod_eq_of_lt (show c.toNat / 16 < 16 by omega)]
  · refine ⟨by omega, ?_⟩
    simp only [escapeDebugHexBuf, hk, escapeDebugHexBytes]
    rw [formatLowerHexNat_ge16 (by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 by omega),
      formatLowerHexNat_lt16 (show c.toNat / 16 / 16 < 16 by omega)]
    have hd2 : c.toNat / 16 / 16 = c.toNat / 0x100 % 16 := by omega
    simp [hd2]
  · refine ⟨by omega, ?_⟩
    simp only [escapeDebugHexBuf, hk, escapeDebugHexBytes]
    rw [formatLowerHexNat_ge16 (by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 / 16 by omega),
      formatLowerHexNat_lt16 (show c.toNat / 16 / 16 / 16 < 16 by omega)]
    have hd3 : c.toNat / 16 / 16 / 16 = c.toNat / 0x1000 % 16 := by omega
    have hd2 : c.toNat / 16 / 16 % 16 = c.toNat / 0x100 % 16 := by omega
    simp [hd3, hd2]
  · refine ⟨by omega, ?_⟩
    simp only [escapeDebugHexBuf, hk, escapeDebugHexBytes]
    rw [formatLowerHexNat_ge16 (by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 / 16 by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 / 16 / 16 by omega),
      formatLowerHexNat_lt16 (show c.toNat / 16 / 16 / 16 / 16 < 16 by omega)]
    have hd4 : c.toNat / 16 / 16 / 16 / 16 = c.toNat / 0x10000 % 16 := by omega
    have hd3 : c.toNat / 16 / 16 / 16 % 16 = c.toNat / 0x1000 % 16 := by omega
    have hd2 : c.toNat / 16 / 16 % 16 = c.toNat / 0x100 % 16 := by omega
    simp [hd4, hd3, hd2]
  · refine ⟨by omega, ?_⟩
    simp only [escapeDebugHexBuf, hk, escapeDebugHexBytes]
    rw [formatLowerHexNat_ge16 (by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 / 16 by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 / 16 / 16 by omega),
      formatLowerHexNat_ge16 (show 16 ≤ c.toNat / 16 / 16 / 16 / 16 by omega),
      formatLowerHexNat_lt16 (show c.toNat / 16 / 16 / 16 / 16 / 16 < 16 by omega)]
    have hd5 : c.toNat / 16 / 16 / 16 / 16 / 16 = c.toNat / 0x100000 % 16 := by omega
    have hd4 : c.toNat / 16 / 16 / 16 / 16 % 16 = c.toNat / 0x10000 % 16 := by omega
    have hd3 : c.toNat / 16 / 16 / 16 % 16 = c.toNat / 0x1000 % 16 := by omega
    have hd2 : c.toNat / 16 / 16 % 16 = c.toNat / 0x100 % 16 := by omega
    simp [hd5, hd4, hd3, hd2]

end VerifiedLibraries.RustStd.Pure

end
