/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.StrSearchPure

/-!
# Pure UTF-8 Character Counting Model (`VerifiedLibraries.RustStd.Proofs.Pure.DoCountCharsPure`)

ISA-free pure functional specification and SWAR/SIMD chunk algebra for
`core::str::count::do_count_chars(s: &str) -> usize`:
- `isUtf8LeadingByte b`: `(b &&& 0xC0#8) != 0x80#8` (equivalently signed `b ≥ -64`).
- `countUtf8Chars bs`: number of UTF-8 non-continuation bytes in `bs`.
- `swarLeadingWord`, `swarSumWords`, `swarHorizSum`: 64-bit SWAR byte-lane accumulation
  and horizontal sum lemmas (exact for up to 255 words, matching 192-word chunks).
- `sum2d`, `swarLeadingVec128`: 128-bit `2d` lane-sum algebra for NEON `LD4`/`LDP` loops.
- 8-byte pointer alignment and `< 2^63` masking identities.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

open Arm64 AtomSep.Pure

/-! ## 1. UTF-8 Leading Byte Predicate & List Character Count -/

/-- True iff `b` is a UTF-8 non-continuation byte (`(b &&& 0xC0) ≠ 0x80`),
    equivalently `(b : i8) ≥ -64`. Definitionally identical to `isUtf8LeadByte`. -/
abbrev isUtf8LeadingByte : BitVec 8 → Bool :=
  isUtf8LeadByte

private theorem forall_byte8 {p : BitVec 8 → Prop} [DecidablePred p]
    (h : (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo => decide (p (BitVec.ofNat 8 (16 * hi + lo))))) = true) :
    ∀ b : BitVec 8, p b := by
  intro b
  have hhi : b.toNat / 16 ∈ List.range 16 := List.mem_range.mpr (by have := b.isLt; omega)
  have hlo : b.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp h (b.toNat / 16) hhi
  have h2 := List.all_eq_true.mp h1 (b.toNat % 16) hlo
  have hp : p (BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16)) := of_decide_eq_true h2
  have heq : BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    rw [BitVec.toNat_ofNat]
    omega
  rwa [heq] at hp

theorem isUtf8LeadingByte_eq_not_slt (b : BitVec 8) :
    isUtf8LeadingByte b = !(b.slt (-64#8)) := by
  revert b
  exact forall_byte8 (by decide)

theorem isUtf8LeadingByte_iff_toInt (b : BitVec 8) :
    isUtf8LeadingByte b = true ↔ (-64 : Int) ≤ b.toInt := by
  revert b
  exact forall_byte8 (by decide)

theorem isUtf8LeadingByte_iff_toNat (b : BitVec 8) :
    isUtf8LeadingByte b = true ↔ b.toNat < 0x80 ∨ 0xC0 ≤ b.toNat := by
  revert b
  exact forall_byte8 (by decide)

theorem isUtf8LeadingByte_eq_bits (b : BitVec 8) :
    isUtf8LeadingByte b = (!b.getLsbD 7 || b.getLsbD 6) := by
  revert b
  exact forall_byte8 (by decide)

theorem isUtf8LeadingByte_eq_cmgt_bf (b : BitVec 8) :
    isUtf8LeadingByte b = BitVec.ult (0xbf#8 ^^^ 0x80#8) (b ^^^ 0x80#8) := by
  revert b
  exact forall_byte8 (by decide)

theorem isUtf8LeadingByte_eq_signExtend32_add41 (b : BitVec 8) :
    isUtf8LeadingByte b = decide ((0 : Int) < b.toInt + 65) := by
  revert b
  exact forall_byte8 (by decide)

@[simp] theorem countUtf8Chars_singleton (b : BitVec 8) :
    countUtf8Chars [b] = if isUtf8LeadingByte b then 1 else 0 := by
  rw [countUtf8Chars_cons, countUtf8Chars_nil, Nat.add_zero]

theorem countUtf8Chars_split (bs : List (BitVec 8)) (n : Nat) :
    countUtf8Chars bs = countUtf8Chars (bs.take n) + countUtf8Chars (bs.drop n) := by
  conv => lhs; rw [← List.take_append_drop n bs]
  exact countUtf8Chars_append _ _

theorem countUtf8Chars_readSlice_zero (bs : List (BitVec 8)) (off : Nat) :
    countUtf8Chars (readSlice bs off 0) = 0 := by
  simp [readSlice, countUtf8Chars_nil]

theorem countUtf8Chars_readSlice_add (bs : List (BitVec 8)) (off a b : Nat) :
    countUtf8Chars (readSlice bs off (a + b)) =
      countUtf8Chars (readSlice bs off a) + countUtf8Chars (readSlice bs (off + a) b) := by
  unfold readSlice
  rw [List.take_add, List.drop_drop, countUtf8Chars_append]

theorem readSlice_one_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    readSlice bs i 1 = [bs[i]'hi] := by
  unfold readSlice
  cases h : bs.drop i with
  | nil =>
    have := congrArg List.length h
    simp at this
    omega
  | cons x _ =>
    have hx : bs[i]? = some x := by
      simpa [h] using (List.getElem?_drop (xs := bs) (i := i) (j := 0)).symm
    rw [List.getElem?_eq_getElem hi] at hx
    cases hx
    rfl

theorem countUtf8Chars_readSlice_one {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    countUtf8Chars (readSlice bs i 1) = if isUtf8LeadingByte (bs[i]'hi) then 1 else 0 := by
  rw [readSlice_one_getElem hi, countUtf8Chars_singleton]

theorem countUtf8Chars_readSlice_succ {bs : List (BitVec 8)} {off n : Nat}
    (h : off + n < bs.length) :
    countUtf8Chars (readSlice bs off (n + 1)) =
      countUtf8Chars (readSlice bs off n) +
        if isUtf8LeadingByte (bs[off + n]'h) then 1 else 0 := by
  rw [countUtf8Chars_readSlice_add, countUtf8Chars_readSlice_one h]

theorem countUtf8Chars_take_succ {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    countUtf8Chars (bs.take (i + 1)) =
      countUtf8Chars (bs.take i) + if isUtf8LeadingByte (bs[i]'hi) then 1 else 0 := by
  have h1 : bs.take (i + 1) = readSlice bs 0 (i + 1) := by simp [readSlice]
  have h2 : bs.take i = readSlice bs 0 i := by simp [readSlice]
  rw [h1, h2, countUtf8Chars_readSlice_succ (by omega)]
  simp

theorem countUtf8Chars_drop_eq_readSlice {bs : List (BitVec 8)} {off : Nat} :
    countUtf8Chars (bs.drop off) = countUtf8Chars (readSlice bs off (bs.length - off)) := by
  unfold readSlice
  rw [List.take_of_length_le (by simp)]

theorem countUtf8Chars_split3 {bs : List (BitVec 8)} {p q : Nat} (hpq : p ≤ q) :
    countUtf8Chars bs =
      countUtf8Chars (bs.take p) +
      countUtf8Chars (readSlice bs p (q - p)) +
      countUtf8Chars (bs.drop q) := by
  rw [countUtf8Chars_split bs p]
  have hdrop : bs.drop p = readSlice bs p (q - p) ++ bs.drop q := by
    unfold readSlice
    have := (List.take_append_drop (q - p) (bs.drop p)).symm
    rw [List.drop_drop, show p + (q - p) = q by omega] at this
    exact this
  rw [hdrop, countUtf8Chars_append, Nat.add_assoc]

/-! ## 2. Byte-Lane Decomposition of 64-Bit Words -/

/-- Extract byte lane `j` (`0 ≤ j < 8`) of a 64-bit word as a `Nat < 256`. -/
@[expose] def byteLane64 (w : BitVec 64) (j : Nat) : Nat :=
  ((w >>> (8 * j)) &&& 0xff#64).toNat

theorem byteLane64_eq_div_mod (w : BitVec 64) (j : Nat) :
    byteLane64 w j = (w.toNat / 2 ^ (8 * j)) % 256 := by
  unfold byteLane64
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have hff : (0xff#64 : BitVec 64).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem byteLane64_lt_256 (w : BitVec 64) (j : Nat) : byteLane64 w j < 256 := by
  rw [byteLane64_eq_div_mod]
  exact Nat.mod_lt _ (by omega)

@[simp] theorem byteLane64_zero (j : Nat) : byteLane64 0#64 j = 0 := by
  rw [byteLane64_eq_div_mod]
  simp

/-- Sum of all 8 byte lanes of a 64-bit word. -/
@[expose] def byteLaneSum64 (w : BitVec 64) : Nat :=
  byteLane64 w 0 + byteLane64 w 1 + byteLane64 w 2 + byteLane64 w 3 +
  byteLane64 w 4 + byteLane64 w 5 + byteLane64 w 6 + byteLane64 w 7

theorem toNat_eq_sum_byteLane64 (w : BitVec 64) :
    w.toNat =
      byteLane64 w 0 +
      byteLane64 w 1 * 2 ^ 8 +
      byteLane64 w 2 * 2 ^ 16 +
      byteLane64 w 3 * 2 ^ 24 +
      byteLane64 w 4 * 2 ^ 32 +
      byteLane64 w 5 * 2 ^ 40 +
      byteLane64 w 6 * 2 ^ 48 +
      byteLane64 w 7 * 2 ^ 56 := by
  simp only [byteLane64_eq_div_mod]
  have hw := w.isLt
  omega

private theorem base256_digit (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h0 : d0 < 256) (h1 : d1 < 256) (h2 : d2 < 256) (h3 : d3 < 256)
    (h4 : d4 < 256) (h5 : d5 < 256) (h6 : d6 < 256) (h7 : d7 < 256)
    (j : Nat) (hj : j < 8) :
    ((d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 +
      d4 * 2 ^ 32 + d5 * 2 ^ 40 + d6 * 2 ^ 48 + d7 * 2 ^ 56) / 2 ^ (8 * j)) % 256 =
    match j with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3
    | 4 => d4 | 5 => d5 | 6 => d6 | _ => d7 := by
  match j with
  | 0 => change (_ / 1) % 256 = d0; omega
  | 1 => change (_ / 256) % 256 = d1; omega
  | 2 => change (_ / 65536) % 256 = d2; omega
  | 3 => change (_ / 16777216) % 256 = d3; omega
  | 4 => change (_ / 4294967296) % 256 = d4; omega
  | 5 => change (_ / 1099511627776) % 256 = d5; omega
  | 6 => change (_ / 281474976710656) % 256 = d6; omega
  | 7 => change (_ / 72057594037927936) % 256 = d7; omega
  | j + 8 => omega

theorem byteLane64_add_of_no_carry {a b : BitVec 64}
    (hnc : ∀ j < 8, byteLane64 a j + byteLane64 b j < 256) :
    ∀ j < 8, byteLane64 (a + b) j = byteLane64 a j + byteLane64 b j := by
  have ha := toNat_eq_sum_byteLane64 a
  have hb := toNat_eq_sum_byteLane64 b
  have h0 := hnc 0 (by omega)
  have h1 := hnc 1 (by omega)
  have h2 := hnc 2 (by omega)
  have h3 := hnc 3 (by omega)
  have h4 := hnc 4 (by omega)
  have h5 := hnc 5 (by omega)
  have h6 := hnc 6 (by omega)
  have h7 := hnc 7 (by omega)
  have hsum_eq : a.toNat + b.toNat =
      (byteLane64 a 0 + byteLane64 b 0) +
      (byteLane64 a 1 + byteLane64 b 1) * 2 ^ 8 +
      (byteLane64 a 2 + byteLane64 b 2) * 2 ^ 16 +
      (byteLane64 a 3 + byteLane64 b 3) * 2 ^ 24 +
      (byteLane64 a 4 + byteLane64 b 4) * 2 ^ 32 +
      (byteLane64 a 5 + byteLane64 b 5) * 2 ^ 40 +
      (byteLane64 a 6 + byteLane64 b 6) * 2 ^ 48 +
      (byteLane64 a 7 + byteLane64 b 7) * 2 ^ 56 := by
    rw [ha, hb]; omega
  have hsum_lt : a.toNat + b.toNat < 2 ^ 64 := by rw [hsum_eq]; omega
  have hab : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum_lt]
  intro j hj
  rw [byteLane64_eq_div_mod, hab, hsum_eq,
      base256_digit _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 j hj]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | j + 8 => omega

theorem byteLaneSum64_add_of_no_carry {a b : BitVec 64}
    (hnc : ∀ j < 8, byteLane64 a j + byteLane64 b j < 256) :
    byteLaneSum64 (a + b) = byteLaneSum64 a + byteLaneSum64 b := by
  have h := byteLane64_add_of_no_carry hnc
  unfold byteLaneSum64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  omega

/-! ## 3. SWAR 64-Bit UTF-8 Leading Byte Word Counter & Horizontal Sum -/

/-- Per-byte-lane UTF-8 leading-byte indicator (`0x01` or `0x00` in each of the 8 byte lanes). -/
@[expose] def swarLeadingWord (w : BitVec 64) : BitVec 64 :=
  (((~~~w) >>> 7) ||| (w >>> 6)) &&& 0x0101010101010101#64

/-- Horizontal byte-lane sum via even/odd masking and multiply-by-`0x0001000100010001` + `>>> 48`. -/
@[expose] def swarHorizSum (acc : BitVec 64) : BitVec 64 :=
  ((((acc >>> 8) &&& 0x00ff00ff00ff00ff#64) + (acc &&& 0x00ff00ff00ff00ff#64)) *
    0x0001000100010001#64) >>> 48

private theorem testBit_0101010101010101 (k : Nat) (hk : k < 64) :
    (0x0101010101010101#64 : BitVec 64).getLsbD k = decide (k % 8 = 0) := by
  revert k hk
  decide

theorem byteLane64_swarLeadingWord (w : BitVec 64) (j : Nat) (hj : j < 8) :
    byteLane64 (swarLeadingWord w) j =
      if isUtf8LeadingByte ((w >>> (8 * j)).truncate 8) then 1 else 0 := by
  unfold byteLane64 swarLeadingWord
  rw [isUtf8LeadingByte_eq_bits]
  let b : BitVec 8 := (w >>> (8 * j)).truncate 8
  change ((((((~~~w) >>> 7) ||| (w >>> 6)) &&& 0x0101010101010101#64) >>> (8 * j)) &&& 0xff#64).toNat =
      if (!b.getLsbD 7 || b.getLsbD 6) = true then 1 else 0
  have hbit : ((((((~~~w) >>> 7) ||| (w >>> 6)) &&& 0x0101010101010101#64) >>> (8 * j)) &&& 0xff#64) =
      (if (!b.getLsbD 7 || b.getLsbD 6) then 1#64 else 0#64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_not, b, BitVec.truncate, BitVec.getLsbD_setWidth]
    cases k with
    | zero =>
      have hlt8 : 8 * j < 64 := by omega
      have h7lt : 8 * j + 7 < 64 := by omega
      have h6lt : 8 * j + 6 < 64 := by omega
      have hmask : (0x0101010101010101#64 : BitVec 64).getLsbD (8 * j) = true := by
        rw [testBit_0101010101010101 (8 * j) hlt8]; simp
      have hff0 : (0xff#64 : BitVec 64).getLsbD 0 = true := by decide
      have h10 : (1#64 : BitVec 64).getLsbD 0 = true := by decide
      have h00 : (0#64 : BitVec 64).getLsbD 0 = false := by decide
      have h7_add : 7 + 8 * j = 8 * j + 7 := by omega
      have h6_add : 6 + 8 * j = 8 * j + 6 := by omega
      simp only [Nat.add_zero, h7_add, h6_add, hmask, hff0, h7lt,
        show (7 < 8) = true by decide, show (6 < 8) = true by decide,
        decide_true, Bool.true_and, Bool.and_true]
      cases w.getLsbD (8 * j + 7) <;> cases w.getLsbD (8 * j + 6) <;> simp
    | succ m =>
      have h1m : (1#64 : BitVec 64).getLsbD (m + 1) = false := by
        simp only [BitVec.getLsbD_ofNat, Bool.and_eq_false_iff]
        right
        exact Nat.testBit_lt_two_pow (by
          have hpow : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
      have h0m : (0#64 : BitVec 64).getLsbD (m + 1) = false := by simp
      have hrhs (c : Bool) :
          (if c = true then (1#64 : BitVec 64) else 0#64).getLsbD (m + 1) = false := by
        cases c <;> simp [h1m, h0m]
      rw [hrhs]
      by_cases hm : m + 1 < 8
      · have hlt : 8 * j + (m + 1) < 64 := by omega
        have hmask : (0x0101010101010101#64 : BitVec 64).getLsbD (8 * j + (m + 1)) = false := by
          rw [testBit_0101010101010101 _ hlt]
          have hmod : (8 * j + (m + 1)) % 8 = m + 1 := by omega
          simp [hmod]
        rw [hmask]
        simp
      · have hff : (0xff#64 : BitVec 64).getLsbD (m + 1) = false := by
          simp only [BitVec.getLsbD_ofNat, Bool.and_eq_false_iff]
          right
          exact Nat.testBit_lt_two_pow (by
            have hpow : 2 ^ 8 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega)
        simp [hff]
  rw [hbit]
  split <;> rfl

private theorem extractLsb8_eq_truncate_ushr (w : BitVec 64) (s : Nat) :
    BitVec.extractLsb' s 8 w = (w >>> s).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.truncate, hk]

theorem truncate8_ushr_word64OfBytesLE {bs : List (BitVec 8)} {off j : Nat}
    (hbnd : off + 8 ≤ bs.length) (hj : j < 8) :
    ((word64OfBytesLE bs off) >>> (8 * j)).truncate 8 = bs[off + j]'(by omega) := by
  have hle : leBytes64 (word64OfBytesLE bs off) = readSlice bs off 8 := by
    rw [leBytes64_word64OfBytesLE hbnd]; rfl
  have hget : (leBytes64 (word64OfBytesLE bs off))[j]? = some (bs[off + j]'(by omega)) := by
    rw [hle, List.getElem?_eq_getElem (by simp [readSlice]; omega)]
    simp [readSlice, List.getElem_take, List.getElem_drop]
  have hlane : (leBytes64 (word64OfBytesLE bs off))[j]? =
      some (((word64OfBytesLE bs off) >>> (8 * j)).truncate 8) := by
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [leBytes64, extractLsb8_eq_truncate_ushr]
  rw [hlane] at hget
  exact Option.some.inj hget

theorem byteLane64_swarLeadingWord_word64 {bs : List (BitVec 8)} {off j : Nat}
    (hbnd : off + 8 ≤ bs.length) (hj : j < 8) :
    byteLane64 (swarLeadingWord (word64OfBytesLE bs off)) j =
      if isUtf8LeadingByte (bs[off + j]'(by omega)) then 1 else 0 := by
  rw [byteLane64_swarLeadingWord _ j hj, truncate8_ushr_word64OfBytesLE hbnd hj]

theorem countUtf8Chars_readSlice_8 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    countUtf8Chars (readSlice bs off 8) =
      byteLaneSum64 (swarLeadingWord (word64OfBytesLE bs off)) := by
  unfold byteLaneSum64
  rw [byteLane64_swarLeadingWord_word64 hbnd (by omega),
      byteLane64_swarLeadingWord_word64 hbnd (by omega),
      byteLane64_swarLeadingWord_word64 hbnd (by omega),
      byteLane64_swarLeadingWord_word64 hbnd (by omega),
      byteLane64_swarLeadingWord_word64 hbnd (by omega),
      byteLane64_swarLeadingWord_word64 hbnd (by omega),
      byteLane64_swarLeadingWord_word64 hbnd (by omega),
      byteLane64_swarLeadingWord_word64 hbnd (by omega)]
  have hslice : readSlice bs off 8 =
      [bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega),
       bs[off + 3]'(by omega), bs[off + 4]'(by omega), bs[off + 5]'(by omega),
       bs[off + 6]'(by omega), bs[off + 7]'(by omega)] := by
    apply List.ext_getElem
    · simp [readSlice]; omega
    · intro i h1 h2
      have hi : i < 8 := by simp at h2; exact h2
      simp only [readSlice, List.getElem_take, List.getElem_drop]
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
      | i + 8 => omega
  rw [hslice]
  simp only [countUtf8Chars_cons, countUtf8Chars_nil, Nat.add_zero, isUtf8LeadingByte]
  omega

private theorem testBit_00ff00ff00ff00ff (k : Nat) (hk : k < 64) :
    (0x00ff00ff00ff00ff#64 : BitVec 64).getLsbD k = decide ((k / 8) % 2 = 0) := by
  revert k hk
  decide

private theorem and_00ff00ff00ff00ff_toNat (x : BitVec 64) :
    (x &&& 0x00ff00ff00ff00ff#64).toNat =
      byteLane64 x 0 + byteLane64 x 2 * 2 ^ 16 +
      byteLane64 x 4 * 2 ^ 32 + byteLane64 x 6 * 2 ^ 48 := by
  have h0 := byteLane64_lt_256 x 0
  have h1 := byteLane64_lt_256 x 1
  have h2 := byteLane64_lt_256 x 2
  have h3 := byteLane64_lt_256 x 3
  have h4 := byteLane64_lt_256 x 4
  have h5 := byteLane64_lt_256 x 5
  have h6 := byteLane64_lt_256 x 6
  have h7 := byteLane64_lt_256 x 7
  have hsum := toNat_eq_sum_byteLane64 x
  have heq : (x &&& 0x00ff00ff00ff00ff#64) =
      BitVec.ofNat 64 (byteLane64 x 0 + byteLane64 x 2 * 2 ^ 16 +
        byteLane64 x 4 * 2 ^ 32 + byteLane64 x 6 * 2 ^ 48) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, testBit_00ff00ff00ff00ff k hk]
    simp only [BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
    have htb : x.getLsbD k = x.toNat.testBit k := by simp [BitVec.getLsbD]
    rw [htb, hsum]
    have hbyte : ∀ (n b : Nat), b < 64 →
        n.testBit b = ((n / 2 ^ (8 * (b / 8))) % 256).testBit (b % 8) := by
      intro n b _
      rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow]
      have hlt : b % 8 < 8 := Nat.mod_lt _ (by omega)
      simp only [hlt, decide_true, Bool.true_and]
      rw [Nat.testBit_div_two_pow]
      congr 1; omega
    rw [hbyte _ k hk, hbyte _ k hk]
    have hzero : (0 : Nat) < 256 := by omega
    have hrhs_eq :
        byteLane64 x 0 + byteLane64 x 2 * 2 ^ 16 +
        byteLane64 x 4 * 2 ^ 32 + byteLane64 x 6 * 2 ^ 48 =
        byteLane64 x 0 + 0 * 2 ^ 8 + byteLane64 x 2 * 2 ^ 16 + 0 * 2 ^ 24 +
        byteLane64 x 4 * 2 ^ 32 + 0 * 2 ^ 40 + byteLane64 x 6 * 2 ^ 48 + 0 * 2 ^ 56 := by omega
    have hq_lt : k / 8 < 8 := by omega
    generalize k / 8 = q at hq_lt ⊢
    rw [hrhs_eq,
        base256_digit _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 q hq_lt,
        base256_digit _ _ _ _ _ _ _ _ h0 hzero h2 hzero h4 hzero h6 hzero q hq_lt]
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨
        q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem mul_0001000100010001_div48 (p0 p1 p2 p3 : Nat)
    (hp0 : p0 < 512) (hp1 : p1 < 512) (hp2 : p2 < 512) (hp3 : p3 < 512) :
    ((p0 + p1 * 65536 + p2 * 4294967296 + p3 * 281474976710656) *
      (1 + 65536 + 4294967296 + 281474976710656) % 18446744073709551616) /
      281474976710656 = p0 + p1 + p2 + p3 := by
  have hprod :
      (p0 + p1 * 65536 + p2 * 4294967296 + p3 * 281474976710656) *
        (1 + 65536 + 4294967296 + 281474976710656) =
      (p0 + (p0 + p1) * 65536 + (p0 + p1 + p2) * 4294967296 +
        (p0 + p1 + p2 + p3) * 281474976710656) +
      ((p1 + p2 + p3) + (p2 + p3) * 65536 + p3 * 4294967296) * 18446744073709551616 := by
    omega
  rw [hprod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hlo : p0 + (p0 + p1) * 65536 + (p0 + p1 + p2) * 4294967296 < 281474976710656 := by omega
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem swar_horiz_nat_eq (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (hc0 : c0 < 256) (hc1 : c1 < 256) (hc2 : c2 < 256) (hc3 : c3 < 256)
    (hc4 : c4 < 256) (hc5 : c5 < 256) (hc6 : c6 < 256) (hc7 : c7 < 256) :
    (((c1 + c3 * 2 ^ 16 + c5 * 2 ^ 32 + c7 * 2 ^ 48 +
       (c0 + c2 * 2 ^ 16 + c4 * 2 ^ 32 + c6 * 2 ^ 48)) % 2 ^ 64 *
       (1 + 65536 + 4294967296 + 281474976710656)) % 2 ^ 64) / 2 ^ 48 =
    (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) % 2 ^ 64 := by
  have h2p16 : (2 : Nat) ^ 16 = 65536 := rfl
  have h2p32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have h2p48 : (2 : Nat) ^ 48 = 281474976710656 := rfl
  have h2p64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [h2p16, h2p32, h2p48, h2p64]
  have hadd_lt :
      (c1 + c3 * 65536 + c5 * 4294967296 + c7 * 281474976710656) +
      (c0 + c2 * 65536 + c4 * 4294967296 + c6 * 281474976710656) <
      18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt hadd_lt]
  have hadd_eq :
      (c1 + c3 * 65536 + c5 * 4294967296 + c7 * 281474976710656) +
      (c0 + c2 * 65536 + c4 * 4294967296 + c6 * 281474976710656) =
      (c0 + c1) + (c2 + c3) * 65536 + (c4 + c5) * 4294967296 +
      (c6 + c7) * 281474976710656 := by omega
  rw [hadd_eq,
      mul_0001000100010001_div48 (c0 + c1) (c2 + c3) (c4 + c5) (c6 + c7)
        (by omega) (by omega) (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unconditional horizontal byte-lane sum identity for `swarHorizSum`. -/
theorem swarHorizSum_eq_byteLaneSum64 (acc : BitVec 64) :
    swarHorizSum acc = BitVec.ofNat 64 (byteLaneSum64 acc) := by
  unfold swarHorizSum byteLaneSum64
  have heven := and_00ff00ff00ff00ff_toNat acc
  have hodd := and_00ff00ff00ff00ff_toNat (acc >>> 8)
  have hshr_lane : ∀ j < 7, byteLane64 (acc >>> 8) j = byteLane64 acc (j + 1) := by
    intro j hj
    rw [byteLane64_eq_div_mod, byteLane64_eq_div_mod, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 8 + 8 * j = 8 * (j + 1) by omega]
  rw [hshr_lane 0 (by omega), hshr_lane 2 (by omega),
      hshr_lane 4 (by omega), hshr_lane 6 (by omega)] at hodd
  apply BitVec.eq_of_toNat_eq
  have hmulc : (0x0001000100010001#64 : BitVec 64).toNat =
      1 + 65536 + 4294967296 + 281474976710656 := rfl
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_mul, BitVec.toNat_add, heven, hodd, hmulc, BitVec.toNat_ofNat]
  exact swar_horiz_nat_eq
    (byteLane64 acc 0) (byteLane64 acc 1) (byteLane64 acc 2) (byteLane64 acc 3)
    (byteLane64 acc 4) (byteLane64 acc 5) (byteLane64 acc 6) (byteLane64 acc 7)
    (byteLane64_lt_256 acc 0) (byteLane64_lt_256 acc 1)
    (byteLane64_lt_256 acc 2) (byteLane64_lt_256 acc 3)
    (byteLane64_lt_256 acc 4) (byteLane64_lt_256 acc 5)
    (byteLane64_lt_256 acc 6) (byteLane64_lt_256 acc 7)

/-- Sum of `swarLeadingWord` over `n` consecutive 8-byte words starting at `off`. -/
@[expose] def swarSumWords (bs : List (BitVec 8)) (off : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => swarSumWords bs off n + swarLeadingWord (word64OfBytesLE bs (off + 8 * n))

@[simp] theorem swarSumWords_zero (bs : List (BitVec 8)) (off : Nat) :
    swarSumWords bs off 0 = 0#64 := rfl

theorem swarSumWords_succ (bs : List (BitVec 8)) (off n : Nat) :
    swarSumWords bs off (n + 1) =
      swarSumWords bs off n + swarLeadingWord (word64OfBytesLE bs (off + 8 * n)) := rfl

theorem swarSumWords_add (bs : List (BitVec 8)) (off a b : Nat) :
    swarSumWords bs off (a + b) =
      swarSumWords bs off a + swarSumWords bs (off + 8 * a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, swarSumWords_succ, ih, swarSumWords_succ, BitVec.add_assoc,
        show off + 8 * (a + b) = off + 8 * a + 8 * b by omega]

theorem swarSumWords_byteLane64_le (bs : List (BitVec 8)) (off : Nat) :
    ∀ (n : Nat), n ≤ 255 → off + 8 * n ≤ bs.length →
      ∀ j < 8, byteLane64 (swarSumWords bs off n) j ≤ n
  | 0, _, _, _, _ => by simp
  | n + 1, hn, hbnd, j, hj => by
    have ih := swarSumWords_byteLane64_le bs off n (by omega) (by omega)
    have hnc : ∀ k < 8,
        byteLane64 (swarSumWords bs off n) k +
        byteLane64 (swarLeadingWord (word64OfBytesLE bs (off + 8 * n))) k < 256 := by
      intro k hk
      have h1 := ih k hk
      have h2 : byteLane64 (swarLeadingWord (word64OfBytesLE bs (off + 8 * n))) k ≤ 1 := by
        rw [byteLane64_swarLeadingWord_word64 (by omega) hk]
        split <;> omega
      omega
    rw [swarSumWords_succ, byteLane64_add_of_no_carry hnc j hj]
    have h1 := ih j hj
    have h2 : byteLane64 (swarLeadingWord (word64OfBytesLE bs (off + 8 * n))) j ≤ 1 := by
      rw [byteLane64_swarLeadingWord_word64 (by omega) hj]
      split <;> omega
    omega

theorem byteLaneSum64_swarSumWords (bs : List (BitVec 8)) (off : Nat) :
    ∀ (n : Nat), n ≤ 255 → off + 8 * n ≤ bs.length →
      byteLaneSum64 (swarSumWords bs off n) = countUtf8Chars (readSlice bs off (8 * n))
  | 0, _, _ => by simp [byteLaneSum64, readSlice, countUtf8Chars_nil]
  | n + 1, hn, hbnd => by
    have ih := byteLaneSum64_swarSumWords bs off n (by omega) (by omega)
    have hle := swarSumWords_byteLane64_le bs off n (by omega) (by omega)
    have hnc : ∀ k < 8,
        byteLane64 (swarSumWords bs off n) k +
        byteLane64 (swarLeadingWord (word64OfBytesLE bs (off + 8 * n))) k < 256 := by
      intro k hk
      have h1 := hle k hk
      have h2 : byteLane64 (swarLeadingWord (word64OfBytesLE bs (off + 8 * n))) k ≤ 1 := by
        rw [byteLane64_swarLeadingWord_word64 (by omega) hk]
        split <;> omega
      omega
    rw [swarSumWords_succ, byteLaneSum64_add_of_no_carry hnc, ih,
        show 8 * (n + 1) = 8 * n + 8 by omega, countUtf8Chars_readSlice_add,
        countUtf8Chars_readSlice_8 (by omega)]

/-- Master SWAR chunk correctness theorem: for any `n ≤ 255` consecutive 8-byte words,
    `swarHorizSum (swarSumWords bs off n)` equals `countUtf8Chars (readSlice bs off (8 * n))`. -/
theorem swarHorizSum_swarSumWords {bs : List (BitVec 8)} {off n : Nat}
    (hn : n ≤ 255) (hbnd : off + 8 * n ≤ bs.length) :
    swarHorizSum (swarSumWords bs off n) =
      BitVec.ofNat 64 (countUtf8Chars (readSlice bs off (8 * n))) := by
  rw [swarHorizSum_eq_byteLaneSum64, byteLaneSum64_swarSumWords bs off n hn hbnd]

theorem swarSumWords_1 (bs : List (BitVec 8)) (off : Nat) :
    swarSumWords bs off 1 = swarLeadingWord (word64OfBytesLE bs off) := by
  simp [swarSumWords]

theorem swarSumWords_2 (bs : List (BitVec 8)) (off : Nat) :
    swarSumWords bs off 2 =
      swarLeadingWord (word64OfBytesLE bs off) +
      swarLeadingWord (word64OfBytesLE bs (off + 8)) := by
  simp [swarSumWords]

theorem swarSumWords_3 (bs : List (BitVec 8)) (off : Nat) :
    swarSumWords bs off 3 =
      swarLeadingWord (word64OfBytesLE bs off) +
      swarLeadingWord (word64OfBytesLE bs (off + 8)) +
      swarLeadingWord (word64OfBytesLE bs (off + 16)) := by
  simp [swarSumWords]

/-! ## 4. 128-Bit NEON `2d` Lane-Sum Algebra -/

/-- Sum of the two 64-bit lanes of a 128-bit vector (`addp d, v.2d` + `fmov x, d`). -/
@[expose] def sum2d (v : BitVec 128) : BitVec 64 :=
  lane64 v 0 + lane64 v 1

@[simp] theorem sum2d_zero : sum2d 0#128 = 0#64 := by
  unfold sum2d
  simp [lane64]

theorem sum2d_simdAdd64 (u v : BitVec 128) :
    sum2d (simdAdd64 u v) = sum2d u + sum2d v := by
  unfold sum2d
  simp only [lane64_simdAdd64 u v (by omega : 0 < 2), lane64_simdAdd64 u v (by omega : 1 < 2)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add]
  omega

/-- 128-bit `2d` SWAR UTF-8 leading-byte indicator (`((~v >>> 7) | (v >>> 6)) & 0x01..01`). -/
@[expose] def swarLeadingVec128 (v : BitVec 128) : BitVec 128 :=
  (simdUshr64 (~~~v) 7 ||| simdUshr64 v 6) &&& 0x01010101010101010101010101010101#128

theorem lane64_swarLeadingVec128 (v : BitVec 128) (k : Nat) (hk : k < 2) :
    lane64 (swarLeadingVec128 v) k = swarLeadingWord (lane64 v k) := by
  unfold swarLeadingVec128 swarLeadingWord
  have hconst : lane64 (0x01010101010101010101010101010101#128 : BitVec 128) k =
      0x0101010101010101#64 := by
    match k with
    | 0 => decide
    | 1 => decide
    | k + 2 => omega
  have hnot : lane64 (~~~v) k = ~~~(lane64 v k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hk, hi]
  have hor : ∀ a b : BitVec 128, lane64 (a ||| b) k = lane64 a k ||| lane64 b k := by
    intro a b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [lane64_and, hor, lane64_simdUshr64 (~~~v) 7 hk, lane64_simdUshr64 v 6 hk, hnot, hconst]

theorem sum2d_swarLeadingVec128 (v : BitVec 128) :
    sum2d (swarLeadingVec128 v) =
      swarLeadingWord (lane64 v 0) + swarLeadingWord (lane64 v 1) := by
  unfold sum2d
  rw [lane64_swarLeadingVec128 v 0 (by omega), lane64_swarLeadingVec128 v 1 (by omega)]

theorem swarSumWords_4_eq_sum2d (bs : List (BitVec 8)) (off : Nat) :
    swarSumWords bs off 4 =
      sum2d (swarLeadingVec128 (word128OfBytesLE bs off)) +
      sum2d (swarLeadingVec128 (word128OfBytesLE bs (off + 16))) := by
  rw [sum2d_swarLeadingVec128, sum2d_swarLeadingVec128,
      lane64_word128OfBytesLE bs off (by omega : 0 < 2),
      lane64_word128OfBytesLE bs off (by omega : 1 < 2),
      lane64_word128OfBytesLE bs (off + 16) (by omega : 0 < 2),
      lane64_word128OfBytesLE bs (off + 16) (by omega : 1 < 2)]
  simp only [swarSumWords, BitVec.zero_add, Nat.mul_zero, Nat.add_zero,
    show 8 * 1 = 8 by rfl, show 8 * 2 = 16 by rfl, show 8 * 3 = 24 by rfl,
    show off + 16 + 8 = off + 24 by omega, BitVec.add_assoc]

theorem swarSumWords_8_eq_words (bs : List (BitVec 8)) (off : Nat) :
    swarSumWords bs off 8 =
      swarLeadingWord (word64OfBytesLE bs off) +
      swarLeadingWord (word64OfBytesLE bs (off + 8)) +
      swarLeadingWord (word64OfBytesLE bs (off + 16)) +
      swarLeadingWord (word64OfBytesLE bs (off + 24)) +
      swarLeadingWord (word64OfBytesLE bs (off + 32)) +
      swarLeadingWord (word64OfBytesLE bs (off + 40)) +
      swarLeadingWord (word64OfBytesLE bs (off + 48)) +
      swarLeadingWord (word64OfBytesLE bs (off + 56)) := by
  simp [swarSumWords]

/-! ## 5. 8-Byte Pointer Alignment & `< 2^63` Masking Identities -/

private theorem testBit_mul8_div8 (n i : Nat) :
    ((n / 8) * 8).testBit i = if 3 ≤ i then n.testBit i else false := by
  have h8 : (n / 8) * 8 = 2 ^ 3 * (n / 2 ^ 3) := by omega
  rw [h8, Nat.testBit_two_pow_mul]
  by_cases hge : 3 ≤ i
  · have hdiv : (n / 2 ^ 3).testBit (i - 3) = n.testBit (i - 3 + 3) :=
      Nat.testBit_div_two_pow n (i - 3)
    simp [hge, hdiv, show i - 3 + 3 = i by omega]
  · simp [hge]

private theorem testBit_fffffffffffffff8 (i : Nat) (hi : i < 64) :
    (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = decide (3 ≤ i) := by
  revert i hi; decide

private theorem testBit_7ffffffffffffff8 (i : Nat) (hi : i < 64) :
    (0x7ffffffffffffff8#64 : BitVec 64).getLsbD i = decide (3 ≤ i ∧ i < 63) := by
  revert i hi; decide

theorem alignUp8_sub_self (ptr : BitVec 64) :
    (((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr).toNat = (8 - ptr.toNat % 8) % 8 := by
  have hand_div : ∀ x : BitVec 64, (x &&& 0xfffffffffffffff8#64).toNat = (x.toNat / 8) * 8 := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 64
    · have htb : (x &&& 0xfffffffffffffff8#64).toNat.testBit i =
          (x &&& 0xfffffffffffffff8#64).getLsbD i := by simp [BitVec.getLsbD]
      rw [htb, BitVec.getLsbD_and, testBit_fffffffffffffff8 i hi, testBit_mul8_div8]
      by_cases h3 : 3 ≤ i <;> simp [h3, BitVec.getLsbD]
    · have h1 : (x &&& 0xfffffffffffffff8#64).toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le (x &&& 0xfffffffffffffff8#64).isLt
          (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : (x.toNat / 8) * 8 < 2 ^ i :=
        Nat.lt_of_lt_of_le (show (x.toNat / 8) * 8 < 2 ^ 64 by have := x.isLt; omega)
          (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  rw [BitVec.toNat_sub, hand_div, BitVec.toNat_add]
  have hp := ptr.isLt
  have h7 : (7#64 : BitVec 64).toNat = 7 := by decide
  rw [h7]
  by_cases hwrap : ptr.toNat + 7 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hwrap]
    omega
  · have hmod : (ptr.toNat + 7) % 2 ^ 64 = ptr.toNat + 7 - 2 ^ 64 := by omega
    rw [hmod]
    omega

theorem alignUp8_sub_self_le7 (ptr : BitVec 64) :
    (((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr).toNat ≤ 7 := by
  rw [alignUp8_sub_self]
  omega

theorem alignUp8_eq_add (ptr : BitVec 64) :
    ((ptr + 7#64) &&& 0xfffffffffffffff8#64) =
      ptr + BitVec.ofNat 64 ((8 - ptr.toNat % 8) % 8) := by
  have h := alignUp8_sub_self ptr
  have hbv : ((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr =
      BitVec.ofNat 64 ((8 - ptr.toNat % 8) % 8) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : (8 - ptr.toNat % 8) % 8 < 2 ^ 64 := by omega
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hadd : ptr + (((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr) =
      ((ptr + 7#64) &&& 0xfffffffffffffff8#64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have := ptr.isLt
    have := ((ptr + 7#64) &&& 0xfffffffffffffff8#64).isLt
    omega
  rw [← hbv, hadd]

theorem and_7ffffffffffffff8_of_lt_2p63 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x &&& 0x7ffffffffffffff8#64).toNat = 8 * (x.toNat / 8) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have htb : (x &&& 0x7ffffffffffffff8#64).toNat.testBit i =
        (x &&& 0x7ffffffffffffff8#64).getLsbD i := by simp [BitVec.getLsbD]
    rw [htb, BitVec.getLsbD_and, testBit_7ffffffffffffff8 i hi,
        show 8 * (x.toNat / 8) = (x.toNat / 8) * 8 by omega, testBit_mul8_div8]
    by_cases h63 : i = 63
    · subst h63
      have hx63 : x.toNat.testBit 63 = false := Nat.testBit_lt_two_pow hx
      simp [hx63]
    · by_cases h3 : 3 ≤ i <;> simp [h3, show i < 63 by omega, BitVec.getLsbD]
  · have h1 : (x &&& 0x7ffffffffffffff8#64).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (x &&& 0x7ffffffffffffff8#64).isLt
        (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 8 * (x.toNat / 8) < 2 ^ i :=
      Nat.lt_of_lt_of_le (show 8 * (x.toNat / 8) < 2 ^ 64 by omega)
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem bv64_and_not7_of_lt_16 {x : BitVec 64} (hlo : 8 ≤ x.toNat) (hhi : x.toNat < 16) :
    x &&& 0xfffffffffffffff8#64 = 8#64 := by
  have hx : x = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hx]
  have hcases : x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

end VerifiedLibraries.RustStd.Pure
