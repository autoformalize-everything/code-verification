/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Decimal ASCII Formatting Model for LLVM `libc++` `std::to_string`

ISA-free pure functional specification of base-10 ASCII integer formatting matching LLVM
`22.1.8` `libc++` (`std::__1::__itoa::__base_10_u32`, `std::__1::to_string(int)`, and
`std::__1::to_string(unsigned long)`):
- Canonical encoders: `decimalBytesPos`, `decimalBytesNat`, `decimalBytesInt32`.
- Two-digit lookup-table model: `twoDigitBytes`, `twoDigitU16`, `tenDigitBytes`, and
  `digitsBase10Table` (`200` bytes).
- Exact length bounds (`1..10` for `uint32_t`, `1..11` for `int32_t`, `1..20` for `uint64_t`),
  NUL-freedom (`0#8 ∉ ...`), digit-count decomposition lemmas, and exact BitVec magic-division
  identities used by AArch64 constant-divisor lowering.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. Canonical Base-10 ASCII Encoders -/

/-- Auxiliary base-10 ASCII digit encoder for positive `n` (falls back to `'0'` if `n = 0`). -/
@[expose] def decimalBytesPos (n : Nat) : List (BitVec 8) :=
  if _ : n < 10 then
    [BitVec.ofNat 8 (0x30 + n)]
  else
    decimalBytesPos (n / 10) ++ [BitVec.ofNat 8 (0x30 + n % 10)]
termination_by n

/-- Canonical unsigned base-10 ASCII representation of `n : Nat` (matching `std::to_string`). -/
@[expose] def decimalBytesNat (n : Nat) : List (BitVec 8) :=
  if n = 0 then [0x30#8] else decimalBytesPos n

/-- Canonical signed base-10 ASCII representation of a 32-bit two's-complement integer
    (matching `std::to_string(int)`). -/
@[expose] def decimalBytesInt32 (x : BitVec 32) : List (BitVec 8) :=
  if x.toInt < 0 then
    0x2d#8 :: decimalBytesNat x.toInt.natAbs
  else
    decimalBytesNat x.toNat

/-- Two ASCII decimal digits `[d1, d0]` for `n < 100`. -/
@[expose] def twoDigitBytes (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (0x30 + n / 10), BitVec.ofNat 8 (0x30 + n % 10)]

/-- Little-endian 16-bit packed representation of `twoDigitBytes n`. -/
@[expose] def twoDigitU16 (n : Nat) : BitVec 16 :=
  BitVec.ofNat 16 ((0x30 + n / 10) + 256 * (0x30 + n % 10))

/-- Fixed-width 10-digit zero-padded base-10 ASCII representation of `n < 10^10`. -/
@[expose] def tenDigitBytes (n : Nat) : List (BitVec 8) :=
  twoDigitBytes (n / 100000000) ++
  twoDigitBytes ((n % 100000000) / 1000000) ++
  twoDigitBytes (((n % 100000000) % 1000000) / 10000) ++
  twoDigitBytes ((((n % 100000000) % 1000000) % 10000) / 100) ++
  twoDigitBytes ((((n % 100000000) % 1000000) % 10000) % 100)

/-- 200-byte lookup table matching LLVM `libc++` `std::__1::__itoa::__digits_base_10`. -/
@[expose] def digitsBase10Table : List (BitVec 8) :=
  (List.range 100).flatMap twoDigitBytes

/-! ## 2. Basic Structural, Length, and NUL-Freedom Lemmas -/

theorem twoDigitBytes_length (n : Nat) : (twoDigitBytes n).length = 2 := rfl

theorem tenDigitBytes_length (n : Nat) : (tenDigitBytes n).length = 10 := by
  simp [tenDigitBytes, twoDigitBytes]

theorem leBytes16_twoDigitU16 (i : Nat) (hi : i < 100) :
    AsmCore.leBytes16 (twoDigitU16 i) = twoDigitBytes i := by
  revert i hi; decide

theorem digitsBase10Table_length : digitsBase10Table.length = 200 := by
  unfold digitsBase10Table
  have h : ∀ l : List Nat, (l.flatMap twoDigitBytes).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [twoDigitBytes, ih]; omega
  rw [h, List.length_range]

theorem digitsBase10Table_slice (i : Nat) (hi : i < 100) :
    (digitsBase10Table.drop (2 * i)).take 2 = twoDigitBytes i := by
  revert i hi; decide

theorem decimalBytesPos_eq_1 {n : Nat} (h : n < 10) :
    decimalBytesPos n = [BitVec.ofNat 8 (0x30 + n)] := by
  unfold decimalBytesPos; simp [h]

theorem decimalBytesPos_div10 {n : Nat} (h : 10 ≤ n) :
    decimalBytesPos n = decimalBytesPos (n / 10) ++ [BitVec.ofNat 8 (0x30 + n % 10)] := by
  rw [decimalBytesPos]; simp [show ¬ n < 10 by omega]

theorem decimalBytesPos_div100 {n : Nat} (h : 100 ≤ n) :
    decimalBytesPos n = decimalBytesPos (n / 100) ++ twoDigitBytes (n % 100) := by
  rw [decimalBytesPos_div10 (by omega), decimalBytesPos_div10 (by omega), List.append_assoc]
  unfold twoDigitBytes
  rw [show n / 10 / 10 = n / 100 by omega, show n / 10 % 10 = n % 100 / 10 by omega,
      show n % 10 = n % 100 % 10 by omega]
  rfl

theorem decimalBytesPos_two {n : Nat} (h1 : 10 ≤ n) (h2 : n < 100) :
    decimalBytesPos n = twoDigitBytes n := by
  rw [decimalBytesPos_div10 h1, decimalBytesPos_eq_1 (by omega)]; rfl

theorem decimalBytesNat_pos_eq {n : Nat} (h : 0 < n) :
    decimalBytesNat n = decimalBytesPos n := by
  unfold decimalBytesNat; simp [show n ≠ 0 by omega]

theorem decimalBytesNat_lt_10 {n : Nat} (h : n < 10) :
    decimalBytesNat n = [BitVec.ofNat 8 (0x30 + n)] := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_eq_1 h]

theorem decimalBytesNat_length_ge_one (n : Nat) : 1 ≤ (decimalBytesNat n).length := by
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [decimalBytesNat_pos_eq (by omega)]; unfold decimalBytesPos; split <;> simp

theorem decimalBytesPos_length_le_pow :
    ∀ k m, m < 10 ^ k → 1 ≤ k → (decimalBytesPos m).length ≤ k
  | 0, _, _, hk => by omega
  | k + 1, m, hm, _ => by
    unfold decimalBytesPos
    split
    · simp
    · simp only [List.length_append, List.length_singleton]
      have hdiv : m / 10 < 10 ^ k := by
        have : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
        omega
      by_cases hk : k = 0
      · subst hk; simp at hdiv; omega
      · have := decimalBytesPos_length_le_pow k (m / 10) hdiv (by omega); omega

theorem decimalBytesNat_u32_length_le (n : Nat) (h : n < 2 ^ 32) :
    (decimalBytesNat n).length ≤ 10 := by
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [decimalBytesNat_pos_eq (by omega)]
    exact decimalBytesPos_length_le_pow 10 n (by omega) (by omega)

theorem decimalBytesNat_u64_length_le (n : Nat) (h : n < 2 ^ 64) :
    (decimalBytesNat n).length ≤ 20 := by
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [decimalBytesNat_pos_eq (by omega)]
    exact decimalBytesPos_length_le_pow 20 n (by omega) (by omega)

theorem decimalBytesInt32_length_bounds (x : BitVec 32) :
    1 ≤ (decimalBytesInt32 x).length ∧ (decimalBytesInt32 x).length ≤ 11 := by
  unfold decimalBytesInt32
  split
  · simp only [List.length_cons]
    have h1 := decimalBytesNat_length_ge_one x.toInt.natAbs
    have h2 : x.toInt.natAbs < 2 ^ 32 := by
      have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x); omega
    have h3 := decimalBytesNat_u32_length_le x.toInt.natAbs h2
    omega
  · exact ⟨decimalBytesNat_length_ge_one x.toNat,
      Nat.le_trans (decimalBytesNat_u32_length_le x.toNat x.isLt) (by decide)⟩

theorem decimalBytesPos_no_nul (n : Nat) : (0#8 : BitVec 8) ∉ decimalBytesPos n := by
  unfold decimalBytesPos
  split
  · rename_i hlt
    simp only [List.mem_singleton]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rename_i hge
    have ih := decimalBytesPos_no_nul (n / 10)
    simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨ih, fun heq => ?_⟩
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at this
    omega
termination_by n

theorem decimalBytesNat_no_nul (n : Nat) : (0#8 : BitVec 8) ∉ decimalBytesNat n := by
  unfold decimalBytesNat
  split
  · decide
  · exact decimalBytesPos_no_nul n

theorem decimalBytesInt32_no_nul (x : BitVec 32) : (0#8 : BitVec 8) ∉ decimalBytesInt32 x := by
  unfold decimalBytesInt32
  split
  · simp only [List.mem_cons, not_or]
    exact ⟨by decide, decimalBytesNat_no_nul _⟩
  · exact decimalBytesNat_no_nul _

/-! ## 3. Exact Digit-Count Decompositions (`2..10` Digits & `10^10` Split) -/

theorem decimalBytesNat_2 {n : Nat} (h1 : 10 ≤ n) (h2 : n < 100) :
    decimalBytesNat n = twoDigitBytes n := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_two h1 h2]

theorem decimalBytesNat_3 {n : Nat} (h1 : 100 ≤ n) (h2 : n < 1000) :
    decimalBytesNat n = [BitVec.ofNat 8 (0x30 + n / 100)] ++ twoDigitBytes (n % 100) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_eq_1 (by omega)]

theorem decimalBytesNat_4 {n : Nat} (h1 : 1000 ≤ n) (h2 : n < 10000) :
    decimalBytesNat n = twoDigitBytes (n / 100) ++ twoDigitBytes (n % 100) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_two (by omega) (by omega)]

theorem decimalBytesNat_5 {n : Nat} (h1 : 10000 ≤ n) (h2 : n < 100000) :
    decimalBytesNat n =
      [BitVec.ofNat 8 (0x30 + n / 10000)] ++
      twoDigitBytes ((n % 10000) / 100) ++ twoDigitBytes ((n % 10000) % 100) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_eq_1 (by omega)]
  rw [show n / 100 / 100 = n / 10000 by omega, show n / 100 % 100 = (n % 10000) / 100 by omega,
      show n % 100 = (n % 10000) % 100 by omega]

theorem decimalBytesNat_6 {n : Nat} (h1 : 100000 ≤ n) (h2 : n < 1000000) :
    decimalBytesNat n =
      twoDigitBytes (n / 10000) ++
      twoDigitBytes ((n % 10000) / 100) ++ twoDigitBytes ((n % 10000) % 100) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_two (by omega) (by omega)]
  rw [show n / 100 / 100 = n / 10000 by omega, show n / 100 % 100 = (n % 10000) / 100 by omega,
      show n % 100 = (n % 10000) % 100 by omega]

theorem decimalBytesNat_7 {n : Nat} (h1 : 1000000 ≤ n) (h2 : n < 10000000) :
    decimalBytesNat n =
      [BitVec.ofNat 8 (0x30 + n / 1000000)] ++
      twoDigitBytes ((n % 1000000) / 10000) ++
      twoDigitBytes (((n % 1000000) % 10000) / 100) ++
      twoDigitBytes (((n % 1000000) % 10000) % 100) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_eq_1 (by omega)]
  rw [show n / 100 / 100 / 100 = n / 1000000 by omega,
      show n / 100 / 100 % 100 = (n % 1000000) / 10000 by omega,
      show n / 100 % 100 = ((n % 1000000) % 10000) / 100 by omega,
      show n % 100 = ((n % 1000000) % 10000) % 100 by omega]

theorem decimalBytesNat_8 {n : Nat} (h1 : 10000000 ≤ n) (h2 : n < 100000000) :
    decimalBytesNat n =
      twoDigitBytes (n / 1000000) ++
      twoDigitBytes ((n % 1000000) / 10000) ++
      twoDigitBytes (((n % 1000000) % 10000) / 100) ++
      twoDigitBytes (((n % 1000000) % 10000) % 100) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_two (by omega) (by omega)]
  rw [show n / 100 / 100 / 100 = n / 1000000 by omega,
      show n / 100 / 100 % 100 = (n % 1000000) / 10000 by omega,
      show n / 100 % 100 = ((n % 1000000) % 10000) / 100 by omega,
      show n % 100 = ((n % 1000000) % 10000) % 100 by omega]

theorem decimalBytesNat_9 {n : Nat} (h1 : 100000000 ≤ n) (h2 : n < 1000000000) :
    decimalBytesNat n =
      [BitVec.ofNat 8 (0x30 + n / 100000000)] ++
      twoDigitBytes ((n % 100000000) / 1000000) ++
      twoDigitBytes (((n % 100000000) % 1000000) / 10000) ++
      twoDigitBytes ((((n % 100000000) % 1000000) % 10000) / 100) ++
      twoDigitBytes ((((n % 100000000) % 1000000) % 10000) % 100) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_eq_1 (by omega)]
  rw [show n / 100 / 100 / 100 / 100 = n / 100000000 by omega,
      show n / 100 / 100 / 100 % 100 = (n % 100000000) / 1000000 by omega,
      show n / 100 / 100 % 100 = ((n % 100000000) % 1000000) / 10000 by omega,
      show n / 100 % 100 = (((n % 100000000) % 1000000) % 10000) / 100 by omega,
      show n % 100 = (((n % 100000000) % 1000000) % 10000) % 100 by omega]

theorem decimalBytesNat_10 {n : Nat} (h1 : 1000000000 ≤ n) (h2 : n < 10000000000) :
    decimalBytesNat n = tenDigitBytes n := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_two (by omega) (by omega)]
  unfold tenDigitBytes
  rw [show n / 100 / 100 / 100 / 100 = n / 100000000 by omega,
      show n / 100 / 100 / 100 % 100 = (n % 100000000) / 1000000 by omega,
      show n / 100 / 100 % 100 = ((n % 100000000) % 1000000) / 10000 by omega,
      show n / 100 % 100 = (((n % 100000000) % 1000000) % 10000) / 100 by omega,
      show n % 100 = (((n % 100000000) % 1000000) % 10000) % 100 by omega]

theorem decimalBytesNat_div10e10 {n : Nat} (h : 10000000000 ≤ n) :
    decimalBytesNat n = decimalBytesNat (n / 10000000000) ++ tenDigitBytes (n % 10000000000) := by
  rw [decimalBytesNat_pos_eq (by omega), decimalBytesNat_pos_eq (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega), decimalBytesPos_div100 (by omega),
    decimalBytesPos_div100 (by omega)]
  unfold tenDigitBytes; simp only [List.append_assoc]
  rw [show n / 100 / 100 / 100 / 100 / 100 = n / 10000000000 by omega,
      show n / 100 / 100 / 100 / 100 % 100 = (n % 10000000000) / 100000000 by omega,
      show n / 100 / 100 / 100 % 100 = ((n % 10000000000) % 100000000) / 1000000 by omega,
      show n / 100 / 100 % 100 = (((n % 10000000000) % 100000000) % 1000000) / 10000 by omega,
      show n / 100 % 100 = ((((n % 10000000000) % 100000000) % 1000000) % 10000) / 100 by omega,
      show n % 100 = ((((n % 10000000000) % 100000000) % 1000000) % 10000) % 100 by omega]

/-! ## 4. BitVec Magic-Division & Sign/Encoding Arithmetic Helpers -/

theorem bv_div100m_u32 (v : BitVec 32) :
    (v.zeroExtend 64 * 0x55e63b89#64) >>> 57 =
      BitVec.ofNat 64 (v.toNat / 100000000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hv := v.isLt
  have h1 : (0x55e63b89 : Nat) % 2 ^ 64 = 0x55e63b89 := by decide
  rw [h1, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : v.toNat * 0x55e63b89 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : v.toNat / 100000000 < 2 ^ 64)]
  omega

theorem bv_div1m_v1_64 {n : Nat} (hn : n < 100000000) :
    (BitVec.ofNat 64 n * 0x431bde83#64) >>> 50 =
      BitVec.ofNat 64 (n / 1000000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (0x431bde83 : Nat) % 2 ^ 64 = 0x431bde83 := by decide
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 0x431bde83 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n / 1000000 < 2 ^ 64)]
  omega

theorem bv_div1m_v1 {n : Nat} (hn : n < 100000000) :
    ((BitVec.ofNat 32 n).zeroExtend 64 * 0x431bde83#64) >>> 50 =
      BitVec.ofNat 64 (n / 1000000) := by
  rw [show (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]]
  exact bv_div1m_v1_64 hn

theorem bv_div1m_v2_64 {n : Nat} (hn : n < 100000000) :
    (BitVec.ofNat 64 n * 0x08637bd1#64) >>> 47 =
      BitVec.ofNat 64 (n / 1000000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (0x08637bd1 : Nat) % 2 ^ 64 = 0x08637bd1 := by decide
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 0x08637bd1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n / 1000000 < 2 ^ 64)]
  omega

theorem bv_div10k_v1_64 {n : Nat} (hn : n < 1000000) :
    (BitVec.ofNat 64 n * 0xd1b71759#64) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (0xd1b71759 : Nat) % 2 ^ 64 = 0xd1b71759 := by decide
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 0xd1b71759 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 64)]
  omega

theorem bv_div10k_v1 {n : Nat} (hn : n < 1000000) :
    ((BitVec.ofNat 32 n).zeroExtend 64 * 0xd1b71759#64) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  rw [show (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]]
  exact bv_div10k_v1_64 hn

theorem bv_div10k_v2_64 {n : Nat} (hn : n < 1000000) :
    (BitVec.ofNat 64 n * 0x00068db9#64) >>> 32 =
      BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (0x00068db9 : Nat) % 2 ^ 64 = 0x00068db9 := by decide
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 0x00068db9 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 64)]
  omega

theorem bv_div100_ubfx {n : Nat} (hn : n < 10000) :
    (((BitVec.ofNat 32 n >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17 =
      BitVec.ofNat 32 (n / 100) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hmask : n / 4 &&& (2 ^ 14 - 1) = n / 4 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
    show (0x3fff : Nat) % 2 ^ 32 = 2 ^ 14 - 1 by decide,
    show (0x147b : Nat) % 2 ^ 32 = 5243 by decide,
    show (2 : Nat) ^ 2 = 4 by decide, hmask,
    Nat.mod_eq_of_lt (by omega : n / 4 * 5243 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : n / 100 < 2 ^ 32)]
  omega

theorem bv_div100_u14 {n : Nat} (hn : n < 10000) :
    (BitVec.ofNat 32 n * 0x147b#32) >>> 19 = BitVec.ofNat 32 (n / 100) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
    show (0x147b : Nat) % 2 ^ 32 = 5243 by decide,
    Nat.mod_eq_of_lt (by omega : n * 5243 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : n / 100 < 2 ^ 32)]
  omega

theorem bv_umulh_div10e10 (val : BitVec 64) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 128 val * 0xdbe6fecebdedd5bf#128) >>> 64) >>> 33 =
      BitVec.ofNat 64 (val.toNat / 10000000000) := by
  have hmagic : (val.toNat * 0xdbe6fecebdedd5bf) / 2 ^ 64 / 2 ^ 33 = val.toNat / 10000000000 := by
    have hv := val.isLt
    rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 33 = 2 ^ 97 by decide]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hv := val.isLt
  have hmul_lt : val.toNat * 0xdbe6fecebdedd5bf < 2 ^ 128 := by
    calc val.toNat * 0xdbe6fecebdedd5bf < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul_of_lt_of_lt hv (by decide)
    _ = 2 ^ 128 := by decide
  have hdiv_lt : (val.toNat * 0xdbe6fecebdedd5bf) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by simpa [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by decide] using hmul_lt)
  rw [Nat.mod_eq_of_lt (by omega : val.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (by decide : 0xdbe6fecebdedd5bf < 2 ^ 128),
    Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hdiv_lt,
    hmagic, Nat.mod_eq_of_lt (by omega : val.toNat / 10000000000 < 2 ^ 64)]

theorem bv_umulh_div100m_u34 {m : Nat} (hm : m < 10000000000) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 128 (BitVec.ofNat 64 m) * 0xabcc77118461cefd#128) >>> 64) >>> 26 =
      BitVec.ofNat 64 (m / 100000000) := by
  have hmagic : (m * 0xabcc77118461cefd) / 2 ^ 64 / 2 ^ 26 = m / 100000000 := by
    rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 26 = 2 ^ 90 by decide]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hm64 : m < 2 ^ 64 := by omega
  have hmul_lt : m * 0xabcc77118461cefd < 2 ^ 128 := by
    calc m * 0xabcc77118461cefd < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul_of_lt_of_lt hm64 (by decide)
    _ = 2 ^ 128 := by decide
  have hdiv_lt : (m * 0xabcc77118461cefd) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by simpa [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by decide] using hmul_lt)
  rw [Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt (by omega : m < 2 ^ 128),
    Nat.mod_eq_of_lt (by decide : 0xabcc77118461cefd < 2 ^ 128),
    Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hdiv_lt,
    hmagic, Nat.mod_eq_of_lt (by omega : m / 100000000 < 2 ^ 64)]

theorem bv_msub64_100m {m : Nat} (hm : m < 10000000000) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 (m / 100000000) * 100000000#64 =
      BitVec.ofNat 64 (m % 100000000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m / 100000000 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : m % 100000000 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 100000000 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : m / 100000000 * 100000000 < 2 ^ 64)]
  omega

theorem bv_madd_sub_10e10 (val : BitVec 64) :
    val - (BitVec.ofNat 64 (val.toNat / 10000000000) +
      BitVec.ofNat 64 (val.toNat / 10000000000) * 9999999999#64) =
      BitVec.ofNat 64 (val.toNat % 10000000000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hv := val.isLt; omega

theorem bv32_msub {n d : Nat} (_hd : 0 < d) (hn : n < 2 ^ 32) (hdlt : d < 2 ^ 32) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / d) * BitVec.ofNat 32 d = BitVec.ofNat 32 (n % d) := by
  apply BitVec.eq_of_toNat_eq
  have hq : n / d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self n d) hn
  have hr : n % d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le n d) hn
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hr]
  have hmul : n / d * d < 2 ^ 32 := by have := Nat.div_mul_le_self n d; omega
  rw [Nat.mod_eq_of_lt hmul]
  have hdiv : n / d * d + n % d = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n d
  omega

theorem bv32_msub_100 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 100) * 100#32 = BitVec.ofNat 32 (n % 100) :=
  bv32_msub (d := 100) (by decide) hn (by decide)

theorem bv32_msub_10000 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 (n % 10000) :=
  bv32_msub (d := 10000) (by decide) hn (by decide)

theorem bv32_msub_1000000 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 1000000) * 1000000#32 = BitVec.ofNat 32 (n % 1000000) :=
  bv32_msub (d := 1000000) (by decide) hn (by decide)

theorem bv32_orr_0x30_trunc8 {d : Nat} (hd : d < 10) :
    (BitVec.ofNat 32 d ||| 0x30#32).truncate 8 = BitVec.ofNat 8 (0x30 + d) := by
  revert d hd; decide

theorem bv32_add_0x30_trunc8 {d : Nat} (hd : d < 10) :
    (BitVec.ofNat 32 d + 0x30#32).truncate 8 = BitVec.ofNat 8 (0x30 + d) := by
  revert d hd; decide

theorem bv64_zext32_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem bv32_trunc64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hn]

theorem bv64_shl1_ofNat {n : Nat} (hn : n < 100) :
    (BitVec.ofNat 64 n <<< 1) = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]
  omega

theorem bv64_and_ffff_ofNat {n : Nat} (hn : n < 65536) :
    (BitVec.ofNat 64 n &&& 0xffff#64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change (n % 2 ^ 64 &&& (2 ^ 16 - 1)) = n % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

theorem bv64_align4_or_1 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a ||| 1#64) = a + 1#64 := by
  have hlt := a.isLt
  have hadd : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_eq_getElem hi,
    BitVec.getLsbD_eq_getElem hi]
  simp only [BitVec.getElem_eq_testBit_toNat, hadd, Nat.testBit, Nat.shiftRight_eq_div_pow,
    hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h0 : a.toNat % 2 = 0 := by omega
    have h1 : (a.toNat + 1) % 2 = 1 := by omega
    simp [h0, h1]
  | succ k =>
    have h1d : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by
      have : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by omega)
      rw [Nat.pow_succ]; omega)
    have hdiv : (a.toNat + 1) / 2 ^ (k + 1) = a.toNat / 2 ^ (k + 1) := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
      rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have : (a.toNat + 1) / 2 = a.toNat / 2 := by omega
      rw [this]
    simp [h1d, hdiv]

theorem bv32_neg_toNat_of_msb {v : BitVec 32} (h : v.msb = true) :
    (0#32 - v).toNat = v.toInt.natAbs := by
  have hmsb : 2 ^ 31 ≤ v.toNat := by
    rw [BitVec.msb_eq_decide] at h
    have := decide_eq_true_eq.mp h; omega
  have hv := v.isLt
  have hsub : (0#32 - v).toNat = 2 ^ 32 - v.toNat := by
    rw [BitVec.toNat_sub]; simp; omega
  have hint : v.toInt = (v.toNat : Int) - (2 ^ 32 : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show ¬ 2 * v.toNat < 2 ^ 32 by omega]
  rw [hsub, hint]; omega

theorem bv32_toInt_neg_iff_msb (v : BitVec 32) :
    v.toInt < 0 ↔ v.msb = true := by
  rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
  have := v.isLt
  split <;> simp <;> omega

theorem bv64_zext32_and_msb_eq_zero (v : BitVec 32) :
    ((v.zeroExtend 64 &&& 0x80000000#64) == 0#64) = !v.msb := by
  rw [BitVec.msb_eq_decide]
  have hv := v.isLt
  have h1 : (v.zeroExtend 64 &&& 0x80000000#64).toNat =
      if 2 ^ 31 ≤ v.toNat then 2 ^ 31 else 0 := by
    have hbit : ∀ i < 64, (v.zeroExtend 64 &&& 0x80000000#64).getLsbD i =
        (if 2 ^ 31 ≤ v.toNat then (0x80000000#64 : BitVec 64) else 0#64).getLsbD i := by
      intro i hi
      rw [BitVec.getLsbD_and]
      by_cases h31 : i = 31
      · subst h31
        have h31v : (v.zeroExtend 64).getLsbD 31 = decide (2 ^ 31 ≤ v.toNat) := by
          rw [BitVec.getLsbD_setWidth]; simp only [show (31 : Nat) < 64 by decide, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_eq_getElem (by decide : 31 < 32), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit, Nat.shiftRight_eq_div_pow]
          by_cases hge : 2 ^ 31 ≤ v.toNat
          · have : v.toNat / 2 ^ 31 = 1 := by omega
            simp [hge, this]
          · have : v.toNat / 2 ^ 31 = 0 := by omega
            simp [hge, this]
        rw [h31v]; by_cases hge : 2 ^ 31 ≤ v.toNat <;> simp [hge]
      · have hz : (0x80000000#64 : BitVec 64).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (0x80000000 : Nat) = 2 ^ 31 by decide]
          by_cases hlt : i < 31
          · rw [Nat.pow_div (by omega) (by omega)]
            have : 2 ^ (31 - i) % 2 = 0 := by
              obtain ⟨k, hk⟩ : ∃ k, 31 - i = k + 1 := ⟨30 - i, by omega⟩
              rw [hk, Nat.pow_succ]; omega
            simp [this]
          · have : 2 ^ 31 < 2 ^ i := Nat.pow_lt_pow_right (by omega) (by omega)
            simp [Nat.div_eq_of_lt this]
        rw [hz, Bool.and_false]; by_cases hge : 2 ^ 31 ≤ v.toNat <;> simp [hge, hz]
    rw [BitVec.eq_of_getLsbD_eq hbit]; split <;> rfl
  by_cases hge : 2 ^ 31 ≤ v.toNat
  · simp only [hge, decide_true, Bool.not_true]
    exact beq_false_of_ne (fun h => by have := congrArg BitVec.toNat h; rw [h1] at this; simp [hge] at this)
  · simp only [hge, decide_false, Bool.not_false]
    have heq : (v.zeroExtend 64 &&& 0x80000000#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h1]; simp [hge]
    simp [heq]

theorem bv32_sso_tag_lsl1 {n : Nat} :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 n) <<< 1) =
      BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (n % 2 ^ 64 % 2 ^ 32 * 2 ^ 1 % 2 ^ 32) % 2 ^ 8 = (n * 2) % 2 ^ 8
  omega

theorem bv64_addU_ovf_false {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    decide (2 ^ 64 ≤ a.toNat + b.toNat) = false := by
  simp [show ¬ 2 ^ 64 ≤ a.toNat + b.toNat by omega]

end VerifiedLibraries.Libcxx.Pure

end
