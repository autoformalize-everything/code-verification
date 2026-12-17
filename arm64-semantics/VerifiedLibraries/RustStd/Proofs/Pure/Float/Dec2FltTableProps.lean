/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTables

/-!
# Mathematical Properties of `dec2flt` Tables (`VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. `powerOfFive128Val_bounds`, `powerOfFive128_reconstruct`, and exact/floor/ceil inequalities
     (`powerOfFive128Val_nonneg_exact`, `powerOfFive128Val_pos_floor`,
     `powerOfFive128Val_neg_ceil`, `powerOfFive128Val_neg_floor`).
  2. Kernel-verified `mul217706_ediv_eq`: `Int.ediv (217706 * q) 65536 = q + ⌊q * log₂ 5⌋` for
     all `q ∈ [-342, 308]`.
  3. `lemire_neg1_to_neg4_no_false_tie`: rules out false halfway-tie detection when the low 64-bit
     `umulh` is skipped for `q ∈ [-4, -1]`.
  4. `pow10F64_unpack`: exact binary64 unpack properties for `POW10_F64[0..22]`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

open PureFp
/-! ## 1. `Nat.log2` and `5^k` Basic Helpers -/

theorem two_pow_log2_le {n : Nat} (hn : n ≠ 0) : 2 ^ Nat.log2 n ≤ n :=
  (Nat.le_log2 hn).mp (Nat.le_refl _)

theorem lt_two_pow_log2_succ {n : Nat} (hn : n ≠ 0) : n < 2 ^ (Nat.log2 n + 1) :=
  (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

private theorem two_pow_mod_five_ne_zero : ∀ k : Nat, 2 ^ k % 5 ≠ 0
  | 0 => by decide
  | k + 1 => by
    have ih := two_pow_mod_five_ne_zero k
    rw [Nat.pow_succ]; omega

private theorem five_pow_not_dvd_two_pow {n k : Nat} (hn : 1 ≤ n) : 2 ^ k % 5 ^ n ≠ 0 := by
  intro hdiv
  have h5_dvd_5n : 5 ∣ 5 ^ n := by
    rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    exact ⟨5 ^ (n - 1), by rw [Nat.mul_comm]⟩
  have h5_dvd_2k : 5 ∣ 2 ^ k := Nat.dvd_trans h5_dvd_5n (Nat.dvd_of_mod_eq_zero hdiv)
  exact two_pow_mod_five_ne_zero k (Nat.mod_eq_zero_of_dvd h5_dvd_2k)

/-! ## 2. `POWER_OF_FIVE_128` Normalization and Accuracy Bounds -/

theorem powerOfFive128Val_bounds (q : Int) :
    2 ^ 127 ≤ powerOfFive128Val q ∧ powerOfFive128Val q < 2 ^ 128 := by
  unfold powerOfFive128Val
  by_cases hq : q ≥ 0
  · simp only [hq, ↓reduceIte]
    let p := 5 ^ q.toNat
    have hp_ne : p ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5))
    have hlo : 2 ^ Nat.log2 p ≤ p := two_pow_log2_le hp_ne
    have hhi : p < 2 ^ (Nat.log2 p + 1) := lt_two_pow_log2_succ hp_ne
    change 2 ^ 127 ≤ (if Nat.log2 p + 1 ≤ 128 then p <<< (128 - (Nat.log2 p + 1)) else p >>> (Nat.log2 p + 1 - 128)) ∧
           (if Nat.log2 p + 1 ≤ 128 then p <<< (128 - (Nat.log2 p + 1)) else p >>> (Nat.log2 p + 1 - 128)) < 2 ^ 128
    by_cases hbl : Nat.log2 p + 1 ≤ 128
    · simp only [hbl, ↓reduceIte, Nat.shiftLeft_eq]
      constructor
      · calc 2 ^ 127 = 2 ^ Nat.log2 p * 2 ^ (128 - (Nat.log2 p + 1)) := by
              rw [← Nat.pow_add]; congr 1; omega
          _ ≤ p * 2 ^ (128 - (Nat.log2 p + 1)) := Nat.mul_le_mul_right _ hlo
      · calc p * 2 ^ (128 - (Nat.log2 p + 1))
            < 2 ^ (Nat.log2 p + 1) * 2 ^ (128 - (Nat.log2 p + 1)) :=
              Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
          _ = 2 ^ 128 := by rw [← Nat.pow_add]; congr 1; omega
    · simp only [hbl, ↓reduceIte, Nat.shiftRight_eq_div_pow]
      let k := Nat.log2 p + 1 - 128
      have hdiv_ge : 2 ^ 127 * 2 ^ k ≤ p := by
        rw [← Nat.pow_add, show 127 + k = Nat.log2 p by omega]; exact hlo
      have hdiv_lt : p < 2 ^ 128 * 2 ^ k := by
        rw [← Nat.pow_add, show 128 + k = Nat.log2 p + 1 by omega]; exact hhi
      exact ⟨(Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hdiv_ge,
             (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hdiv_lt⟩
  · simp only [hq, ↓reduceIte]
    let d := 5 ^ (-q).toNat
    have hd_pos : 0 < d := Nat.pow_pos (by decide : 0 < 5)
    have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
    have hlo : 2 ^ Nat.log2 d ≤ d := two_pow_log2_le hd_ne
    have hhi : d < 2 ^ (Nat.log2 d + 1) := lt_two_pow_log2_succ hd_ne
    have hne_pow2 : d ≠ 2 ^ Nat.log2 d := by
      have hqpos : 0 < (-q).toNat := by omega
      have hodd : d % 2 = 1 := by
        have : ∀ m, 5 ^ m % 2 = 1 := by
          intro m; induction m with | zero => rfl | succ m ih => rw [Nat.pow_succ]; omega
        exact this _
      have hlog_pos : 0 < Nat.log2 d := by
        have hd5 : 5 ≤ d := by
          calc 5 = 5 ^ 1 := rfl
            _ ≤ 5 ^ (-q).toNat := Nat.pow_le_pow_right (by decide) hqpos
        have : 2 ^ 1 ≤ d := by omega
        exact (Nat.le_log2 hd_ne).mpr this
      have heven : (2 ^ Nat.log2 d) % 2 = 0 := by
        rw [show Nat.log2 d = (Nat.log2 d - 1) + 1 by omega, Nat.pow_succ]; omega
      omega
    have hgt : 2 ^ Nat.log2 d < d := by omega
    have hbase_ge : 2 ^ 127 ≤ (1 <<< (Nat.log2 d + 128)) / d := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.le_div_iff_mul_le hd_pos]
      calc 2 ^ 127 * d ≤ 2 ^ 127 * 2 ^ (Nat.log2 d + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt hhi)
        _ = 2 ^ (Nat.log2 d + 128) := by rw [← Nat.pow_add]; congr 1; omega
    have hbase_lt : (1 <<< (Nat.log2 d + 128)) / d < 2 ^ 128 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.div_lt_iff_lt_mul hd_pos]
      calc 2 ^ (Nat.log2 d + 128) = 2 ^ 128 * 2 ^ Nat.log2 d := by rw [← Nat.pow_add]; congr 1; omega
        _ < 2 ^ 128 * d := Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos (by decide))
    change 2 ^ 127 ≤ (if q ≥ -27 then (1 <<< (Nat.log2 d + 128)) / d + 1 else (1 <<< (Nat.log2 d + 128)) / d) ∧
           (if q ≥ -27 then (1 <<< (Nat.log2 d + 128)) / d + 1 else (1 <<< (Nat.log2 d + 128)) / d) < 2 ^ 128
    by_cases h27 : q ≥ -27
    · simp only [h27, ↓reduceIte]
      have hd_lt : d < 2 ^ 127 := by
        have hle27 : (-q).toNat ≤ 27 := by omega
        have h1 : d ≤ 5 ^ 27 := Nat.pow_le_pow_right (by decide) hle27
        have h2 : 5 ^ 27 < 2 ^ 127 := by decide
        omega
      have hlt_sub : 2 ^ (Nat.log2 d + 128) < (2 ^ 128 - 1) * d := by
        have h1 : 2 ^ (Nat.log2 d + 128) = 2 ^ 128 * 2 ^ Nat.log2 d := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [h1, Nat.sub_mul, Nat.one_mul]
        have h2 : 2 ^ 128 * (2 ^ Nat.log2 d + 1) ≤ 2 ^ 128 * d :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      have hdiv_lt := (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt_sub
      rw [Nat.shiftLeft_eq, Nat.one_mul] at hbase_ge ⊢
      exact ⟨by omega, by omega⟩
    · simp only [h27, ↓reduceIte]
      exact ⟨hbase_ge, hbase_lt⟩

theorem powerOfFive128_reconstruct {i : Nat} :
    (powerOfFive128 i).1.toNat * 2 ^ 64 + (powerOfFive128 i).2.toNat =
      powerOfFive128Val ((i : Int) - 342) := by
  have ⟨_, hlt⟩ := powerOfFive128Val_bounds ((i : Int) - 342)
  simp only [powerOfFive128, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hhi_lt : powerOfFive128Val ((i : Int) - 342) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hhi_lt]
  have := Nat.div_add_mod (powerOfFive128Val ((i : Int) - 342)) (2 ^ 64)
  omega

theorem powerOfFive128Val_nonneg_exact {q : Nat} (hq : q ≤ 55) :
    powerOfFive128Val (q : Int) = 5 ^ q * 2 ^ (127 - Nat.log2 (5 ^ q)) ∧
    Nat.log2 (5 ^ q) ≤ 127 := by
  have hlog : Nat.log2 (5 ^ q) ≤ 127 := by
    have h1 : 5 ^ q ≤ 5 ^ 55 := Nat.pow_le_pow_right (by decide) hq
    have h2 : 5 ^ 55 < 2 ^ 128 := by decide
    have hne : 5 ^ q ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    by_cases h : Nat.log2 (5 ^ q) ≤ 127
    · exact h
    · have : 2 ^ 128 ≤ 5 ^ q := (Nat.le_log2 hne).mp (by omega)
      omega
  refine ⟨?_, hlog⟩
  unfold powerOfFive128Val
  have hge : (q : Int) ≥ 0 := by omega
  simp only [hge, ↓reduceIte, Int.toNat_natCast, show Nat.log2 (5 ^ q) + 1 ≤ 128 by omega,
    Nat.shiftLeft_eq, show 128 - (Nat.log2 (5 ^ q) + 1) = 127 - Nat.log2 (5 ^ q) by omega]

theorem powerOfFive128Val_pos_floor {q : Nat} (hq : 56 ≤ q) :
    let shift := Nat.log2 (5 ^ q) - 127
    powerOfFive128Val (q : Int) * 2 ^ shift ≤ 5 ^ q ∧
    5 ^ q < (powerOfFive128Val (q : Int) + 1) * 2 ^ shift ∧
    127 < Nat.log2 (5 ^ q) := by
  have hlog : 127 < Nat.log2 (5 ^ q) := by
    have h1 : 5 ^ 56 ≤ 5 ^ q := Nat.pow_le_pow_right (by decide) hq
    have h2 : 2 ^ 128 ≤ 5 ^ 56 := by decide
    have hne : 5 ^ q ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    have : 128 ≤ Nat.log2 (5 ^ q) := (Nat.le_log2 hne).mpr (by omega)
    omega
  have hval : powerOfFive128Val (q : Int) = 5 ^ q / 2 ^ (Nat.log2 (5 ^ q) - 127) := by
    unfold powerOfFive128Val
    have hge : (q : Int) ≥ 0 := by omega
    have hnb : ¬(Nat.log2 (5 ^ q) + 1 ≤ 128) := by omega
    simp only [hge, ↓reduceIte, Int.toNat_natCast, hnb, Nat.shiftRight_eq_div_pow,
      show Nat.log2 (5 ^ q) + 1 - 128 = Nat.log2 (5 ^ q) - 127 by omega]
  dsimp only []
  rw [hval]
  have hpos : 0 < 2 ^ (Nat.log2 (5 ^ q) - 127) := Nat.pow_pos (by decide)
  have hdm := Nat.div_add_mod (5 ^ q) (2 ^ (Nat.log2 (5 ^ q) - 127))
  have hml := Nat.mod_lt (5 ^ q) hpos
  have hcomm : 5 ^ q / 2 ^ (Nat.log2 (5 ^ q) - 127) * 2 ^ (Nat.log2 (5 ^ q) - 127) =
      2 ^ (Nat.log2 (5 ^ q) - 127) * (5 ^ q / 2 ^ (Nat.log2 (5 ^ q) - 127)) := Nat.mul_comm _ _
  rw [Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, by omega, hlog⟩

theorem powerOfFive128Val_neg_ceil {n : Nat} (hn1 : 1 ≤ n) (hn27 : n ≤ 27) :
    2 ^ (Nat.log2 (5 ^ n) + 128) < powerOfFive128Val (-(n : Int)) * 5 ^ n ∧
    powerOfFive128Val (-(n : Int)) * 5 ^ n < 2 ^ (Nat.log2 (5 ^ n) + 128) + 5 ^ n := by
  have hval : powerOfFive128Val (-(n : Int)) = 2 ^ (Nat.log2 (5 ^ n) + 128) / 5 ^ n + 1 := by
    unfold powerOfFive128Val
    have hneg : ¬(-(n : Int) ≥ 0) := by omega
    have h27 : -(n : Int) ≥ -27 := by omega
    simp only [hneg, ↓reduceIte, Int.neg_neg, Int.toNat_natCast, h27, Nat.shiftLeft_eq, Nat.one_mul]
  rw [hval]
  have hd : 0 < 5 ^ n := Nat.pow_pos (by decide)
  have hrem : 2 ^ (Nat.log2 (5 ^ n) + 128) % 5 ^ n ≠ 0 := five_pow_not_dvd_two_pow hn1
  have hdm := Nat.div_add_mod (2 ^ (Nat.log2 (5 ^ n) + 128)) (5 ^ n)
  have hlt := Nat.mod_lt (2 ^ (Nat.log2 (5 ^ n) + 128)) hd
  have hcomm : 2 ^ (Nat.log2 (5 ^ n) + 128) / 5 ^ n * 5 ^ n =
      5 ^ n * (2 ^ (Nat.log2 (5 ^ n) + 128) / 5 ^ n) := Nat.mul_comm _ _
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem powerOfFive128Val_neg_floor {n : Nat} (hn28 : 28 ≤ n) :
    powerOfFive128Val (-(n : Int)) * 5 ^ n < 2 ^ (Nat.log2 (5 ^ n) + 128) ∧
    2 ^ (Nat.log2 (5 ^ n) + 128) < (powerOfFive128Val (-(n : Int)) + 1) * 5 ^ n := by
  have hval : powerOfFive128Val (-(n : Int)) = 2 ^ (Nat.log2 (5 ^ n) + 128) / 5 ^ n := by
    unfold powerOfFive128Val
    have hneg : ¬(-(n : Int) ≥ 0) := by omega
    have h27 : ¬(-(n : Int) ≥ -27) := by omega
    simp only [hneg, ↓reduceIte, Int.neg_neg, Int.toNat_natCast, h27, Nat.shiftLeft_eq, Nat.one_mul]
  rw [hval]
  have hd : 0 < 5 ^ n := Nat.pow_pos (by decide)
  have hrem : 2 ^ (Nat.log2 (5 ^ n) + 128) % 5 ^ n ≠ 0 := five_pow_not_dvd_two_pow (by omega)
  have hdm := Nat.div_add_mod (2 ^ (Nat.log2 (5 ^ n) + 128)) (5 ^ n)
  have hlt := Nat.mod_lt (2 ^ (Nat.log2 (5 ^ n) + 128)) hd
  have hcomm : 2 ^ (Nat.log2 (5 ^ n) + 128) / 5 ^ n * 5 ^ n =
      5 ^ n * (2 ^ (Nat.log2 (5 ^ n) + 128) / 5 ^ n) := Nat.mul_comm _ _
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ## 3. Exactness of Eisel-Lemire Exponent Approximation `Int.ediv (217706 * q) 65536` -/

private def checkMul217706Pos : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, k, pow5 =>
    let e := (217706 * k) / 65536 - k
    ((1 <<< e) ≤ pow5 && pow5 < (1 <<< (e + 1))) && checkMul217706Pos fuel (k + 1) (pow5 * 5)

private def checkMul217706Neg : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, k, pow5 =>
    let e := (217706 * k + 65535) / 65536 - k - 1
    ((1 <<< e) ≤ pow5 && pow5 < (1 <<< (e + 1))) && checkMul217706Neg fuel (k + 1) (pow5 * 5)

private theorem checkMul217706Pos_ok : checkMul217706Pos 309 0 1 = true := by decide +kernel
private theorem checkMul217706Neg_ok : checkMul217706Neg 342 1 5 = true := by decide +kernel

private theorem checkMul217706Pos_sound :
    ∀ (fuel k pow5 : Nat), pow5 = 5 ^ k → checkMul217706Pos fuel k pow5 = true →
      ∀ j, k ≤ j → j < k + fuel →
        (217706 * j) / 65536 = j + Nat.log2 (5 ^ j)
  | 0, _, _, _, _, _, h1, h2 => by omega
  | fuel + 1, k, pow5, hp, hchk, j, h1, h2 => by
    unfold checkMul217706Pos at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, hhi⟩, hrest⟩
    by_cases hjk : j = k
    · subst j; subst hp
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at hlo hhi
      have hge : k ≤ (217706 * k) / 65536 := by omega
      have hne : 5 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      have hle1 : (217706 * k) / 65536 - k ≤ Nat.log2 (5 ^ k) := (Nat.le_log2 hne).mpr hlo
      have hlt2 : Nat.log2 (5 ^ k) < (217706 * k) / 65536 - k + 1 := (Nat.log2_lt hne).mpr hhi
      omega
    · exact checkMul217706Pos_sound fuel (k + 1) (pow5 * 5)
        (by rw [hp, Nat.pow_succ]) hrest j (by omega) (by omega)

private theorem checkMul217706Neg_sound :
    ∀ (fuel k pow5 : Nat), 1 ≤ k → pow5 = 5 ^ k → checkMul217706Neg fuel k pow5 = true →
      ∀ j, k ≤ j → j < k + fuel →
        (217706 * j + 65535) / 65536 = j + Nat.log2 (5 ^ j) + 1
  | 0, _, _, _, _, _, _, h1, h2 => by omega
  | fuel + 1, k, pow5, hk1, hp, hchk, j, h1, h2 => by
    unfold checkMul217706Neg at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, hhi⟩, hrest⟩
    by_cases hjk : j = k
    · subst j; subst hp
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at hlo hhi
      have hge : k + 1 ≤ (217706 * k + 65535) / 65536 := by omega
      have hne : 5 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      have hle1 : (217706 * k + 65535) / 65536 - k - 1 ≤ Nat.log2 (5 ^ k) := (Nat.le_log2 hne).mpr hlo
      have hlt2 : Nat.log2 (5 ^ k) < (217706 * k + 65535) / 65536 - k - 1 + 1 := (Nat.log2_lt hne).mpr hhi
      omega
    · exact checkMul217706Neg_sound fuel (k + 1) (pow5 * 5) (by omega)
        (by rw [hp, Nat.pow_succ]) hrest j (by omega) (by omega)

theorem mul217706_ediv_eq {q : Int} (hlo : -342 ≤ q) (hhi : q ≤ 308) :
    Int.ediv (217706 * q) 65536 =
      if q ≥ 0 then q + ((Nat.log2 (5 ^ q.toNat) : Nat) : Int)
      else q - ((Nat.log2 (5 ^ (-q).toNat) + 1 : Nat) : Int) := by
  by_cases hq : q ≥ 0
  · simp only [hq, ↓reduceIte]
    have h := checkMul217706Pos_sound 309 0 1 rfl checkMul217706Pos_ok q.toNat (by omega) (by omega)
    have hqeq : q = (q.toNat : Int) := by omega
    rw [hqeq, Int.toNat_natCast]
    have hed : Int.ediv (217706 * (q.toNat : Int)) 65536 = (((217706 * q.toNat) / 65536 : Nat) : Int) := rfl
    rw [hed, h]; omega
  · simp only [hq, ↓reduceIte]
    let m := (-q).toNat
    have hm1 : 1 ≤ m := by omega
    have hm342 : m ≤ 342 := by omega
    have h := checkMul217706Neg_sound 342 1 5 (by omega) rfl checkMul217706Neg_ok m hm1 (by omega)
    have hqeq : q = -(m : Int) := by omega
    rw [hqeq, Int.neg_neg, Int.toNat_natCast]
    have hed_eq : Int.ediv (217706 * -(m : Int)) 65536 = (217706 * -(m : Int)) / 65536 := rfl
    rw [hed_eq]
    have hdm := Int.emod_add_mul_ediv (217706 * -(m : Int)) 65536
    have hmod_ge := Int.emod_nonneg (217706 * -(m : Int)) (by decide : (65536 : Int) ≠ 0)
    have hmod_lt := Int.emod_lt_of_pos (217706 * -(m : Int)) (by decide : (0 : Int) < 65536)
    omega

/-! ## 4. Ruling Out False Ties for `q ∈ [-4, -1]` and Exact Unpack of `POW10_F64` -/

private theorem mod_inv_unique {w a inv m r : Nat}
    (hinv : (a * inv) % m = 1) (hrem : (w * a) % m = r) :
    w % m = (r * inv) % m := by
  have h1 : (w * a * inv) % m = w % m := by
    rw [Nat.mul_assoc, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
  rw [← h1, Nat.mul_mod, hrem]
  simp [Nat.mul_mod]

private theorem mod_mul_two_pow_zero {w a k m : Nat}
    (h0 : (w * (k * a)) % (k * m) = 0) (hk : 0 < k) :
    (w * a) % m = 0 := by
  rw [← Nat.mul_assoc, Nat.mul_comm w k, Nat.mul_assoc, Nat.mul_mod_mul_left] at h0
  exact (Nat.mul_eq_zero.mp h0).resolve_left (Nat.ne_of_gt hk)

private theorem mod_even_lt2_eq_zero {w a m : Nat}
    (h2 : (w * (2 * a)) % (2 * m) < 2) :
    (w * (2 * a)) % (2 * m) = 0 := by
  have h1 : (w * (2 * a)) % (2 * m) = 2 * ((w * a) % m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm w 2, Nat.mul_assoc, Nat.mul_mod_mul_left]
  omega

theorem lemire_neg1_to_neg4_no_false_tie :
    ∀ q : Int, -4 ≤ q → q ≤ -1 →
      ∀ w : Nat, 2 ^ 63 ≤ w → w < 2 ^ 64 →
        (w * (powerOfFive128Val q / 2 ^ 64)) % 2 ^ 64 < 2 →
        let hi0 := (w * (powerOfFive128Val q / 2 ^ 64)) / 2 ^ 64
        hi0 % 2 ^ (hi0 / 2 ^ 63 + 9) ≠ 0 := by
  intro q hq1 hq2 w hw1 hw2
  have hcases : q = -4 ∨ q = -3 ∨ q = -2 ∨ q = -1 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · intro hlo0
    have hvhi : powerOfFive128Val (-4) / 2 ^ 64 = 0xd1b71758e219652b := by decide +kernel
    dsimp only [] at hlo0 ⊢; rw [hvhi] at hlo0 ⊢
    have hinv : (0xd1b71758e219652b * 0x6978533007ec3183) % 2 ^ 64 = 1 := by decide +kernel
    have hr : (w * 0xd1b71758e219652b) % 2 ^ 64 = 0 ∨ (w * 0xd1b71758e219652b) % 2 ^ 64 = 1 := by
      generalize (w * 0xd1b71758e219652b) % 2 ^ 64 = r at hlo0 ⊢; omega
    rcases hr with hr0 | hr1
    · have hwm := mod_inv_unique hinv hr0
      rw [Nat.mod_eq_of_lt hw2, Nat.zero_mul, Nat.zero_mod] at hwm
      exact absurd (hwm ▸ hw1) (by decide)
    · have hwm := mod_inv_unique hinv hr1
      rw [Nat.mod_eq_of_lt hw2, Nat.one_mul] at hwm
      exact absurd (hwm ▸ hw1) (by decide +kernel)
  · intro hlo0
    have hvhi : powerOfFive128Val (-3) / 2 ^ 64 = 0x83126e978d4fdf3b := by decide +kernel
    dsimp only [] at hlo0 ⊢; rw [hvhi] at hlo0 ⊢
    have hinv : (0x83126e978d4fdf3b * 0xc687d6343eb1a1f3) % 2 ^ 64 = 1 := by decide +kernel
    have hr : (w * 0x83126e978d4fdf3b) % 2 ^ 64 = 0 ∨ (w * 0x83126e978d4fdf3b) % 2 ^ 64 = 1 := by
      generalize (w * 0x83126e978d4fdf3b) % 2 ^ 64 = r at hlo0 ⊢; omega
    rcases hr with hr0 | hr1
    · have hwm := mod_inv_unique hinv hr0
      rw [Nat.mod_eq_of_lt hw2, Nat.zero_mul, Nat.zero_mod] at hwm
      exact absurd (hwm ▸ hw1) (by decide)
    · have hwm := mod_inv_unique hinv hr1
      rw [Nat.mod_eq_of_lt hw2, Nat.one_mul] at hwm
      have hw_eq : w = 0xc687d6343eb1a1f3 := by
        rw [Nat.mod_eq_of_lt (by decide : 0xc687d6343eb1a1f3 < 2 ^ 64)] at hwm; exact hwm
      subst hw_eq; decide +kernel
  · intro hlo0
    have hvhi : powerOfFive128Val (-2) / 2 ^ 64 = 0xa3d70a3d70a3d70a := by decide +kernel
    dsimp only [] at hlo0 ⊢; rw [hvhi] at hlo0 ⊢
    have hr0 : (w * (2 * 0x51eb851eb851eb85)) % (2 * 2 ^ 63) = 0 :=
      mod_even_lt2_eq_zero (by simpa using hlo0)
    have hdiv : (w * 0x51eb851eb851eb85) % 2 ^ 63 = 0 := mod_mul_two_pow_zero hr0 (by decide)
    have hinv : (0x51eb851eb851eb85 * 0x555555555555554d) % 2 ^ 63 = 1 := by decide +kernel
    have hw63 : w % 2 ^ 63 = 0 := by simpa using mod_inv_unique hinv hdiv
    clear hvhi hlo0 hr0 hdiv hinv
    have hw_eq : w = 2 ^ 63 := by omega
    subst hw_eq; decide +kernel
  · intro hlo0
    have hvhi : powerOfFive128Val (-1) / 2 ^ 64 = 0xcccccccccccccccc := by decide +kernel
    dsimp only [] at hlo0 ⊢; rw [hvhi] at hlo0 ⊢
    have hr0 : (w * (2 * 0x6666666666666666)) % (2 * 2 ^ 63) = 0 :=
      mod_even_lt2_eq_zero (by simpa using hlo0)
    have hdiv2 : (w * (2 * 0x3333333333333333)) % (2 * 2 ^ 62) = 0 := by
      simpa using mod_mul_two_pow_zero hr0 (by decide)
    have hdiv4 : (w * 0x3333333333333333) % 2 ^ 62 = 0 := mod_mul_two_pow_zero hdiv2 (by decide)
    have hinv : (0x3333333333333333 * 0x3ffffffffffffffb) % 2 ^ 62 = 1 := by decide +kernel
    have hw62 : w % 2 ^ 62 = 0 := by simpa using mod_inv_unique hinv hdiv4
    clear hvhi hlo0 hr0 hdiv2 hdiv4 hinv
    have hw_cases : w = 2 ^ 63 ∨ w = 3 * 2 ^ 62 := by omega
    rcases hw_cases with rfl | rfl <;> decide +kernel

/-- Exact binary64 unpack properties for `POW10_F64[0..22]`:
    `unpackFp (pow10F64 k) = .finite false sig exp2` with `sig * 2^exp2 = 10^k` (as exact rationals)
    and `2^52 ≤ sig < 2^53`. -/
@[expose] def checkPow10F64Unpack (k : Nat) : Bool :=
  match fpFormat64.unpackFp (pow10F64 k) with
  | .finite false sig exp2 =>
    let valOk :=
      if 0 ≤ exp2 then sig * 2 ^ exp2.toNat == 10 ^ k
      else sig == 10 ^ k * 2 ^ (-exp2).toNat
    valOk && decide (2 ^ 52 ≤ sig) && decide (sig < 2 ^ 53) && decide ((pow10F64 k).msb = false)
  | _ => false

theorem pow10F64_unpack {k : Nat} (hk : k < 23) :
    ∃ sig : Nat, ∃ exp2 : Int,
      fpFormat64.unpackFp (pow10F64 k) = .finite false sig exp2 ∧
      (pow10F64 k).msb = false ∧
      (if 0 ≤ exp2 then sig * 2 ^ exp2.toNat = 10 ^ k else sig = 10 ^ k * 2 ^ (-exp2).toNat) ∧
      2 ^ 52 ≤ sig ∧ sig < 2 ^ 53 := by
  have hall : (List.range 23).all checkPow10F64Unpack = true := by decide +kernel
  have hc : checkPow10F64Unpack k = true :=
    List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  unfold checkPow10F64Unpack at hc
  cases hu : fpFormat64.unpackFp (pow10F64 k) with
  | nan _ => simp [hu] at hc
  | inf _ => simp [hu] at hc
  | zero _ => simp [hu] at hc
  | finite sgn sig exp2 =>
    cases sgn with
    | true => simp [hu] at hc
    | false =>
      simp only [hu, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨sig, exp2, rfl, hc.2, ?_, hc.1.1.2, hc.1.2⟩
      by_cases he : 0 ≤ exp2
      · simp only [he, ↓reduceIte] at hc ⊢
        exact beq_iff_eq.mp hc.1.1.1
      · simp only [he, ↓reduceIte] at hc ⊢
        exact beq_iff_eq.mp hc.1.1.1

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
