/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltCore

/-!
# Relational Properties of `ratToF64` and `decToF64` (`Dec2FltRel`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. Bit-level packing properties: `packF64FromRounded_sign`, `packF64FromRounded_toNat_subnormal`,
     `packF64FromRounded_toNat_normal`, `packF64FromRounded_msb_false`, `ratToF64_q_bounds`,
     `ratToF64_neg_eq_fpNeg`.
  2. Exact bridge `decToF64_eq_ratToF64`, `decToF64_zero`, `decToF64_neg_eq_fpNeg`,
     `decToF64_scale10`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

open PureFp
/-! ## 1. Packing Magnitude, Sign, and Bounds -/

theorem mul_two_pow_or_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
  have hpowi : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hpowk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  by_cases hik : i < k
  · have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have heven : 2 ∣ 2 ^ (k - i) := by
      rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rcases heven with ⟨m, hm⟩
    have hdiv1 : (a * 2 ^ k) / 2 ^ i = a * 2 ^ (k - i) := by
      rw [hk, ← Nat.mul_assoc, Nat.mul_right_comm a (2 ^ i), Nat.mul_div_cancel _ hpowi]
    have hdiv2 : (a * 2 ^ k + b) / 2 ^ i = a * 2 ^ (k - i) + b / 2 ^ i := by
      rw [hk, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc (2 ^ i),
          Nat.mul_add_div hpowi]
    rw [hdiv1, hdiv2, hm]
    have hmod1 : a * (2 * m) % 2 = 0 := by rw [← Nat.mul_assoc, Nat.mul_right_comm]; omega
    have hmod2 : (a * (2 * m) + b / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
      rw [Nat.add_mod, hmod1, Nat.zero_add, Nat.mod_mod]
    simp [hmod1, hmod2]
  · have hi : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hblt : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    have hbdiv : b / 2 ^ i = 0 := Nat.div_eq_of_lt hblt
    have hdiv1 : (a * 2 ^ k) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpowk]
    have hdiv2 : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ k),
          Nat.mul_add_div hpowk, Nat.div_eq_of_lt hb, Nat.add_zero]
    simp [hbdiv, hdiv1, hdiv2]

theorem packF64FromRounded_sign (neg : Bool) (e2 : Int) (q : Nat) :
    packF64FromRounded neg e2 q =
      if neg then 0x8000000000000000#64 ||| packF64FromRounded false e2 q
      else packF64FromRounded false e2 q := by
  cases neg
  · rfl
  · unfold packF64FromRounded
    simp only [↓reduceIte, Bool.false_eq_true, BitVec.zero_or]
    by_cases he : e2 < -1022
    · simp only [he, ↓reduceIte]; split <;> rfl
    · simp only [he, ↓reduceIte]
      by_cases hq : q == 1 <<< 53
      · simp only [hq, ↓reduceIte]; split
        · rfl
        · exact BitVec.or_assoc _ _ _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]; split <;> simp [BitVec.or_assoc]

theorem packF64FromRounded_toNat_subnormal {e2 : Int} {q : Nat} (he : e2 < -1022) (hq : q ≤ 2 ^ 52) :
    (packF64FromRounded false e2 q).toNat = q := by
  unfold packF64FromRounded
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, he]
  by_cases hq52 : q == 1 <<< 52
  · simp only [hq52, ↓reduceIte]
    have heq : q = 2 ^ 52 := by simpa using hq52
    rw [heq]; decide
  · simp only [hq52, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    have hlt : q < 2 ^ 64 := Nat.lt_of_le_of_lt hq (by decide)
    exact Nat.mod_eq_of_lt hlt

theorem packF64FromRounded_toNat_normal {e2 : Int} {q : Nat} (he : ¬(e2 < -1022))
    (hqlo : 2 ^ 52 ≤ q) (hqhi : q ≤ 2 ^ 53) :
    (packF64FromRounded false e2 q).toNat =
      min (2047 * 2 ^ 52) ((e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52)) := by
  have hinf : f64PosInf.toNat = 2047 * 2 ^ 52 := by decide
  have h52pos : 0 < 2 ^ 52 := by decide
  have h52_64 : 2047 * 2 ^ 52 < 2 ^ 64 := by decide
  unfold packF64FromRounded
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, he]
  by_cases hq53 : q == 1 <<< 53
  · simp only [hq53, ↓reduceIte]
    have hqeq : q = 2 ^ 53 := by simpa using hq53
    have hsum : (e2 + 1024).toNat * 2 ^ 52 = (e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52) := by
      have : (e2 + 1024).toNat = (e2 + 1023).toNat + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, hqeq]
    by_cases hovf : (e2 + 1024).toNat ≥ 2047
    · simp only [hovf, ↓reduceIte, hinf]
      rw [← hsum, Nat.min_eq_left (Nat.mul_le_mul_right _ hovf)]
    · simp only [hovf, ↓reduceIte, BitVec.or_zero, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have ha : (e2 + 1024).toNat < 2047 := by omega
      have ha64 : (e2 + 1024).toNat < 2 ^ 64 := Nat.lt_trans ha (by decide)
      have hmul64 : (e2 + 1024).toNat * 2 ^ 52 < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha h52pos) h52_64
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hmul64, ← hsum,
          Nat.min_eq_right (Nat.mul_le_mul_right _ (Nat.le_of_lt ha))]
  · simp only [hq53, Bool.false_eq_true, ↓reduceIte]
    have hqlt : q < 2 ^ 53 := by
      have : q ≠ 2 ^ 53 := fun h => by simp [h] at hq53
      omega
    have hq52_eq : 1 <<< 52 = 2 ^ 52 := rfl
    rw [hq52_eq]
    by_cases hovf : (e2 + 1023).toNat ≥ 2047
    · simp only [hovf, ↓reduceIte, hinf]
      have hge : 2047 * 2 ^ 52 ≤ (e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52) :=
        Nat.le_trans (Nat.mul_le_mul_right _ hovf) (Nat.le_add_right _ _)
      exact (Nat.min_eq_left hge).symm
    · simp only [hovf, ↓reduceIte, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have ha : (e2 + 1023).toNat < 2047 := by omega
      have ha64 : (e2 + 1023).toNat < 2 ^ 64 := Nat.lt_trans ha (by decide)
      have hb : q - 2 ^ 52 < 2 ^ 52 := by
        have h253 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
        omega
      have hb64 : q - 2 ^ 52 < 2 ^ 64 := Nat.lt_trans hb (by decide)
      have hmul64 : (e2 + 1023).toNat * 2 ^ 52 < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha h52pos) h52_64
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hmul64, Nat.mod_eq_of_lt hb64,
          mul_two_pow_or_eq_add hb]
      have hle : (e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52) ≤ 2047 * 2 ^ 52 := by
        have h1 : ((e2 + 1023).toNat + 1) * 2 ^ 52 ≤ 2047 * 2 ^ 52 :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hb) _) h1
      exact (Nat.min_eq_right hle).symm

theorem packF64FromRounded_msb_false {e2 : Int} {q : Nat}
    (hlo : e2 < -1022 → q ≤ 2 ^ 52) (hhi : ¬(e2 < -1022) → 2 ^ 52 ≤ q ∧ q ≤ 2 ^ 53) :
    (packF64FromRounded false e2 q).msb = false := by
  have hlt : (packF64FromRounded false e2 q).toNat < 2 ^ 63 := by
    by_cases he : e2 < -1022
    · rw [packF64FromRounded_toNat_subnormal he (hlo he)]
      exact Nat.lt_of_le_of_lt (hlo he) (by decide)
    · have ⟨h1, h2⟩ := hhi he
      rw [packF64FromRounded_toNat_normal he h1 h2]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
  rw [BitVec.msb_eq_decide]
  exact decide_eq_false (Nat.not_le_of_gt hlt)

theorem ratToF64_q_bounds {num den : Nat} (hn : 0 < num) (hd : 0 < den) :
    let e2 := ratLog2 num den
    let sc := scaleByPow2 num den (max (-1074) (e2 - 52))
    let q := rneQuot sc.1 sc.2
    (e2 < -1022 → q ≤ 2 ^ 52) ∧ (¬(e2 < -1022) → 2 ^ 52 ≤ q ∧ q ≤ 2 ^ 53) := by
  dsimp only
  have hl := isRatLog2_ratLog2 hn hd
  let e2 := ratLog2 num den
  change IsRatLog2 num den e2 at hl
  have hle_p : ∀ p rDen bound, 0 < rDen → p < rDen * bound → rneQuot p rDen ≤ bound := by
    intro p rDen bound hr hlt
    dsimp only [rneQuot]
    have hqlt : p / rDen < bound := (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact hlt)
    split <;> omega
  have hge_p : ∀ p rDen bound, 0 < rDen → rDen * bound ≤ p → bound ≤ rneQuot p rDen := by
    intro p rDen bound hr hle
    dsimp only [rneQuot]
    have hqge : bound ≤ p / rDen := (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm]; exact hle)
    split <;> omega
  constructor
  · intro he
    have hmax : max (-1074) (e2 - 52) = -1074 := by omega
    change rneQuot (scaleByPow2 num den (max (-1074) (e2 - 52))).1
                   (scaleByPow2 num den (max (-1074) (e2 - 52))).2 ≤ 2 ^ 52
    rw [hmax]; unfold scaleByPow2
    have hneg : ¬((-1074 : Int) ≥ 0) := by decide
    simp only [hneg, ↓reduceIte]
    rw [Nat.shiftLeft_eq]
    have h1074 : (-(-1074 : Int)).toNat = 1074 := rfl
    rw [h1074]
    apply hle_p _ _ (2 ^ 52) hd
    unfold IsRatLog2 at hl
    have he0 : ¬(e2 ≥ 0) := by omega
    simp only [he0, ↓reduceIte] at hl
    have hpow : 1074 ≤ ((-e2).toNat - 1) + 52 := by omega
    calc num * 2 ^ 1074 ≤ num * 2 ^ (((-e2).toNat - 1) + 52) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hpow)
      _ = num * 2 ^ ((-e2).toNat - 1) * 2 ^ 52 := by rw [Nat.pow_add, Nat.mul_assoc]
      _ < den * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right hl.2 (Nat.pow_pos (by decide))
  · intro he
    have hmax : max (-1074) (e2 - 52) = e2 - 52 := by omega
    change 2 ^ 52 ≤ rneQuot (scaleByPow2 num den (max (-1074) (e2 - 52))).1
                            (scaleByPow2 num den (max (-1074) (e2 - 52))).2 ∧
           rneQuot (scaleByPow2 num den (max (-1074) (e2 - 52))).1
                   (scaleByPow2 num den (max (-1074) (e2 - 52))).2 ≤ 2 ^ 53
    rw [hmax]; unfold scaleByPow2
    unfold IsRatLog2 at hl
    by_cases hs : e2 - 52 ≥ 0
    · simp only [hs, ↓reduceIte, Nat.shiftLeft_eq]
      have he0 : e2 ≥ 0 := by omega
      simp only [he0, ↓reduceIte] at hl
      have hrpos : 0 < den * 2 ^ (e2 - 52).toNat := Nat.mul_pos hd (Nat.pow_pos (by decide))
      constructor
      · apply hge_p _ _ (2 ^ 52) hrpos
        rw [Nat.mul_assoc, ← Nat.pow_add, show (e2 - 52).toNat + 52 = e2.toNat by omega]
        exact hl.1
      · apply hle_p _ _ (2 ^ 53) hrpos
        rw [Nat.mul_assoc, ← Nat.pow_add, show (e2 - 52).toNat + 53 = e2.toNat + 1 by omega]
        exact hl.2
    · simp only [hs, ↓reduceIte, Nat.shiftLeft_eq]
      constructor
      · apply hge_p _ _ (2 ^ 52) hd
        by_cases he0 : e2 ≥ 0
        · simp only [he0, ↓reduceIte] at hl
          have hpow : e2.toNat + (-(e2 - 52)).toNat = 52 := by omega
          calc den * 2 ^ 52 = den * 2 ^ e2.toNat * 2 ^ (-(e2 - 52)).toNat := by
                rw [Nat.mul_assoc, ← Nat.pow_add, hpow]
            _ ≤ num * 2 ^ (-(e2 - 52)).toNat := Nat.mul_le_mul_right _ hl.1
        · simp only [he0, ↓reduceIte] at hl
          have hpow : (-(e2 - 52)).toNat = (-e2).toNat + 52 := by omega
          rw [hpow, Nat.pow_add, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ hl.1
      · apply hle_p _ _ (2 ^ 53) hd
        by_cases he0 : e2 ≥ 0
        · simp only [he0, ↓reduceIte] at hl
          have hpow : e2.toNat + 1 + (-(e2 - 52)).toNat = 53 := by omega
          calc num * 2 ^ (-(e2 - 52)).toNat
              < den * 2 ^ (e2.toNat + 1) * 2 ^ (-(e2 - 52)).toNat :=
                Nat.mul_lt_mul_of_pos_right hl.2 (Nat.pow_pos (by decide))
            _ = den * 2 ^ 53 := by rw [Nat.mul_assoc, ← Nat.pow_add, hpow]
        · simp only [he0, ↓reduceIte] at hl
          have hpow : (-(e2 - 52)).toNat = ((-e2).toNat - 1) + 53 := by omega
          rw [hpow, Nat.pow_add, ← Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hl.2 (Nat.pow_pos (by decide))

private theorem sign_or_eq_fpNeg64 {x : BitVec 64} (hmsb : x.msb = false) :
    0x8000000000000000#64 ||| x = fpNeg64 x := by
  change 0x8000000000000000#64 ||| x = x ^^^ 0x8000000000000000#64
  have hlt : x.toNat < 2 ^ 63 := by
    simp only [BitVec.msb_eq_decide, decide_eq_false_iff_not] at hmsb; omega
  have hbit63 : x.toNat.testBit 63 = false := Nat.testBit_lt_two_pow hlt
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_xor, Nat.testBit_or, Nat.testBit_xor]
  by_cases h63 : i = 63
  · subst h63; simp [hbit63]
  · have hzero : Nat.testBit 9223372036854775808 i = false := by
      change (2 ^ 63).testBit i = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h63)
    simp [hzero]

theorem ratToF64_neg_eq_fpNeg {num den : Nat} (hn : 0 < num) (hd : 0 < den) :
    ratToF64 true num den = fpNeg64 (ratToF64 false num den) := by
  have hb := ratToF64_q_bounds hn hd
  unfold ratToF64
  dsimp only at hb ⊢
  rw [packF64FromRounded_sign true]
  simp only [↓reduceIte]
  exact sign_or_eq_fpNeg64 (packF64FromRounded_msb_false hb.1 hb.2)

/-! ## 2. Exact Equivalence `decToF64 = ratToF64` -/

private theorem ten_pow_log10_le {m : Nat} (hm : 0 < m) : 10 ^ log10 m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [log10]; simp [hlt]; omega
    · rw [log10]; simp only [hlt, ↓reduceDIte]
      have hrec := ih (n / 10) (by omega) (by omega)
      rw [Nat.add_comm, Nat.pow_succ]; omega

private theorem lt_ten_pow_log10_succ (m : Nat) : m < 10 ^ (log10 m + 1) := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [log10]; simp [hlt]
    · rw [log10]; simp only [hlt, ↓reduceDIte]
      have hrec := ih (n / 10) (by omega)
      rw [show 1 + log10 (n / 10) + 1 = (log10 (n / 10) + 1) + 1 by omega, Nat.pow_succ]; omega

private theorem ten_pow_310_gt_two_pow_1024 : 2 ^ 1024 < 10 ^ 310 := by decide +kernel
private theorem ten_pow_325_gt_two_pow_1076 : 2 ^ 1076 < 10 ^ 325 := by decide +kernel

private theorem ratToF64_of_ge_pow1024 (neg : Bool) {num den : Nat} (hnp : 0 < num) (hdp : 0 < den)
    (hbig : den * 2 ^ 1024 ≤ num) :
    ratToF64 neg num den = (if neg then 0x8000000000000000#64 else 0#64) ||| f64PosInf := by
  have he2 : 1024 ≤ ratLog2 num den := by
    have h := isRatLog2_ratLog2 hnp hdp
    unfold IsRatLog2 at h
    by_cases h0 : ratLog2 num den ≥ 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hlt : ratLog2 num den < 1024
      · have hle : (ratLog2 num den).toNat + 1 ≤ 1024 := by clear hbig h; omega
        have hmul := Nat.mul_le_mul_left den (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        exact absurd (Nat.lt_of_lt_of_le h.2 hmul) (Nat.not_lt_of_ge hbig)
      · clear hbig h; omega
    · simp only [h0, ↓reduceIte] at h
      have h1 : num ≤ num * 2 ^ ((-(ratLog2 num den)).toNat - 1) :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have h2 : den ≤ den * 2 ^ 1024 := Nat.le_mul_of_pos_right den (@Nat.pow_pos 2 1024 (by decide))
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h2 hbig) (Nat.lt_of_le_of_lt h1 h.2)) (Nat.lt_irrefl _)
  clear hbig
  dsimp only [ratToF64, packF64FromRounded]
  have hnotlt : ¬(ratLog2 num den < -1022) := by omega
  simp only [hnotlt, ↓reduceIte]
  by_cases hq : rneQuot (scaleByPow2 num den (max (-1074) (ratLog2 num den - 52))).1
                       (scaleByPow2 num den (max (-1074) (ratLog2 num den - 52))).2 == 1 <<< 53
  · simp only [hq, ↓reduceIte, show (ratLog2 num den + 1024).toNat ≥ 2047 by omega]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte, show (ratLog2 num den + 1023).toNat ≥ 2047 by omega]

private theorem decToF64_zero_bits (neg : Bool) :
    packF64 neg 0 0 =
      if neg then 0x8000000000000000#64 else 0#64 := by
  cases neg <;> rfl

private theorem decToF64_inf_bits (neg : Bool) :
    packF64 neg 0x7ff 0 =
      (if neg then 0x8000000000000000#64 else 0#64) ||| f64PosInf := by
  cases neg <;> rfl

private theorem decToF64_minNorm_bits (neg : Bool) :
    packF64 neg 1 0 =
      (if neg then 0x8000000000000000#64 else 0#64) ||| (1#64 <<< 52) := by
  cases neg <;> rfl

private theorem decToF64_subnormal_bits (neg : Bool) {q : Nat} (hq : q < 2 ^ 52) :
    packF64 neg 0 q =
      (if neg then 0x8000000000000000#64 else 0#64) ||| BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq
  unfold packF64
  have hq64 : q < 2 ^ 64 := Nat.lt_trans hq (by decide)
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_or, BitVec.toNat_append,
      BitVec.toNat_ofBool, Bool.toNat_false, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.zero_shiftLeft, Nat.zero_or, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq64]
  · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_append, BitVec.toNat_ofBool,
      Bool.toNat_true, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq64]
    rfl

private theorem decToF64_normal_bits (neg : Bool) {expBiased sig : Nat}
    (hexp : expBiased < 2 ^ 11) (hsig : sig < 2 ^ 52) :
    packF64 neg expBiased sig =
      ((if neg then 0x8000000000000000#64 else 0#64) |||
        (BitVec.ofNat 64 expBiased <<< 52)) ||| BitVec.ofNat 64 sig := by
  apply BitVec.eq_of_toNat_eq
  unfold packF64
  have hexp64 : expBiased < 2 ^ 64 := Nat.lt_trans hexp (by decide)
  have hsig64 : sig < 2 ^ 64 := Nat.lt_trans hsig (by decide)
  have h11 : 2 ^ 11 * 2 ^ 52 = 2 ^ 63 := by rw [← Nat.pow_add]
  have hshift_63 : expBiased * 2 ^ 52 < 2 ^ 63 := by
    have := Nat.mul_lt_mul_of_pos_right hexp (by decide : 0 < 2 ^ 52)
    omega
  have hshift_lt : expBiased * 2 ^ 52 < 2 ^ 64 :=
    Nat.lt_trans hshift_63 (by decide)
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_or, BitVec.toNat_append,
      BitVec.toNat_ofBool, Bool.toNat_false, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.zero_mul, Nat.zero_or, Nat.zero_mod, Nat.mod_eq_of_lt hexp, Nat.mod_eq_of_lt hexp64,
      Nat.mod_eq_of_lt hsig, Nat.mod_eq_of_lt hsig64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hshift_lt]
  · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_append, BitVec.toNat_ofBool,
      Bool.toNat_true, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.mod_eq_of_lt hexp, Nat.mod_eq_of_lt hexp64, Nat.mod_eq_of_lt hsig,
      Nat.mod_eq_of_lt hsig64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hshift_lt]
    apply congrArg (· ||| sig)
    rw [show (1 * 2 ^ 11 ||| expBiased) * 2 ^ 52 = (2 ^ 11 + expBiased) * 2 ^ 52 by
      rw [mul_two_pow_or_eq_add hexp, Nat.one_mul]]
    rw [show 0x8000000000000000 % 2 ^ 64 = 1 * 2 ^ 63 by omega]
    rw [mul_two_pow_or_eq_add hshift_63, Nat.add_mul, Nat.one_mul, h11]

private theorem packF64FromRounded_eq_packF64 (neg : Bool) (e2 : Int) (q : Nat)
    (hsub : e2 < -1022 → q ≤ 2 ^ 52) (hnorm : ¬ e2 < -1022 → q ≤ 2 ^ 53) :
    (if e2 < -1022 then
      if q == (1 <<< 52) then packF64 neg 1 0
      else packF64 neg 0 q
    else
      let (expBiased, sig) :=
        if q == (1 <<< 53) then ((e2 + 1024).toNat, 0)
        else ((e2 + 1023).toNat, q - (1 <<< 52))
      if expBiased ≥ 2047 then packF64 neg 0x7ff 0
      else packF64 neg expBiased sig) = packF64FromRounded neg e2 q := by
  unfold packF64FromRounded
  dsimp only
  by_cases hlt : e2 < -1022
  · simp only [hlt, ↓reduceIte]
    by_cases hqEq : (q == (1 <<< 52)) = true
    · simp only [hqEq, ↓reduceIte, decToF64_minNorm_bits]
    · simp only [Bool.not_eq_true] at hqEq
      simp only [hqEq, Bool.false_eq_true, ↓reduceIte]
      have hqLt : q < 2 ^ 52 := by
        have := hsub hlt
        simp only [beq_eq_false_iff_ne] at hqEq
        have h52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
        omega
      exact decToF64_subnormal_bits neg hqLt
  · simp only [hlt, ↓reduceIte]
    let es : Nat × Nat :=
      if q == (1 <<< 53) then ((e2 + 1024).toNat, 0)
      else ((e2 + 1023).toNat, q - (1 <<< 52))
    have hsigLt : es.2 < 2 ^ 52 := by
      dsimp only [es]
      by_cases hqEq : (q == (1 <<< 53)) = true
      · simp only [hqEq, ↓reduceIte]; decide
      · simp only [Bool.not_eq_true] at hqEq
        simp only [hqEq, Bool.false_eq_true, ↓reduceIte]
        have := hnorm hlt
        simp only [beq_eq_false_iff_ne] at hqEq
        have h52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
        have h53 : (1 <<< 53 : Nat) = 2 ^ 53 := by decide
        omega
    by_cases hexpGe : es.1 ≥ 2047
    · dsimp only [es] at hexpGe
      simp only [hexpGe, ↓reduceIte, decToF64_inf_bits]
    · have hexpLt : es.1 < 2 ^ 11 := by omega
      dsimp only [es] at hexpGe hexpLt hsigLt
      simp only [hexpGe, ↓reduceIte]
      exact decToF64_normal_bits neg hexpLt hsigLt

theorem decToF64_eq_ratToF64 (neg : Bool) {m : Nat} (hm : 0 < m) (e10 : Int) :
    decToF64 neg m e10 =
      if e10 ≥ 0 then ratToF64 neg (m * 10 ^ e10.toNat) 1
      else ratToF64 neg m (10 ^ (-e10).toNat) := by
  unfold decToF64
  dsimp only
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  simp only [hm0, Bool.false_eq_true, ↓reduceIte]
  by_cases hhi : Int.ofNat (log10 m) + e10 ≥ 310
  · simp only [hhi, ↓reduceIte, decToF64_inf_bits]
    have hhi' : (log10 m : Int) + e10 ≥ 310 := hhi
    by_cases he : e10 ≥ 0
    · simp only [he, ↓reduceIte]
      refine (ratToF64_of_ge_pow1024 neg (Nat.mul_pos hm (Nat.pow_pos (by decide : 0 < 10))) (by decide) ?_).symm
      have h1 := ten_pow_log10_le hm
      have h2 : 10 ^ 310 ≤ 10 ^ (log10 m + e10.toNat) :=
        @Nat.pow_le_pow_right 10 (by decide) 310 (log10 m + e10.toNat) (by omega)
      rw [Nat.pow_add] at h2
      have h3 : 10 ^ log10 m * 10 ^ e10.toNat ≤ m * 10 ^ e10.toNat := Nat.mul_le_mul_right _ h1
      have h4 : 2 ^ 1024 ≤ m * 10 ^ e10.toNat :=
        Nat.le_trans (Nat.le_of_lt ten_pow_310_gt_two_pow_1024) (Nat.le_trans h2 h3)
      simpa only [Nat.one_mul] using h4
    · simp only [he, ↓reduceIte]
      refine (ratToF64_of_ge_pow1024 neg hm (Nat.pow_pos (by decide)) ?_).symm
      have h1 := ten_pow_log10_le hm
      have h2 : 10 ^ ((-e10).toNat + 310) ≤ 10 ^ log10 m := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_add] at h2
      have h3 : 10 ^ (-e10).toNat * 2 ^ 1024 ≤ 10 ^ (-e10).toNat * 10 ^ 310 :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt ten_pow_310_gt_two_pow_1024)
      exact Nat.le_trans h3 (Nat.le_trans h2 h1)
  · simp only [hhi, ↓reduceIte]
    by_cases hlo : Int.ofNat (log10 m) + e10 ≤ -326
    · simp only [hlo, ↓reduceIte, decToF64_zero_bits]
      have hlo' : (log10 m : Int) + e10 ≤ -326 := hlo
      have he_neg : ¬(e10 ≥ 0) := by omega
      simp only [he_neg, ↓reduceIte]
      have hlt_small : m * 2 ^ 1076 < 10 ^ (-e10).toNat := by
        have h1 := lt_ten_pow_log10_succ m
        have h2 : 10 ^ (log10 m + 1 + 325) ≤ 10 ^ (-e10).toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_add] at h2
        have h3 : m * 2 ^ 1076 < 10 ^ (log10 m + 1) * 10 ^ 325 :=
          Nat.mul_lt_mul'' h1 ten_pow_325_gt_two_pow_1076
        exact Nat.lt_of_lt_of_le h3 h2
      have he2_lt : ratLog2 m (10 ^ (-e10).toNat) < -1075 := by
        have h := isRatLog2_ratLog2 hm (@Nat.pow_pos 10 (-e10).toNat (by decide))
        unfold IsRatLog2 at h
        by_cases h0 : ratLog2 m (10 ^ (-e10).toNat) ≥ 0
        · simp only [h0, ↓reduceIte] at h
          have hle1 : 10 ^ (-e10).toNat ≤ 10 ^ (-e10).toNat * 2 ^ (ratLog2 m (10 ^ (-e10).toNat)).toNat :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
          have hle2 : m ≤ m * 2 ^ 1076 := Nat.le_mul_of_pos_right m (@Nat.pow_pos 2 1076 (by decide))
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hle1 h.1) (Nat.lt_of_le_of_lt hle2 hlt_small)) (Nat.lt_irrefl _)
        · simp only [h0, ↓reduceIte] at h
          by_cases hge : -1075 ≤ ratLog2 m (10 ^ (-e10).toNat)
          · have hle : (-ratLog2 m (10 ^ (-e10).toNat)).toNat ≤ 1076 := by omega
            have hmul := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
            exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h.1 hmul) hlt_small) (Nat.lt_irrefl _)
          · omega
      have hsc_eq : scaleByPow2 m (10 ^ (-e10).toNat) (max (-1074) (ratLog2 m (10 ^ (-e10).toNat) - 52)) =
          (m * 2 ^ 1074, 10 ^ (-e10).toNat) := by
        rw [show max (-1074) (ratLog2 m (10 ^ (-e10).toNat) - 52) = -1074 by omega]
        unfold scaleByPow2
        have hneg1074 : ¬((-1074 : Int) ≥ 0) := by decide
        simp only [hneg1074, ↓reduceIte]
        have h1074 : (-(-1074 : Int)).toNat = 1074 := rfl
        rw [Nat.shiftLeft_eq, h1074]
      have hq0 : rneQuot (m * 2 ^ 1074) (10 ^ (-e10).toNat) = 0 := by
        apply rneQuot_eq_of_isRneQuot (Nat.pow_pos (by decide))
        unfold IsRneQuot; simp only [↓reduceIte]
        have h2 : 2 * (m * 2 ^ 1074) ≤ m * 2 ^ 1076 := by
          have : 2 * 2 ^ 1074 ≤ 2 ^ 1076 := by decide +kernel
          rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left m this
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt h2 hlt_small)
      dsimp only [ratToF64]
      rw [hsc_eq, hq0]
      unfold packF64FromRounded
      have hlt1022 : ratLog2 m (10 ^ (-e10).toNat) < -1022 := by omega
      have h052 : (0 == 1 <<< 52) = false := rfl
      simp only [hlt1022, h052, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
    · simp only [hlo, ↓reduceIte]
      by_cases he : e10 ≥ 0
      · simp only [he, ↓reduceIte]
        have hb := ratToF64_q_bounds
          (Nat.mul_pos hm (@Nat.pow_pos 10 e10.toNat (by decide))) (by decide : 0 < 1)
        exact packF64FromRounded_eq_packF64 neg _ _ hb.1 (fun h => (hb.2 h).2)
      · simp only [he, ↓reduceIte]
        have hb := ratToF64_q_bounds hm (@Nat.pow_pos 10 (-e10).toNat (by decide))
        exact packF64FromRounded_eq_packF64 neg _ _ hb.1 (fun h => (hb.2 h).2)

theorem decToF64_zero (neg : Bool) (e10 : Int) :
    decToF64 neg 0 e10 = if neg then 0x8000000000000000#64 else 0#64 := by
  unfold decToF64; cases neg <;> rfl

theorem decToF64_neg_eq_fpNeg (neg : Bool) (m : Nat) (e10 : Int) :
    decToF64 neg m e10 =
      if neg then fpNeg64 (decToF64 false m e10) else decToF64 false m e10 := by
  cases neg
  · simp
  · simp only [↓reduceIte]
    by_cases hm : m = 0
    · subst hm; simp [decToF64_zero, fpNeg64, fpNeg, fpFormat64, FpFormat.width]
    · have hpos : 0 < m := by omega
      rw [decToF64_eq_ratToF64 true hpos e10, decToF64_eq_ratToF64 false hpos e10]
      by_cases he : e10 ≥ 0
      · simp only [he, ↓reduceIte]
        exact ratToF64_neg_eq_fpNeg (Nat.mul_pos hpos (Nat.pow_pos (by decide))) (by decide)
      · simp only [he, ↓reduceIte]
        exact ratToF64_neg_eq_fpNeg hpos (Nat.pow_pos (by decide))

theorem decToF64_scale10 (neg : Bool) (m k : Nat) (e10 : Int) :
    decToF64 neg (m * 10 ^ k) (e10 - (k : Int)) = decToF64 neg m e10 := by
  by_cases hm : m = 0
  · subst hm; simp [decToF64_zero]
  · have hpos : 0 < m := by omega
    have hpow : 0 < 10 ^ k := Nat.pow_pos (by decide)
    rw [decToF64_eq_ratToF64 neg (Nat.mul_pos hpos hpow), decToF64_eq_ratToF64 neg hpos]
    by_cases he : e10 ≥ 0
    · by_cases hek : e10 - (k : Int) ≥ 0
      · simp only [he, hek, ↓reduceIte]
        rw [Nat.mul_assoc, ← Nat.pow_add, show k + (e10 - (k : Int)).toNat = e10.toNat by omega]
      · simp only [he, hek, ↓reduceIte]
        have hk : k = e10.toNat + (-(e10 - (k : Int))).toNat := by omega
        have hpow_eq : 10 ^ k = 10 ^ e10.toNat * 10 ^ (-(e10 - (k : Int))).toNat := by
          conv => lhs; rw [hk]
          exact Nat.pow_add 10 _ _
        rw [hpow_eq, ← Nat.mul_assoc]
        have hsc := ratToF64_scale neg (Nat.mul_pos hpos (Nat.pow_pos (by decide : 0 < 10) (n := e10.toNat)))
          (by decide : 0 < 1) (Nat.pow_pos (by decide : 0 < 10) (n := (-(e10 - (k : Int))).toNat))
        rw [Nat.one_mul] at hsc
        exact hsc
    · have hek : ¬(e10 - (k : Int) ≥ 0) := by omega
      simp only [he, hek, ↓reduceIte]
      have hk : (-(e10 - (k : Int))).toNat = (-e10).toNat + k := by omega
      rw [hk, Nat.pow_add]
      exact ratToF64_scale neg hpos (Nat.pow_pos (by decide)) hpow

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
