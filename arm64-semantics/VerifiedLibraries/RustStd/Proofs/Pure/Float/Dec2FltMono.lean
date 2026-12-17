/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltCore
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltRel

/-!
# Order Monotonicity of IEEE-754 Binary64 Rounding (`Dec2FltMono`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**: Monotonicity lemmas `rneQuot_mono`, `ratLog2_mono`, `ratToF64_mono`, and
  `decToF64_mono`, used for the Eisel-Lemire `many_digits` sandwich proof and `DecimalSeq` rounding.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

theorem rneQuot_mono {p1 d1 p2 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hle : p1 * d2 ≤ p2 * d1) : rneQuot p1 d1 ≤ rneQuot p2 d2 := by
  have h1 := isRneQuot_rneQuot (p := p1) hd1
  have h2 := isRneQuot_rneQuot (p := p2) hd2
  by_cases hgt : rneQuot p2 d2 < rneQuot p1 d1
  · exfalso
    have hq1_pos : rneQuot p1 d1 ≠ 0 := by omega
    unfold IsRneQuot at h1 h2
    simp only [hq1_pos, ↓reduceIte] at h1
    have hmul : 2 * p1 * d2 ≤ 2 * p2 * d1 := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hle
    by_cases hq2 : rneQuot p2 d2 = 0
    · simp only [hq2, ↓reduceIte] at h2
      have h2m : 2 * p2 * d1 ≤ d1 * d2 := by
        rw [Nat.mul_comm d1 d2]; exact Nat.mul_le_mul_right d1 h2
      by_cases hev : rneQuot p1 d1 % 2 = 0
      · simp only [hev, ↓reduceIte] at h1
        have h1m : (2 * rneQuot p1 d1 - 1) * (d1 * d2) ≤ 2 * p1 * d2 := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right d2 h1.1
        have h3 : 3 * (d1 * d2) ≤ (2 * rneQuot p1 d1 - 1) * (d1 * d2) :=
          Nat.mul_le_mul_right (d1 * d2) (by omega)
        have hpos : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
        omega
      · simp only [hev, ↓reduceIte] at h1
        have h1m : (2 * rneQuot p1 d1 - 1) * (d1 * d2) < 2 * p1 * d2 := by
          rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h1.1 hd2
        have hge : d1 * d2 ≤ (2 * rneQuot p1 d1 - 1) * (d1 * d2) := by
          simpa [Nat.one_mul] using Nat.mul_le_mul_right (d1 * d2) (show 1 ≤ 2 * rneQuot p1 d1 - 1 by omega)
        omega
    · simp only [hq2, ↓reduceIte] at h2
      by_cases hdiff : rneQuot p2 d2 + 1 = rneQuot p1 d1
      · have h2eq : 2 * rneQuot p1 d1 - 1 = 2 * rneQuot p2 d2 + 1 := by omega
        rw [h2eq] at h1
        by_cases hev2 : rneQuot p2 d2 % 2 = 0
        · have hev1 : ¬(rneQuot p1 d1 % 2 = 0) := by omega
          simp only [hev2, ↓reduceIte] at h2; simp only [hev1, ↓reduceIte] at h1
          have h1m : (2 * rneQuot p2 d2 + 1) * (d1 * d2) < 2 * p1 * d2 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h1.1 hd2
          have h2m : 2 * p2 * d1 ≤ (2 * rneQuot p2 d2 + 1) * (d1 * d2) := by
            rw [Nat.mul_comm d1 d2, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right d1 h2.2
          omega
        · have hev1 : rneQuot p1 d1 % 2 = 0 := by omega
          simp only [hev2, ↓reduceIte] at h2; simp only [hev1, ↓reduceIte] at h1
          have h1m : (2 * rneQuot p2 d2 + 1) * (d1 * d2) ≤ 2 * p1 * d2 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right d2 h1.1
          have h2m : 2 * p2 * d1 < (2 * rneQuot p2 d2 + 1) * (d1 * d2) := by
            rw [Nat.mul_comm d1 d2, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h2.2 hd1
          omega
      · have hstrict : (2 * rneQuot p2 d2 + 1) * (d1 * d2) < (2 * rneQuot p1 d1 - 1) * (d1 * d2) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hd1 hd2)
        by_cases hev1 : rneQuot p1 d1 % 2 = 0 <;> by_cases hev2 : rneQuot p2 d2 % 2 = 0 <;>
          simp only [hev1, hev2, ↓reduceIte] at h1 h2
        · have h1m : (2 * rneQuot p1 d1 - 1) * (d1 * d2) ≤ 2 * p1 * d2 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right d2 h1.1
          have h2m : 2 * p2 * d1 ≤ (2 * rneQuot p2 d2 + 1) * (d1 * d2) := by
            rw [Nat.mul_comm d1 d2, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right d1 h2.2
          omega
        · have h1m : (2 * rneQuot p1 d1 - 1) * (d1 * d2) ≤ 2 * p1 * d2 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right d2 h1.1
          have h2m : 2 * p2 * d1 < (2 * rneQuot p2 d2 + 1) * (d1 * d2) := by
            rw [Nat.mul_comm d1 d2, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h2.2 hd1
          omega
        · have h1m : (2 * rneQuot p1 d1 - 1) * (d1 * d2) < 2 * p1 * d2 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h1.1 hd2
          have h2m : 2 * p2 * d1 ≤ (2 * rneQuot p2 d2 + 1) * (d1 * d2) := by
            rw [Nat.mul_comm d1 d2, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right d1 h2.2
          omega
        · have h1m : (2 * rneQuot p1 d1 - 1) * (d1 * d2) < 2 * p1 * d2 := by
            rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h1.1 hd2
          have h2m : 2 * p2 * d1 < (2 * rneQuot p2 d2 + 1) * (d1 * d2) := by
            rw [Nat.mul_comm d1 d2, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h2.2 hd1
          omega
  · omega

theorem ratLog2_mono {n1 d1 n2 d2 : Nat} (hn1 : 0 < n1) (hd1 : 0 < d1)
    (hn2 : 0 < n2) (hd2 : 0 < d2) (hle : n1 * d2 ≤ n2 * d1) :
    ratLog2 n1 d1 ≤ ratLog2 n2 d2 := by
  have h1 := isRatLog2_ratLog2 hn1 hd1
  have h2 := isRatLog2_ratLog2 hn2 hd2
  by_cases hgt : ratLog2 n2 d2 < ratLog2 n1 d1
  · exfalso
    unfold IsRatLog2 at h1 h2
    by_cases he2 : ratLog2 n2 d2 ≥ 0
    · have he1 : ratLog2 n1 d1 ≥ 0 := by omega
      simp only [he1, ↓reduceIte] at h1; simp only [he2, ↓reduceIte] at h2
      have hpow : 2 ^ ((ratLog2 n2 d2).toNat + 1) ≤ 2 ^ (ratLog2 n1 d1).toNat :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have ha : d1 * d2 * 2 ^ ((ratLog2 n2 d2).toNat + 1) ≤ d1 * d2 * 2 ^ (ratLog2 n1 d1).toNat :=
        Nat.mul_le_mul_left _ hpow
      have hb : d1 * 2 ^ (ratLog2 n1 d1).toNat * d2 ≤ n1 * d2 := Nat.mul_le_mul_right d2 h1.1
      have hc : n2 * d1 < d2 * 2 ^ ((ratLog2 n2 d2).toNat + 1) * d1 := Nat.mul_lt_mul_of_pos_right h2.2 hd1
      rw [Nat.mul_right_comm d1 _ d2] at hb
      rw [Nat.mul_right_comm d2 _ d1, Nat.mul_comm d2 d1] at hc
      omega
    · by_cases he1 : ratLog2 n1 d1 ≥ 0
      · simp only [he1, ↓reduceIte] at h1; simp only [he2, ↓reduceIte] at h2
        have h1' : d1 ≤ n1 := Nat.le_trans (Nat.le_mul_of_pos_right d1 (Nat.pow_pos (by decide))) h1.1
        have h2' : n2 < d2 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n2 (Nat.pow_pos (by decide))) h2.2
        have ha : d1 * d2 ≤ n1 * d2 := Nat.mul_le_mul_right d2 h1'
        have hb : n2 * d1 < d2 * d1 := Nat.mul_lt_mul_of_pos_right h2' hd1
        rw [Nat.mul_comm d2 d1] at hb; omega
      · simp only [he1, ↓reduceIte] at h1; simp only [he2, ↓reduceIte] at h2
        have hpow : 2 ^ (-ratLog2 n1 d1).toNat ≤ 2 ^ ((-ratLog2 n2 d2).toNat - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have ha : d1 * d2 ≤ n1 * 2 ^ (-ratLog2 n1 d1).toNat * d2 := Nat.mul_le_mul_right d2 h1.1
        have hb : n1 * d2 * 2 ^ (-ratLog2 n1 d1).toNat ≤ n2 * d1 * 2 ^ ((-ratLog2 n2 d2).toNat - 1) :=
          Nat.mul_le_mul hle hpow
        have hc : n2 * 2 ^ ((-ratLog2 n2 d2).toNat - 1) * d1 < d2 * d1 := Nat.mul_lt_mul_of_pos_right h2.2 hd1
        rw [Nat.mul_right_comm n1 _ d2] at ha
        rw [Nat.mul_right_comm n2 _ d1, Nat.mul_comm d2 d1] at hc
        omega
  · omega

theorem ratToF64_mono {n1 d1 n2 d2 : Nat} (hn1 : 0 < n1) (hd1 : 0 < d1)
    (hn2 : 0 < n2) (hd2 : 0 < d2) (hle : n1 * d2 ≤ n2 * d1) :
    (ratToF64 false n1 d1).toNat ≤ (ratToF64 false n2 d2).toNat := by
  have he_le := ratLog2_mono hn1 hd1 hn2 hd2 hle
  have hb1 := ratToF64_q_bounds hn1 hd1
  have hb2 := ratToF64_q_bounds hn2 hd2
  unfold ratToF64
  dsimp only at hb1 hb2 ⊢
  by_cases he1 : ratLog2 n1 d1 < -1022
  · rw [packF64FromRounded_toNat_subnormal he1 (hb1.1 he1)]
    by_cases he2 : ratLog2 n2 d2 < -1022
    · rw [packF64FromRounded_toNat_subnormal he2 (hb2.1 he2)]
      rw [show max (-1074) (ratLog2 n1 d1 - 52) = -1074 by omega,
          show max (-1074) (ratLog2 n2 d2 - 52) = -1074 by omega]
      unfold scaleByPow2
      have hneg : ¬((-1074 : Int) ≥ 0) := by decide
      simp only [hneg, ↓reduceIte]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      apply rneQuot_mono hd1 hd2
      rw [Nat.mul_right_comm n1, Nat.mul_right_comm n2]
      exact Nat.mul_le_mul_right _ hle
    · rw [packF64FromRounded_toNat_normal he2 (hb2.2 he2).1 (hb2.2 he2).2]
      have hq1 := hb1.1 he1
      have h1 : 1 ≤ (ratLog2 n2 d2 + 1023).toNat := by omega
      have hmul : 2 ^ 52 ≤ (ratLog2 n2 d2 + 1023).toNat * 2 ^ 52 := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ 52) h1
      have hinf : 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.le_mul_of_pos_left _ (by decide)
      exact Nat.le_min.mpr ⟨Nat.le_trans hq1 hinf, Nat.le_trans hq1 (Nat.le_trans hmul (Nat.le_add_right _ _))⟩
  · have he2 : ¬(ratLog2 n2 d2 < -1022) := by omega
    rw [packF64FromRounded_toNat_normal he1 (hb1.2 he1).1 (hb1.2 he1).2,
        packF64FromRounded_toNat_normal he2 (hb2.2 he2).1 (hb2.2 he2).2]
    have hstep :
        (ratLog2 n1 d1 + 1023).toNat * 2 ^ 52 +
          (rneQuot (scaleByPow2 n1 d1 (max (-1074) (ratLog2 n1 d1 - 52))).1
                   (scaleByPow2 n1 d1 (max (-1074) (ratLog2 n1 d1 - 52))).2 - 2 ^ 52) ≤
        (ratLog2 n2 d2 + 1023).toNat * 2 ^ 52 +
          (rneQuot (scaleByPow2 n2 d2 (max (-1074) (ratLog2 n2 d2 - 52))).1
                   (scaleByPow2 n2 d2 (max (-1074) (ratLog2 n2 d2 - 52))).2 - 2 ^ 52) := by
      by_cases heq : ratLog2 n1 d1 = ratLog2 n2 d2
      · rw [heq]
        have hq_le :
            rneQuot (scaleByPow2 n1 d1 (max (-1074) (ratLog2 n2 d2 - 52))).1
                    (scaleByPow2 n1 d1 (max (-1074) (ratLog2 n2 d2 - 52))).2 ≤
            rneQuot (scaleByPow2 n2 d2 (max (-1074) (ratLog2 n2 d2 - 52))).1
                    (scaleByPow2 n2 d2 (max (-1074) (ratLog2 n2 d2 - 52))).2 := by
          unfold scaleByPow2
          by_cases hs : max (-1074) (ratLog2 n2 d2 - 52) ≥ 0
          · simp only [hs, ↓reduceIte, Nat.shiftLeft_eq]
            apply rneQuot_mono (Nat.mul_pos hd1 (Nat.pow_pos (by decide))) (Nat.mul_pos hd2 (Nat.pow_pos (by decide)))
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hle
          · simp only [hs, ↓reduceIte, Nat.shiftLeft_eq]
            apply rneQuot_mono hd1 hd2
            rw [Nat.mul_right_comm n1, Nat.mul_right_comm n2]; exact Nat.mul_le_mul_right _ hle
        exact Nat.add_le_add_left (Nat.sub_le_sub_right hq_le _) _
      · have hlt : (ratLog2 n1 d1 + 1023).toNat + 1 ≤ (ratLog2 n2 d2 + 1023).toNat := by omega
        have hmul : ((ratLog2 n1 d1 + 1023).toNat + 1) * 2 ^ 52 ≤ (ratLog2 n2 d2 + 1023).toNat * 2 ^ 52 :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hq1 := (hb1.2 he1).2
        have hsub : rneQuot (scaleByPow2 n1 d1 (max (-1074) (ratLog2 n1 d1 - 52))).1
                            (scaleByPow2 n1 d1 (max (-1074) (ratLog2 n1 d1 - 52))).2 - 2 ^ 52 ≤ 2 ^ 52 := by
          have h253 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
          omega
        exact Nat.le_trans (Nat.add_le_add_left hsub _) (Nat.le_trans hmul (Nat.le_add_right _ _))
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) hstep⟩

theorem decToF64_mono {m1 m2 : Nat} {e1 e2 : Int} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hle : (if e1 ≥ 0 then m1 * 10 ^ e1.toNat else m1) * (if e2 ≥ 0 then 1 else 10 ^ (-e2).toNat) ≤
           (if e2 ≥ 0 then m2 * 10 ^ e2.toNat else m2) * (if e1 ≥ 0 then 1 else 10 ^ (-e1).toNat)) :
    (decToF64 false m1 e1).toNat ≤ (decToF64 false m2 e2).toNat := by
  rw [decToF64_eq_ratToF64 false hm1 e1, decToF64_eq_ratToF64 false hm2 e2]
  by_cases h1 : e1 ≥ 0 <;> by_cases h2 : e2 ≥ 0 <;> simp only [h1, h2, ↓reduceIte] at hle ⊢
  · exact ratToF64_mono (Nat.mul_pos hm1 (Nat.pow_pos (by decide))) (by decide)
      (Nat.mul_pos hm2 (Nat.pow_pos (by decide))) (by decide) hle
  · exact ratToF64_mono (Nat.mul_pos hm1 (Nat.pow_pos (by decide))) (by decide)
      hm2 (Nat.pow_pos (by decide)) hle
  · exact ratToF64_mono hm1 (Nat.pow_pos (by decide))
      (Nat.mul_pos hm2 (Nat.pow_pos (by decide))) (by decide) hle
  · exact ratToF64_mono hm1 (Nat.pow_pos (by decide)) hm2 (Nat.pow_pos (by decide)) hle

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
