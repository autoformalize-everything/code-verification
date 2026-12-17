/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltCore
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltRel

/-!
# Hardware Dyadic Rounding and `ucvtf` Bridge (`Dec2FltDyadic`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. `roundDyadic_rne_eq_ratToF64_div`: links ARM64 `roundDyadic fpFormat64 .RNE` to `ratToF64`.
  2. `evalIntToFp64_64_unpack`: exact unpacking of unsigned `ucvtf` on integers `m ≤ 2^53`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

open PureFp

private theorem ratLog2_of_div_shift {num den : Nat} {exp2 : Int} (hden : 0 < den)
    (hdiv : 0 < num / den) :
    (if exp2 ≥ 0 then ratLog2 (num * 2 ^ exp2.toNat) den else ratLog2 num (den * 2 ^ (-exp2).toNat)) =
      exp2 + (Nat.log2 (num / den) : Int) := by
  have hnum : 0 < num := by
    have := Nat.div_add_mod num den; have := Nat.mul_pos hden hdiv; omega
  have h1 := two_pow_log2_le (Nat.ne_of_gt hdiv)
  have h2 := lt_two_pow_log2_succ (Nat.ne_of_gt hdiv)
  have hdm := Nat.div_add_mod num den
  have hml := Nat.mod_lt num hden
  have hlo : den * 2 ^ Nat.log2 (num / den) ≤ num := by
    have := Nat.mul_le_mul_left den h1; omega
  have hhi : num < den * 2 ^ (Nat.log2 (num / den) + 1) := by
    have hsucc : num / den + 1 ≤ 2 ^ (Nat.log2 (num / den) + 1) := h2
    have hmul := Nat.mul_le_mul_left den hsucc
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  by_cases hexp : exp2 ≥ 0
  · simp only [hexp, ↓reduceIte]
    apply ratLog2_eq_of_isRatLog2 (Nat.mul_pos hnum (Nat.pow_pos (by decide))) hden
    unfold IsRatLog2
    have he0 : exp2 + (Nat.log2 (num / den) : Int) ≥ 0 := by omega
    simp only [he0, ↓reduceIte]
    have hpow1 : (exp2 + (Nat.log2 (num / den) : Int)).toNat = Nat.log2 (num / den) + exp2.toNat := by omega
    rw [hpow1, Nat.add_right_comm (Nat.log2 (num / den)) exp2.toNat 1,
        Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))⟩
  · simp only [hexp, ↓reduceIte]
    apply ratLog2_eq_of_isRatLog2 hnum (Nat.mul_pos hden (Nat.pow_pos (by decide)))
    unfold IsRatLog2
    by_cases he0 : exp2 + (Nat.log2 (num / den) : Int) ≥ 0
    · simp only [he0, ↓reduceIte]
      have hpow1 : (-exp2).toNat + (exp2 + (Nat.log2 (num / den) : Int)).toNat = Nat.log2 (num / den) := by omega
      have hpow2 : (-exp2).toNat + ((exp2 + (Nat.log2 (num / den) : Int)).toNat + 1) = Nat.log2 (num / den) + 1 := by omega
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, hpow1, hpow2]
      exact ⟨hlo, hhi⟩
    · simp only [he0, ↓reduceIte]
      have hpow1 : (-exp2).toNat = Nat.log2 (num / den) + (-(exp2 + (Nat.log2 (num / den) : Int))).toNat := by omega
      have hpow2 : (-exp2).toNat = (Nat.log2 (num / den) + 1) + ((-(exp2 + (Nat.log2 (num / den) : Int))).toNat - 1) := by omega
      constructor
      · rw [hpow1, Nat.pow_add, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hlo
      · rw [hpow2, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))

private theorem and_mask_pow2_eq_mod (n k : Nat) : n &&& ((1 <<< k) - 1) = n % 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem rshift_rne_eq_rneQuot {num den r : Nat} (hden : 0 < den) (hr : 1 ≤ r) :
    let sig := num / den
    let q := sig >>> r
    let rBit := ((sig >>> (r - 1)) &&& 1) != 0
    let sBit := ((sig &&& ((1 <<< (r - 1)) - 1)) != 0) || (num % den != 0)
    (if (rBit && (sBit || ((q &&& 1) != 0))) then q + 1 else q) = rneQuot num (den * 2 ^ r) := by
  dsimp only
  let sig := num / den
  let half := 2 ^ (r - 1)
  have h2r : 2 ^ r = 2 * half := by
    have : r = (r - 1) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hhalf_pos : 0 < half := Nat.pow_pos (by decide)
  have h2r_pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hq_eq : sig >>> r = num / (den * 2 ^ r) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hrem_eq : num % (den * 2 ^ r) = (sig % 2 ^ r) * den + num % den := by
    have h1 := Nat.div_add_mod num (den * 2 ^ r)
    have h2 := Nat.div_add_mod num den
    have h3 := Nat.div_add_mod sig (2 ^ r)
    have h4 : num / (den * 2 ^ r) = sig / 2 ^ r := by rw [Nat.div_div_eq_div_mul]
    have hmul : den * 2 ^ r * (sig / 2 ^ r) + (sig % 2 ^ r) * den = den * (num / den) := by
      calc den * 2 ^ r * (sig / 2 ^ r) + (sig % 2 ^ r) * den
          = den * (2 ^ r * (sig / 2 ^ r) + sig % 2 ^ r) := by rw [Nat.mul_assoc, Nat.mul_comm (sig % 2 ^ r) den, ← Nat.mul_add]
        _ = den * (num / den) := by rw [h3]
    rw [h4] at h1; omega
  have hlt2_s : (sig % 2 ^ r) / half < 2 :=
    (Nat.div_lt_iff_lt_mul hhalf_pos).mpr (by rw [← h2r]; exact Nat.mod_lt _ h2r_pos)
  have hrbit_iff : (((sig >>> (r - 1)) &&& 1) != 0) = true ↔ half ≤ sig % 2 ^ r := by
    rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    have hmod_div : (sig / half) % 2 = (sig % 2 ^ r) / half := by
      have h1 := Nat.div_add_mod sig (2 ^ r)
      have h2 := Nat.div_add_mod (sig % 2 ^ r) half
      have h3 : sig = half * (2 * (sig / 2 ^ r) + (sig % 2 ^ r) / half) + (sig % 2 ^ r) % half := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm half 2, ← h2r, Nat.add_assoc, h2, h1]
      have hdiv : sig / half = 2 * (sig / 2 ^ r) + (sig % 2 ^ r) / half := by
        conv => lhs; rw [h3]
        rw [Nat.mul_add_div hhalf_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hhalf_pos), Nat.add_zero]
      rw [hdiv, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hlt2_s
    rw [hmod_div]
    have hdm_s := Nat.div_add_mod (sig % 2 ^ r) half
    have hml_s := Nat.mod_lt (sig % 2 ^ r) hhalf_pos
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro hne; have h1 : (sig % 2 ^ r) / half = 1 := by omega
      rw [h1, Nat.mul_one] at hdm_s; omega
    · intro hge
      have h1 : 1 ≤ (sig % 2 ^ r) / half := (Nat.le_div_iff_mul_le hhalf_pos).mpr (by simpa using hge)
      omega
  have hsbit_iff : (((sig &&& ((1 <<< (r - 1)) - 1)) != 0) || (num % den != 0)) = true ↔
      (sig % half ≠ 0 ∨ num % den ≠ 0) := by
    rw [and_mask_pow2_eq_mod, Bool.or_eq_true, bne_iff_ne, bne_iff_ne]
  have hodd_iff : (((sig >>> r) &&& 1) != 0) = true ↔ (num / (den * 2 ^ r)) % 2 = 1 := by
    rw [hq_eq, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    simp only [bne_iff_ne, ne_eq]; omega
  have hmod_half : (sig % (2 * half)) % half = sig % half := Nat.mod_mul_left_mod sig 2 half
  have hdm_rem := Nat.div_add_mod (sig % (2 * half)) half
  have hml_rem := Nat.mod_lt (sig % (2 * half)) hhalf_pos
  have hlt2_rem : sig % (2 * half) < 2 * half := Nat.mod_lt sig (by omega)
  have hml_d := Nat.mod_lt num hden
  unfold rneQuot
  dsimp only
  have hcond_eq :
      ((((sig >>> (r - 1)) &&& 1) != 0) &&
        ((((sig &&& ((1 <<< (r - 1)) - 1)) != 0) || (num % den != 0)) ||
          (((sig >>> r) &&& 1) != 0))) =
      (decide (2 * (num % (den * 2 ^ r)) > den * 2 ^ r) ||
        (2 * (num % (den * 2 ^ r)) == den * 2 ^ r && num / (den * 2 ^ r) % 2 == 1)) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, Bool.or_eq_true, hrbit_iff, hsbit_iff, hodd_iff,
        Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
        hrem_eq, h2r, ← hmod_half]
    have hmul_den : den * (2 * half) = 2 * (half * den) := by
      rw [Nat.mul_comm den (2 * half), Nat.mul_assoc, Nat.mul_comm half den]
    rw [hmul_den]
    constructor
    · rintro ⟨hge, (hs | hne) | hodd⟩
      · left
        have hlt_ge : half + 1 ≤ sig % (2 * half) := by
          have hq1 : 1 ≤ (sig % (2 * half)) / half :=
            (Nat.le_div_iff_mul_le hhalf_pos).mpr (by simpa using hge)
          have h1m : half ≤ half * ((sig % (2 * half)) / half) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have := Nat.mul_le_mul_right den hlt_ge
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · left
        have := Nat.mul_le_mul_right den hge; omega
      · by_cases hgt : half < sig % (2 * half) ∨ num % den > 0
        · left
          rcases hgt with hgt1 | hgt2
          · have h1 : half + 1 ≤ sig % (2 * half) := hgt1
            have := Nat.mul_le_mul_right den h1
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have := Nat.mul_le_mul_right den hge; omega
        · right
          have heq1 : sig % (2 * half) = half := by omega
          have heq2 : num % den = 0 := by omega
          rw [heq1, heq2, Nat.add_zero]; exact ⟨rfl, hodd⟩
    · rintro (hgt | ⟨heq, hodd⟩)
      · have hge : half ≤ sig % (2 * half) := by
          by_cases hlt : sig % (2 * half) < half
          · have h2 := Nat.mul_le_mul_right den (show sig % (2 * half) + 1 ≤ half from hlt)
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          · omega
        refine ⟨hge, Or.inl ?_⟩
        by_cases hne : num % den ≠ 0
        · exact Or.inr hne
        · left
          have h0 : num % den = 0 := by omega
          rw [h0, Nat.add_zero] at hgt
          have hgt_h : half < sig % (2 * half) := by
            by_cases hle : sig % (2 * half) ≤ half
            · have := Nat.mul_le_mul_right den hle; omega
            · omega
          have hdiv1 : (sig % (2 * half)) / half = 1 := by
            have h1 : 1 ≤ (sig % (2 * half)) / half := (Nat.le_div_iff_mul_le hhalf_pos).mpr (by simpa using hge)
            have h2 : (sig % (2 * half)) / half < 2 := (Nat.div_lt_iff_lt_mul hhalf_pos).mpr hlt2_rem
            omega
          rw [hdiv1, Nat.mul_one] at hdm_rem; omega
      · have hge : half ≤ sig % (2 * half) := by
          by_cases hlt : sig % (2 * half) < half
          · have h2 := Nat.mul_le_mul_right den (show sig % (2 * half) + 1 ≤ half from hlt)
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          · omega
        exact ⟨hge, Or.inr hodd⟩
  rw [hcond_eq, hq_eq]

private theorem fp64_minExp2 : fpFormat64.minExp2 = -1074 := by decide
private theorem fp64_maxExp2 : fpFormat64.maxExp2 = 971 := by decide
private theorem fp64_fracBits : fpFormat64.fracBits = 52 := rfl
private theorem fp64_bias : fpFormat64.bias = 1023 := by decide
private theorem fp64_maxExp : fpFormat64.maxExp = 2047 := by decide

private theorem packNat_eq_bv_or (b f : Nat) (hb : b < 2047) (hf : f < 2 ^ 52) :
    BitVec.ofNat 64 (fpFormat64.packNat false b f) =
      (BitVec.ofNat 64 b <<< 52) ||| BitVec.ofNat 64 f := by
  unfold FpFormat.packNat fpFormat64
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 11), Nat.mod_eq_of_lt hf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hf64 : f < 2 ^ 64 := Nat.lt_trans hf (by decide)
  have hmul64 : b * 2 ^ 52 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hb (by decide : 0 < 2 ^ 52)) (by decide)
  rw [Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hf64, Nat.mod_eq_of_lt hmul64,
      mul_two_pow_or_eq_add hf, Nat.mod_eq_of_lt]
  have h1 : (b + 1) * 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf _) (Nat.le_trans h1 (by decide))

private theorem roundDyadic_step_eq {num den : Nat} {exp2 : Int}
    (hden : 0 < den) (hdiv : 2 ^ 53 ≤ num / den)
    (hexp : -1022 ≤ exp2 + (Nat.log2 (num / den) : Int)) :
    let r : Nat := Nat.log2 (num / den) - 52
    let qRounded := rneQuot num (den * 2 ^ r)
    let ulpExp2 := exp2 + (r : Int)
    (roundDyadic fpFormat64 .RNE false (num / den) exp2 (num % den != 0)).1 =
      (if qRounded ≥ 2 ^ 53 then
         if ulpExp2 + 1 > 971 then fpFormat64.packInf false
         else if qRounded >>> 1 < 2 ^ 52 then fpFormat64.packNat false 0 (qRounded >>> 1)
         else fpFormat64.packNat false (ulpExp2 + 1 + 1075).toNat ((qRounded >>> 1) - 2 ^ 52)
       else
         if ulpExp2 > 971 then fpFormat64.packInf false
         else if qRounded < 2 ^ 52 then fpFormat64.packNat false 0 qRounded
         else fpFormat64.packNat false (ulpExp2 + 1075).toNat (qRounded - 2 ^ 52)) := by
  have hdiv_pos : 0 < num / den := Nat.lt_of_lt_of_le (by decide) hdiv
  have hlog_ge : 53 ≤ Nat.log2 (num / den) := (Nat.le_log2 (Nat.ne_of_gt hdiv_pos)).mpr hdiv
  have hsig_ne : ((num / den) == 0) = false := beq_false_of_ne (Nat.ne_of_gt hdiv_pos)
  let r : Nat := Nat.log2 (num / den) - 52
  have hr_pos : 1 ≤ r := by omega
  have hr_rne := rshift_rne_eq_rneQuot (num := num) (den := den) hden hr_pos
  dsimp only
  unfold roundDyadic
  simp only [hsig_ne, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
             fp64_minExp2, fp64_maxExp2, fp64_fracBits]
  have hulp_eq : exp2 + Int.ofNat (Nat.log2 (num / den) + 1) - Int.ofNat (52 + 1) = exp2 + (r : Int) := by
    change exp2 + ((Nat.log2 (num / den) + 1 : Nat) : Int) - 53 = exp2 + (r : Int); omega
  have hnot_tiny : ¬(exp2 + (r : Int) < -1074) := by omega
  have hdec_tiny : decide (exp2 + (r : Int) < -1074) = false := decide_eq_false hnot_tiny
  have hshift_neg : ¬(exp2 - (exp2 + (r : Int)) ≥ 0) := by omega
  have hr_eq : (-(exp2 - (exp2 + (r : Int)))).toNat = r := by omega
  have hnot_gt : ¬(r > Nat.log2 (num / den) + 1 + 1) := by omega
  simp only [hulp_eq, hdec_tiny, Bool.false_eq_true, ↓reduceIte, hshift_neg, hr_eq,
             rshiftWithRoundSticky, fpRoundIncrement, hnot_gt]
  dsimp only at hr_rne ⊢
  rw [hr_rne]
  have hsub1 : exp2 + (r : Int) - -1074 + 1 = exp2 + (r : Int) + 1075 := by omega
  have hsub2 : exp2 + (r : Int) + 1 - -1074 + 1 = exp2 + (r : Int) + 1 + 1075 := by omega
  have h253 : (1 <<< (52 + 1) : Nat) = 2 ^ 53 := by decide
  have h252 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
  rw [h253, h252]
  by_cases hc : rneQuot num (den * 2 ^ r) ≥ 2 ^ 53
  · simp only [hc, ↓reduceIte, hsub2]
    split
    · rfl
    · split <;> rfl
  · simp only [hc, ↓reduceIte, hsub1]
    split
    · rfl
    · split <;> rfl

theorem roundDyadic_rne_eq_ratToF64_div {num den : Nat} {exp2 : Int}
    (hden : 0 < den) (hdiv : 2 ^ 53 ≤ num / den)
    (hexp : -1022 ≤ exp2 + (Nat.log2 (num / den) : Int)) :
    BitVec.ofNat 64 (roundDyadic fpFormat64 .RNE false (num / den) exp2 (num % den != 0)).1 =
      if exp2 ≥ 0 then ratToF64 false (num * 2 ^ exp2.toNat) den
      else ratToF64 false num (den * 2 ^ (-exp2).toNat) := by
  have hdiv_pos : 0 < num / den := Nat.lt_of_lt_of_le (by decide) hdiv
  have hlog_ge : 53 ≤ Nat.log2 (num / den) := (Nat.le_log2 (Nat.ne_of_gt hdiv_pos)).mpr hdiv
  have hlog_e2 := ratLog2_of_div_shift (exp2 := exp2) hden hdiv_pos
  let r : Nat := Nat.log2 (num / den) - 52
  have hr_pos : 1 ≤ r := by omega
  have hr_rne := rshift_rne_eq_rneQuot (num := num) (den := den) hden hr_pos
  have hq_lo : 2 ^ 52 ≤ (num / den) >>> r := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [← Nat.pow_add, show 52 + r = Nat.log2 (num / den) by omega]
    exact two_pow_log2_le (Nat.ne_of_gt hdiv_pos)
  have hq_hi : (num / den) >>> r < 2 ^ 53 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← Nat.pow_add, show 53 + r = Nat.log2 (num / den) + 1 by omega]
    exact lt_two_pow_log2_succ (Nat.ne_of_gt hdiv_pos)
  rw [roundDyadic_step_eq hden hdiv hexp]
  have hr_def : (num / den).log2 - 52 = r := rfl
  rw [hr_def]
  have hrhs_eq :
      (if exp2 ≥ 0 then ratToF64 false (num * 2 ^ exp2.toNat) den
       else ratToF64 false num (den * 2 ^ (-exp2).toNat)) =
      packF64FromRounded false (exp2 + (Nat.log2 (num / den) : Int)) (rneQuot num (den * 2 ^ r)) := by
    have hmax : max (-1074) (exp2 + (Nat.log2 (num / den) : Int) - 52) = exp2 + (r : Int) := by omega
    by_cases he : exp2 ≥ 0
    · simp only [he, ↓reduceIte] at hlog_e2 ⊢
      dsimp only [ratToF64]; rw [hlog_e2, hmax]
      have hs0 : exp2 + (r : Int) ≥ 0 := by omega
      unfold scaleByPow2; simp only [hs0, ↓reduceIte, Nat.shiftLeft_eq]
      have hpow : (exp2 + (r : Int)).toNat = r + exp2.toNat := by omega
      rw [hpow, Nat.pow_add, ← Nat.mul_assoc]
      exact congrArg (packF64FromRounded false _) (rneQuot_scale (Nat.mul_pos hden (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
    · simp only [he, ↓reduceIte] at hlog_e2 ⊢
      dsimp only [ratToF64]; rw [hlog_e2, hmax]
      unfold scaleByPow2
      by_cases hs0 : exp2 + (r : Int) ≥ 0
      · simp only [hs0, ↓reduceIte, Nat.shiftLeft_eq]
        rw [Nat.mul_assoc, ← Nat.pow_add, show (-exp2).toNat + (exp2 + (r : Int)).toNat = r by omega]
      · simp only [hs0, ↓reduceIte, Nat.shiftLeft_eq]
        have hpow : (-exp2).toNat = r + (-(exp2 + (r : Int))).toNat := by omega
        rw [hpow, Nat.pow_add, ← Nat.mul_assoc]
        exact congrArg (packF64FromRounded false _) (rneQuot_scale (Nat.mul_pos hden (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
  rw [hrhs_eq]
  have hqr_lo : 2 ^ 52 ≤ rneQuot num (den * 2 ^ r) := by rw [← hr_rne]; split <;> omega
  have hqr_hi : rneQuot num (den * 2 ^ r) ≤ 2 ^ 53 := by rw [← hr_rne]; split <;> omega
  unfold packF64FromRounded
  have hnot_sub : ¬(exp2 + (Nat.log2 (num / den) : Int) < -1022) := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, hnot_sub]
  have h153 : (1 <<< 53 : Nat) = 2 ^ 53 := by decide
  rw [h153]
  by_cases hcarry : rneQuot num (den * 2 ^ r) ≥ 2 ^ 53
  · have hqeq : rneQuot num (den * 2 ^ r) = 2 ^ 53 := by omega
    have hdiv52 : (2 ^ 53 : Nat) >>> 1 = 2 ^ 52 := by decide
    have hnot_lt52 : ¬(2 ^ 52 < 2 ^ 52) := Nat.lt_irrefl _
    simp only [hqeq, Nat.le_refl, beq_self_eq_true, hdiv52, hnot_lt52, Nat.sub_self, ↓reduceIte]
    have hexp_eq : exp2 + (r : Int) + 1 + 1075 = exp2 + (Nat.log2 (num / den) : Int) + 1024 := by omega
    by_cases hovf : exp2 + (r : Int) + 1 > 971
    · have hovf2 : (exp2 + (Nat.log2 (num / den) : Int) + 1024).toNat ≥ 2047 := by omega
      simp only [hovf, hovf2, ↓reduceIte]; decide
    · have hovf2 : ¬((exp2 + (Nat.log2 (num / den) : Int) + 1024).toNat ≥ 2047) := by omega
      simp only [hovf, hovf2, ↓reduceIte, hexp_eq]
      exact packNat_eq_bv_or _ 0 (by omega) (by decide)
  · have hbeq : (rneQuot num (den * 2 ^ r) == 2 ^ 53) = false := beq_false_of_ne (by omega)
    have hnot_lt52 : ¬(rneQuot num (den * 2 ^ r) < 2 ^ 52) := by omega
    simp only [hcarry, hbeq, Bool.false_eq_true, hnot_lt52, ↓reduceIte]
    have hexp_eq : exp2 + (r : Int) + 1075 = exp2 + (Nat.log2 (num / den) : Int) + 1023 := by omega
    by_cases hovf : exp2 + (r : Int) > 971
    · have hovf2 : (exp2 + (Nat.log2 (num / den) : Int) + 1023).toNat ≥ 2047 := by omega
      simp only [hovf, hovf2, ↓reduceIte]; decide
    · have hovf2 : ¬((exp2 + (Nat.log2 (num / den) : Int) + 1023).toNat ≥ 2047) := by omega
      simp only [hovf, hovf2, ↓reduceIte, hexp_eq]
      have h253 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
      have hfrac_lt : rneQuot num (den * 2 ^ r) - 2 ^ 52 < 2 ^ 52 :=
        Nat.sub_lt_left_of_lt_add hqr_lo (by rw [← h253]; omega)
      exact packNat_eq_bv_or _ _ (by omega) hfrac_lt

theorem unpackFp_packNat_normal (b f : Nat) (hb1 : 1 ≤ b) (hb2 : b < 2047) (hf : f < 2 ^ 52) :
    fpFormat64.unpackFp (BitVec.ofNat 64 (fpFormat64.packNat false b f)) =
      .finite false (2 ^ 52 + f) ((b : Int) - 1075) := by
  have hpack_val : fpFormat64.packNat false b f = b * 2 ^ 52 + f := by
    unfold FpFormat.packNat fpFormat64
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.shiftLeft_eq, Nat.one_mul]
    rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 11), Nat.mod_eq_of_lt hf]
    exact mul_two_pow_or_eq_add hf
  have hlt63 : b * 2 ^ 52 + f < 2 ^ 63 := by
    have h1 : (b + 1) * 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf _) (Nat.le_trans h1 (by decide))
  have hlt64 : b * 2 ^ 52 + f < 2 ^ 64 := Nat.lt_trans hlt63 (by decide)
  have hunpack_raw : fpFormat64.unpackRaw (b * 2 ^ 52 + f) = (false, b, f) := by
    unfold FpFormat.unpackRaw fpFormat64
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hsign : (b * 2 ^ 52 + f) / 2 ^ (11 + 52) = 0 := Nat.div_eq_of_lt hlt63
    have hdiv52 : (b * 2 ^ 52 + f) / 2 ^ 52 = b := by
      rw [Nat.mul_comm b (2 ^ 52), Nat.mul_add_div (by decide), Nat.div_eq_of_lt hf, Nat.add_zero]
    have hbe : b &&& ((1 <<< 11) - 1) = b := by
      rw [and_mask_pow2_eq_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hfe : (b * 2 ^ 52 + f) &&& ((1 <<< 52) - 1) = f := by
      rw [and_mask_pow2_eq_mod, Nat.mul_comm b (2 ^ 52), Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hf
    rw [hsign, hdiv52, hbe, hfe]; rfl
  have htoNat : (BitVec.ofNat 64 (fpFormat64.packNat false b f)).toNat = b * 2 ^ 52 + f := by
    rw [hpack_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hunpack_bv : fpFormat64.unpackRaw (@BitVec.toNat fpFormat64.width (BitVec.ofNat 64 (fpFormat64.packNat false b f))) = (false, b, f) := by
    change fpFormat64.unpackRaw (BitVec.ofNat 64 (fpFormat64.packNat false b f)).toNat = (false, b, f)
    rw [htoNat]; exact hunpack_raw
  unfold FpFormat.unpackFp FpFormat.unpackFinite
  dsimp only
  rw [hunpack_bv]
  have hbne1 : (b == fpFormat64.maxExp) = false := beq_false_of_ne (by rw [fp64_maxExp]; omega)
  have hbne0 : (b == 0) = false := beq_false_of_ne (by omega)
  simp only [hbne1, hbne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, fp64_fracBits, fp64_bias]
  congr 1
  · rw [Nat.shiftLeft_eq]; exact mul_two_pow_or_eq_add hf
  · change (b : Int) - 1023 - 52 = (b : Int) - 1075; omega

set_option maxRecDepth 200000 in
theorem evalIntToFp64_64_unpack {m : Nat} (hm1 : 0 < m) (hm2 : m ≤ 2 ^ 53) :
    ∃ sigM expM,
      fpFormat64.unpackFp (evalIntToFp64_64 true (BitVec.ofNat 64 m)) = .finite false sigM expM ∧
      (evalIntToFp64_64 true (BitVec.ofNat 64 m)).msb = false ∧
      2 ^ 52 ≤ sigM ∧ sigM < 2 ^ 53 ∧
      (if expM ≥ 0 then sigM * 2 ^ expM.toNat = m else sigM = m * 2 ^ (-expM).toNat) := by
  have hmlt64 : m < 2 ^ 64 := Nat.lt_of_le_of_lt hm2 (by decide)
  have hbv_ne : (BitVec.ofNat 64 m == 0#64) = false := by
    apply beq_false_of_ne; intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt64] at this; omega
  have htoNat : (BitVec.ofNat 64 m).toNat = m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt64]
  by_cases hm53 : m = 2 ^ 53
  · subst hm53
    exact ⟨2 ^ 52, 1, rfl, by decide, by decide, by decide, by decide⟩
  · have hmlt53 : m < 2 ^ 53 := by omega
    have hlog_le : Nat.log2 m ≤ 52 := by
      by_cases h : 53 ≤ Nat.log2 m
      · have h1 := two_pow_log2_le (Nat.ne_of_gt hm1)
        have h2 : 2 ^ 53 ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by decide) h
        omega
      · omega
    let sh : Nat := 52 - Nat.log2 m
    let sigM : Nat := m * 2 ^ sh
    have hsig_lo : 2 ^ 52 ≤ sigM := by
      have h1 := two_pow_log2_le (Nat.ne_of_gt hm1)
      calc 2 ^ 52 = 2 ^ Nat.log2 m * 2 ^ sh := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ m * 2 ^ sh := Nat.mul_le_mul_right _ h1
    have hsig_hi : sigM < 2 ^ 53 := by
      have h2 := lt_two_pow_log2_succ (Nat.ne_of_gt hm1)
      calc m * 2 ^ sh < 2 ^ (Nat.log2 m + 1) * 2 ^ sh := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
        _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    have h253 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
    have hf_lt : sigM - 2 ^ 52 < 2 ^ 52 :=
      Nat.sub_lt_left_of_lt_add hsig_lo (by rw [← h253]; exact hsig_hi)
    have heval : evalIntToFp64_64 true (BitVec.ofNat 64 m) =
        BitVec.ofNat 64 (fpFormat64.packNat false (1023 + Nat.log2 m) (sigM - 2 ^ 52)) := by
      unfold evalIntToFp64_64 evalFixedToFp64_64 fixedToFp
      simp only [hbv_ne, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, htoNat]
      unfold roundDyadic
      have hm0 : (m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm1)
      simp only [hm0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                 fp64_minExp2, fp64_maxExp2, fp64_fracBits]
      have hulp_eq : -Int.ofNat 0 + Int.ofNat (Nat.log2 m + 1) - Int.ofNat (52 + 1) = -(sh : Int) := by
        change 0 + ((Nat.log2 m + 1 : Nat) : Int) - 53 = -(sh : Int); omega
      have hdec_tiny : decide (-(sh : Int) < -1074) = false := decide_eq_false (by omega)
      have hsh_ge : -Int.ofNat 0 - -(sh : Int) ≥ 0 := by change 0 - -(sh : Int) ≥ 0; omega
      have hsh_eq : (-Int.ofNat 0 - -(sh : Int)).toNat = sh := by change (0 - -(sh : Int)).toNat = sh; omega
      have hq_eq : m <<< sh = sigM := Nat.shiftLeft_eq m sh
      have hnot_ovf : ¬(sigM ≥ 1 <<< (52 + 1)) := by change ¬(sigM ≥ 2 ^ 53); omega
      have hnot_gt : ¬(-(sh : Int) > 971) := by omega
      have hnot_lt52 : ¬(sigM < 1 <<< 52) := by change ¬(sigM < 2 ^ 52); omega
      have hb_eq : (-(sh : Int) - -1074 + 1).toNat = 1023 + Nat.log2 m := by omega
      simp only [hulp_eq, hdec_tiny, Bool.false_eq_true, ↓reduceIte, hsh_ge, hsh_eq, fpRoundIncrement,
                 Bool.false_and, hq_eq, hnot_ovf, hnot_gt, hnot_lt52, hb_eq]
      rfl
    refine ⟨sigM, -(sh : Int), ?_, ?_, hsig_lo, hsig_hi, ?_⟩
    · rw [heval, unpackFp_packNat_normal (1023 + Nat.log2 m) (sigM - 2 ^ 52) (by omega) (by omega) hf_lt]
      have h1 : 2 ^ 52 + (sigM - 2 ^ 52) = sigM := Nat.add_sub_cancel' hsig_lo
      have h2 : ((1023 + Nat.log2 m : Nat) : Int) - 1075 = -(sh : Int) := by
        dsimp only [sh]; clear hsig_lo hsig_hi h253 hf_lt heval hmlt53 hmlt64 hm2 h1; omega
      rw [h1, h2]
    · rw [heval]
      have hval : fpFormat64.packNat false (1023 + Nat.log2 m) (sigM - 2 ^ 52) < 2 ^ 63 := by
        unfold FpFormat.packNat fpFormat64
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.shiftLeft_eq, Nat.one_mul]
        rw [Nat.mod_eq_of_lt (by omega : 1023 + Nat.log2 m < 2 ^ 11),
            Nat.mod_eq_of_lt hf_lt, mul_two_pow_or_eq_add hf_lt]
        have h1 : (1023 + Nat.log2 m + 1) * 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf_lt _) (Nat.le_trans h1 (by decide))
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hval (by decide))]
      exact decide_eq_false (Nat.not_le_of_gt hval)
    · by_cases h0 : -(sh : Int) ≥ 0
      · have hsh0 : sh = 0 := by omega
        simp [sigM, hsh0]
      · simp only [h0, ↓reduceIte, show (-(-(sh : Int))).toNat = sh by omega]
        rfl

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
