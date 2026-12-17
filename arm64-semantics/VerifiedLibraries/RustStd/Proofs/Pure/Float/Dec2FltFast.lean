/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTables
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltCore
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltRel
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDyadic

/-!
# Hardware-FP Fast Path Soundness (`Dec2FltFast`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**: Proves that Rust `dec2flt`'s hardware floating-point fast path (`ucvtf` + `fmul` /
  `fdiv` with `POW10_F64` and `1e22`) agrees bit-for-bit with `decToF64`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

open PureFp
private theorem fpMul64_pow10_aux {m k : Nat} (hm : m ≤ 2 ^ 53) (hk : k ≤ 22) (comm : Bool) :
    (if comm then fpMul64 (evalIntToFp64_64 true (BitVec.ofNat 64 m)) (pow10F64 k)
     else fpMul64 (pow10F64 k) (evalIntToFp64_64 true (BitVec.ofNat 64 m))) =
      decToF64 false m k := by
  have ⟨sigP, expP, hupP, hmsbP, hP_val, hP_lo, hP_hi⟩ := pow10F64_unpack (k := k) (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : evalIntToFp64_64 true 0#64 = 0#64 := by decide
    have h0u : fpFormat64.unpackFp 0#64 = .zero false := rfl
    have h0m : (0#64).msb = false := by decide
    cases comm
    · simp only [Bool.false_eq_true, ↓reduceIte, fpMul64, fpMul, processNaNs2, h0, hupP, h0u, decToF64_zero]
      change BitVec.ofNat 64 (fpFormat64.packZero ((pow10F64 k).msb != (0#64).msb)) = 0#64
      rw [hmsbP, h0m]; decide
    · simp only [↓reduceIte, fpMul64, fpMul, processNaNs2, h0, hupP, h0u, decToF64_zero]
      change BitVec.ofNat 64 (fpFormat64.packZero ((0#64).msb != (pow10F64 k).msb)) = 0#64
      rw [h0m, hmsbP]; decide
  · have hm1 : 0 < m := by omega
    have ⟨sigM, expM, hupM, hmsbM, hM_lo, hM_hi, hM_val⟩ := evalIntToFp64_64_unpack hm1 hm
    have hprod_ge : 2 ^ 53 ≤ sigP * sigM := by
      have : 2 ^ 52 * 2 ^ 52 ≤ sigP * sigM := Nat.mul_le_mul hP_lo hM_lo
      exact Nat.le_trans (by decide : 2 ^ 53 ≤ 2 ^ 52 * 2 ^ 52) this
    have hprod_comm : sigM * sigP = sigP * sigM := Nat.mul_comm _ _
    have hexp_comm : expM + expP = expP + expM := Int.add_comm _ _
    have hval_rat :
        (if expP + expM ≥ 0 then ratToF64 false (sigP * sigM * 2 ^ (expP + expM).toNat) 1
         else ratToF64 false (sigP * sigM) (1 * 2 ^ (-(expP + expM)).toNat)) =
        ratToF64 false (m * 10 ^ k) 1 := by
      have hpos10 : 0 < 10 ^ k := Nat.pow_pos (by decide)
      by_cases h1 : 0 ≤ expP <;> by_cases h2 : expM ≥ 0 <;> simp only [h1, h2, ↓reduceIte] at hP_val hM_val
      · have hsum : expP + expM ≥ 0 := by omega
        simp only [hsum, ↓reduceIte]
        have hp : (expP + expM).toNat = expP.toNat + expM.toNat := by omega
        rw [hp, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm sigP sigM, Nat.mul_assoc (sigP * _), hP_val, hM_val, Nat.mul_comm]
      · by_cases hsum : expP + expM ≥ 0
        · simp only [hsum, ↓reduceIte]
          have hp : (-expM).toNat + (expP + expM).toNat = expP.toNat := by omega
          have heq : sigP * sigM * 2 ^ (expP + expM).toNat = m * 10 ^ k := by
            rw [hM_val, ← hP_val]
            calc sigP * (m * 2 ^ (-expM).toNat) * 2 ^ (expP + expM).toNat
                = m * (sigP * (2 ^ (-expM).toNat * 2 ^ (expP + expM).toNat)) := by ac_rfl
              _ = m * (sigP * 2 ^ expP.toNat) := by rw [← Nat.pow_add, hp]
          rw [heq]
        · simp only [hsum, ↓reduceIte, Nat.one_mul]
          have hp : (-expM).toNat = expP.toNat + (-(expP + expM)).toNat := by omega
          have heq : sigP * sigM = (m * 10 ^ k) * 2 ^ (-(expP + expM)).toNat := by
            rw [hM_val, ← hP_val, hp, Nat.pow_add]; ac_rfl
          rw [heq]
          have hsc := ratToF64_scale false (Nat.mul_pos hm1 hpos10) (by decide : 0 < 1)
            (Nat.pow_pos (by decide : 0 < 2) (n := (-(expP + expM)).toNat))
          rw [Nat.one_mul] at hsc; exact hsc
      · by_cases hsum : expP + expM ≥ 0
        · simp only [hsum, ↓reduceIte]
          have hp : (-expP).toNat + (expP + expM).toNat = expM.toNat := by omega
          have heq : sigP * sigM * 2 ^ (expP + expM).toNat = m * 10 ^ k := by
            rw [hP_val, ← hM_val]
            calc 10 ^ k * 2 ^ (-expP).toNat * sigM * 2 ^ (expP + expM).toNat
                = sigM * (2 ^ (-expP).toNat * 2 ^ (expP + expM).toNat) * 10 ^ k := by ac_rfl
              _ = sigM * 2 ^ expM.toNat * 10 ^ k := by rw [← Nat.pow_add, hp]
          rw [heq]
        · simp only [hsum, ↓reduceIte, Nat.one_mul]
          have hp : (-expP).toNat = expM.toNat + (-(expP + expM)).toNat := by omega
          have heq : sigP * sigM = (m * 10 ^ k) * 2 ^ (-(expP + expM)).toNat := by
            rw [hP_val, ← hM_val, hp, Nat.pow_add]; ac_rfl
          rw [heq]
          have hsc := ratToF64_scale false (Nat.mul_pos hm1 hpos10) (by decide : 0 < 1)
            (Nat.pow_pos (by decide : 0 < 2) (n := (-(expP + expM)).toNat))
          rw [Nat.one_mul] at hsc; exact hsc
      · have hsum : ¬(expP + expM ≥ 0) := by omega
        simp only [hsum, ↓reduceIte, Nat.one_mul]
        have hp : (-(expP + expM)).toNat = (-expP).toNat + (-expM).toNat := by omega
        have heq : sigP * sigM = (m * 10 ^ k) * 2 ^ (-(expP + expM)).toNat := by
          rw [hP_val, hM_val, hp, Nat.pow_add]; ac_rfl
        rw [heq]
        have hsc := ratToF64_scale false (Nat.mul_pos hm1 hpos10) (by decide : 0 < 1)
          (Nat.pow_pos (by decide : 0 < 2) (n := (-(expP + expM)).toNat))
        rw [Nat.one_mul] at hsc; exact hsc
    have hexp_ge : -1022 ≤ expP + expM + (Nat.log2 (sigP * sigM / 1) : Int) := by
      have hlog_ge : 104 ≤ Nat.log2 (sigP * sigM) :=
        (Nat.le_log2 (by have := Nat.mul_le_mul hP_lo hM_lo; omega)).mpr
          (Nat.le_trans (by decide : 2 ^ 104 ≤ 2 ^ 52 * 2 ^ 52) (Nat.mul_le_mul hP_lo hM_lo))
      have hP_e : -52 ≤ expP := by
        by_cases h : 0 ≤ expP
        · omega
        · simp only [h, ↓reduceIte] at hP_val
          have : 2 ^ (-expP).toNat ≤ 10 ^ k * 2 ^ (-expP).toNat := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
          have hlt : 2 ^ (-expP).toNat < 2 ^ 53 := by omega
          have : (-expP).toNat < 53 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
          omega
      have hM_e : -52 ≤ expM := by
        by_cases h : expM ≥ 0
        · omega
        · simp only [h, ↓reduceIte] at hM_val
          have : 2 ^ (-expM).toNat ≤ m * 2 ^ (-expM).toNat := Nat.le_mul_of_pos_left _ hm1
          have hlt : 2 ^ (-expM).toNat < 2 ^ 53 := by omega
          have : (-expM).toNat < 53 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
          omega
      rw [Nat.div_one]; omega
    have hrd := roundDyadic_rne_eq_ratToF64_div (num := sigP * sigM) (den := 1) (exp2 := expP + expM)
      (by decide) (by simpa using hprod_ge) hexp_ge
    simp only [Nat.div_one, Nat.mod_one, bne_self_eq_false] at hrd
    rw [decToF64_eq_ratToF64 false hm1 (k : Int)]
    have hk0 : (k : Int) ≥ 0 := by omega
    simp only [hk0, ↓reduceIte, Int.toNat_natCast]
    cases comm
    · simp only [Bool.false_eq_true, ↓reduceIte, fpMul64, fpMul, processNaNs2, hupP, hupM]
      change BitVec.ofNat 64 (roundDyadic fpFormat64 .RNE ((pow10F64 k).msb != (evalIntToFp64_64 true (BitVec.ofNat 64 m)).msb)
        (sigP * sigM) (expP + expM) false).1 = _
      rw [hmsbP, hmsbM]; simp only [bne_self_eq_false]; rw [hrd, hval_rat]
    · simp only [↓reduceIte, fpMul64, fpMul, processNaNs2, hupP, hupM, hprod_comm, hexp_comm]
      change BitVec.ofNat 64 (roundDyadic fpFormat64 .RNE ((evalIntToFp64_64 true (BitVec.ofNat 64 m)).msb != (pow10F64 k).msb)
        (sigP * sigM) (expP + expM) false).1 = _
      rw [hmsbM, hmsbP]; simp only [bne_self_eq_false]; rw [hrd, hval_rat]

theorem fastPath_mul_eq_decToF64 {m k : Nat} (hm : m ≤ 2 ^ 53) (hk : k ≤ 22) :
    fpMul64 (pow10F64 k) (evalIntToFp64_64 true (BitVec.ofNat 64 m)) = decToF64 false m k :=
  fpMul64_pow10_aux hm hk false

theorem fastPath_oneE22_eq_decToF64 {m : Nat} {e : Int} (he1 : 23 ≤ e) (he2 : e ≤ 37)
    (hm : m * 10 ^ (e - 22).toNat ≤ 2 ^ 53) :
    fpMul64 (evalIntToFp64_64 true (BitVec.ofNat 64 (m * 10 ^ (e - 22).toNat))) oneE22 =
      decToF64 false m e := by
  rw [oneE22_eq_pow10F64_22]
  have h := fpMul64_pow10_aux hm (by decide : 22 ≤ 22) true
  simp only [↓reduceIte] at h
  rw [h]
  have hsc := decToF64_scale10 false m (e - 22).toNat e
  have heq : e - ((e - 22).toNat : Int) = (22 : Int) := by omega
  rwa [heq] at hsc

theorem fastPath_div_eq_decToF64 {m k : Nat} (hm : m ≤ 2 ^ 53) (hk : k ≤ 22) :
    fpDiv64 (evalIntToFp64_64 true (BitVec.ofNat 64 m)) (pow10F64 k) = decToF64 false m (-(k : Int)) := by
  have ⟨sigP, expP, hupP, hmsbP, hP_val, hP_lo, hP_hi⟩ := pow10F64_unpack (k := k) (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : evalIntToFp64_64 true 0#64 = 0#64 := by decide
    have h0u : fpFormat64.unpackFp 0#64 = .zero false := rfl
    have h0m : (0#64).msb = false := by decide
    simp only [fpDiv64, fpDiv, processNaNs2, h0, h0u, hupP, decToF64_zero]
    change BitVec.ofNat 64 (fpFormat64.packZero ((0#64).msb != (pow10F64 k).msb)) = 0#64
    rw [h0m, hmsbP]; decide
  · have hm1 : 0 < m := by omega
    have ⟨sigM, expM, hupM, hmsbM, hM_lo, hM_hi, hM_val⟩ := evalIntToFp64_64_unpack hm1 hm
    have hposP : 0 < sigP := Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 52) hP_lo
    have hpos10 : 0 < 10 ^ k := Nat.pow_pos (by decide)
    let num := sigM <<< 108
    have hnum_eq : num = sigM * 2 ^ 108 := Nat.shiftLeft_eq _ _
    have hdiv_ge : 2 ^ 107 ≤ num / sigP := by
      apply (Nat.le_div_iff_mul_le hposP).mpr
      rw [hnum_eq]
      have h1 : 2 ^ 107 * sigP < 2 ^ 107 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_left hP_hi (by decide)
      have h2 : 2 ^ 107 * 2 ^ 53 = 2 ^ 52 * 2 ^ 108 := by decide +kernel
      have h3 : 2 ^ 52 * 2 ^ 108 ≤ sigM * 2 ^ 108 := Nat.mul_le_mul_right _ hM_lo
      omega
    have hdiv53 : 2 ^ 53 ≤ num / sigP := Nat.le_trans (by decide : 2 ^ 53 ≤ 2 ^ 107) hdiv_ge
    have hlog_ge : 107 ≤ Nat.log2 (num / sigP) :=
      (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 107) hdiv_ge))).mpr hdiv_ge
    have hM_e : -52 ≤ expM := by
      by_cases h : expM ≥ 0
      · omega
      · simp only [h, ↓reduceIte] at hM_val
        have : 2 ^ (-expM).toNat ≤ m * 2 ^ (-expM).toNat := Nat.le_mul_of_pos_left _ hm1
        have hlt : 2 ^ (-expM).toNat < 2 ^ 53 := by omega
        have : (-expM).toNat < 53 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
    have hP_e : expP ≤ 22 := by
      by_cases h : 0 ≤ expP
      · simp only [h, ↓reduceIte] at hP_val
        have h10 : 10 ^ k ≤ 10 ^ 22 := Nat.pow_le_pow_right (by decide) hk
        have h22 : 10 ^ 22 < 2 ^ 52 * 2 ^ 23 := by decide +kernel
        have hpow : 2 ^ 52 * 2 ^ expP.toNat ≤ 10 ^ k := by
          rw [← hP_val]; exact Nat.mul_le_mul_right _ hP_lo
        have hlt : 2 ^ expP.toNat < 2 ^ 23 := by
          have : 2 ^ 52 * 2 ^ expP.toNat < 2 ^ 52 * 2 ^ 23 := Nat.lt_of_le_of_lt hpow (Nat.lt_of_le_of_lt h10 h22)
          exact Nat.lt_of_mul_lt_mul_left this
        have : expP.toNat < 23 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      · omega
    have hexp_ge : -1022 ≤ expM - expP - 108 + (Nat.log2 (num / sigP) : Int) := by omega
    have hrd := roundDyadic_rne_eq_ratToF64_div (num := num) (den := sigP) (exp2 := expM - expP - 108)
      hposP hdiv53 hexp_ge
    have hval_rat :
        (if expM - expP - 108 ≥ 0 then ratToF64 false (num * 2 ^ (expM - expP - 108).toNat) sigP
         else ratToF64 false num (sigP * 2 ^ (-(expM - expP - 108)).toNat)) =
        ratToF64 false m (10 ^ k) := by
      have hneg : ¬(expM - expP - 108 ≥ 0) := by
        have hM_hi_e : expM ≤ 1 := by
          by_cases h : expM ≥ 0
          · simp only [h, ↓reduceIte] at hM_val
            have : 2 ^ 52 * 2 ^ expM.toNat ≤ 2 ^ 53 := by
              have := Nat.mul_le_mul_right (2 ^ expM.toNat) hM_lo; omega
            have hlt : 2 ^ expM.toNat < 2 ^ 2 := by
              have h254 : 2 ^ 53 < 2 ^ 52 * 2 ^ 2 := by decide
              exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt this h254)
            have : expM.toNat < 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
            omega
          · omega
        have hP_lo_e : -52 ≤ expP := by
          by_cases h : 0 ≤ expP
          · omega
          · simp only [h, ↓reduceIte] at hP_val
            have : 2 ^ (-expP).toNat ≤ 10 ^ k * 2 ^ (-expP).toNat := Nat.le_mul_of_pos_left _ hpos10
            have hlt : 2 ^ (-expP).toNat < 2 ^ 53 := by omega
            have : (-expP).toNat < 53 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
            omega
        omega
      simp only [hneg, ↓reduceIte, hnum_eq]
      have hcross : sigM * 2 ^ 108 * 10 ^ k = m * (sigP * 2 ^ (-(expM - expP - 108)).toNat) := by
        by_cases h1 : 0 ≤ expP <;> by_cases h2 : expM ≥ 0 <;> simp only [h1, h2, ↓reduceIte] at hP_val hM_val
        · rw [← hP_val, ← hM_val]
          have hp : expM.toNat + (-(expM - expP - 108)).toNat = 108 + expP.toNat := by omega
          calc sigM * 2 ^ 108 * (sigP * 2 ^ expP.toNat) = sigM * sigP * (2 ^ 108 * 2 ^ expP.toNat) := by ac_rfl
            _ = sigM * sigP * (2 ^ expM.toNat * 2 ^ (-(expM - expP - 108)).toNat) := by rw [← Nat.pow_add, ← Nat.pow_add, hp]
            _ = sigM * 2 ^ expM.toNat * (sigP * 2 ^ (-(expM - expP - 108)).toNat) := by ac_rfl
        · rw [← hP_val, hM_val]
          have hp : (-(expM - expP - 108)).toNat = (-expM).toNat + 108 + expP.toNat := by omega
          rw [hp, Nat.pow_add, Nat.pow_add]; ac_rfl
        · rw [← hM_val]
          have hp : expM.toNat + (-(expM - expP - 108)).toNat + (-expP).toNat = 108 := by omega
          calc sigM * 2 ^ 108 * 10 ^ k
              = sigM * (2 ^ (expM.toNat + (-(expM - expP - 108)).toNat) * 2 ^ (-expP).toNat) * 10 ^ k := by
                rw [← Nat.pow_add, hp]
            _ = sigM * 2 ^ expM.toNat * (10 ^ k * 2 ^ (-expP).toNat * 2 ^ (-(expM - expP - 108)).toNat) := by
                rw [Nat.pow_add]; ac_rfl
            _ = sigM * 2 ^ expM.toNat * (sigP * 2 ^ (-(expM - expP - 108)).toNat) := by rw [← hP_val]
        · rw [hM_val, hP_val]
          have hp : (-expM).toNat + 108 = (-expP).toNat + (-(expM - expP - 108)).toNat := by omega
          calc m * 2 ^ (-expM).toNat * 2 ^ 108 * 10 ^ k
              = m * 10 ^ k * (2 ^ (-expM).toNat * 2 ^ 108) := by ac_rfl
            _ = m * 10 ^ k * (2 ^ (-expP).toNat * 2 ^ (-(expM - expP - 108)).toNat) := by
                rw [← Nat.pow_add, ← Nat.pow_add, hp]
            _ = m * (10 ^ k * 2 ^ (-expP).toNat * 2 ^ (-(expM - expP - 108)).toNat) := by ac_rfl
      have hpos_num : 0 < sigM * 2 ^ 108 := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hM_lo) (by decide)
      have hpos_den : 0 < sigP * 2 ^ (-(expM - expP - 108)).toNat := Nat.mul_pos hposP (Nat.pow_pos (by decide))
      calc ratToF64 false (sigM * 2 ^ 108) (sigP * 2 ^ (-(expM - expP - 108)).toNat)
          = ratToF64 false (sigM * 2 ^ 108 * 10 ^ k) (sigP * 2 ^ (-(expM - expP - 108)).toNat * 10 ^ k) :=
            (ratToF64_scale false hpos_num hpos_den hpos10).symm
        _ = ratToF64 false (m * (sigP * 2 ^ (-(expM - expP - 108)).toNat)) (10 ^ k * (sigP * 2 ^ (-(expM - expP - 108)).toNat)) := by
            rw [hcross, Nat.mul_comm (sigP * _)]
        _ = ratToF64 false m (10 ^ k) := ratToF64_scale false hm1 hpos10 hpos_den
    simp only [fpDiv64, fpDiv, processNaNs2, hupM, hupP]
    change BitVec.ofNat 64 (roundDyadic fpFormat64 .RNE ((evalIntToFp64_64 true (BitVec.ofNat 64 m)).msb != (pow10F64 k).msb)
      (num / sigP) (expM - expP - 108) (num % sigP != 0)).1 = _
    rw [hmsbM, hmsbP]; simp only [bne_self_eq_false]
    rw [hrd, hval_rat, decToF64_eq_ratToF64 false hm1 (-(k : Int))]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkneg : ¬(-(k : Int) ≥ 0) := by omega
      simp only [hkneg, ↓reduceIte, show (-(-(k : Int))).toNat = k by omega]

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
