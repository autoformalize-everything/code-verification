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
# Consistency & Uniqueness of `decToF64` vs. `F64RoundsTiesToEven` (`Dec2FltRne`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. Monotonicity, injectivity, parity, and sign-magnitude properties of `f64SubnormalUnits`.
  2. Distance helpers and nearest-even optimality of `IsRneQuot` (`isRneQuot_nearest_even`).
  3. Overflow threshold and finite grid characterization of `ratToF64`.
  4. Main IEEE 754-2008 §4.3.1 round-to-nearest-even theorems in `VerifiedLibraries.RustStd.Pure.Float`:
     - `roundsTiesToEven_unique`: `F64RoundsTiesToEven neg m e10` uniquely determines the 64-bit encoding.
     - `decToF64_roundsTiesToEven`: the pure-integer algorithm `decToF64` satisfies `F64RoundsTiesToEven`.
     - `decToF64_iff_roundsTiesToEven`: `decToF64 neg m e10 = bits ↔ F64RoundsTiesToEven neg m e10 bits`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Monotonicity, Parity, and Sign-Magnitude Properties of `f64SubnormalUnits` -/

theorem f64PosInf_toNat : f64PosInf.toNat = 2047 * 2 ^ 52 := by decide

theorem f64SubnormalUnits_of_lt_posInf {b : BitVec 64} (hb : b < f64PosInf) :
    f64SubnormalUnits b =
      if b.toNat / 2 ^ 52 = 0 then b.toNat % 2 ^ 52
      else (2 ^ 52 + b.toNat % 2 ^ 52) * 2 ^ (b.toNat / 2 ^ 52 - 1) := by
  have hbt : b.toNat < 2047 * 2 ^ 52 := by
    rw [BitVec.lt_def, f64PosInf_toNat] at hb; exact hb
  have hexp_lt : b.toNat / 2 ^ 52 < 2 ^ 11 := by omega
  have hexp_eq : ((b >>> 52) &&& 0x7ff#64).toNat = b.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (b.toNat / 2 ^ 52) &&& (2 ^ 11 - 1) = b.toNat / 2 ^ 52
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hexp_lt
  have hmant_eq : (b &&& 0x000f_ffff_ffff_ffff#64).toNat = b.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and]
    change b.toNat &&& (2 ^ 52 - 1) = b.toNat % 2 ^ 52
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 52
  unfold f64SubnormalUnits
  dsimp only
  rw [hexp_eq, hmant_eq]

theorem f64SubnormalUnits_strictMono {a b : BitVec 64} (hab : a < b) (hb : b < f64PosInf) :
    f64SubnormalUnits a < f64SubnormalUnits b := by
  have ha : a < f64PosInf := BitVec.lt_trans hab hb
  rw [f64SubnormalUnits_of_lt_posInf ha, f64SubnormalUnits_of_lt_posInf hb]
  rw [BitVec.lt_def] at hab
  generalize hea_def : a.toNat / 2 ^ 52 = ea
  generalize hma_def : a.toNat % 2 ^ 52 = ma
  generalize heb_def : b.toNat / 2 ^ 52 = eb
  generalize hmb_def : b.toNat % 2 ^ 52 = mb
  have ha_div : 2 ^ 52 * ea + ma = a.toNat := by
    rw [← hea_def, ← hma_def]; exact Nat.div_add_mod a.toNat (2 ^ 52)
  have hb_div : 2 ^ 52 * eb + mb = b.toNat := by
    rw [← heb_def, ← hmb_def]; exact Nat.div_add_mod b.toNat (2 ^ 52)
  have hma : ma < 2 ^ 52 := by rw [← hma_def]; exact Nat.mod_lt _ (by decide)
  have hmb : mb < 2 ^ 52 := by rw [← hmb_def]; exact Nat.mod_lt _ (by decide)
  by_cases he : ea = eb
  · subst he
    have hm : ma < mb := by omega
    by_cases he0 : ea = 0
    · simp [he0, hm]
    · simp only [he0, ↓reduceIte]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  · have hea_lt : ea < eb := by omega
    have heb0 : eb ≠ 0 := by omega
    simp only [heb0, ↓reduceIte]
    by_cases hea0 : ea = 0
    · simp only [hea0, ↓reduceIte]
      have h1 : 1 ≤ 2 ^ (eb - 1) := Nat.pow_pos (by decide)
      have h2 : 2 ^ 52 ≤ (2 ^ 52 + mb) * 2 ^ (eb - 1) := by
        calc 2 ^ 52 = 2 ^ 52 * 1 := (Nat.mul_one _).symm
          _ ≤ (2 ^ 52 + mb) * 2 ^ (eb - 1) := Nat.mul_le_mul (by omega) h1
      omega
    · simp only [hea0, ↓reduceIte]
      have hstep : (2 ^ 52 + ma) * 2 ^ (ea - 1) < 2 ^ 52 * 2 ^ ea := by
        have hlt2 : 2 ^ 52 + ma < 2 ^ 52 * (2 ^ 1) := by omega
        calc (2 ^ 52 + ma) * 2 ^ (ea - 1) < (2 ^ 52 * 2 ^ 1) * 2 ^ (ea - 1) :=
              Nat.mul_lt_mul_of_pos_right hlt2 (Nat.pow_pos (by decide))
          _ = 2 ^ 52 * (2 ^ 1 * 2 ^ (ea - 1)) := by rw [Nat.mul_assoc]
          _ = 2 ^ 52 * 2 ^ ea := by
              rw [← Nat.pow_add, show 1 + (ea - 1) = ea by omega]
      have hpow : 2 ^ ea ≤ 2 ^ (eb - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hle : 2 ^ 52 * 2 ^ ea ≤ (2 ^ 52 + mb) * 2 ^ (eb - 1) :=
        Nat.mul_le_mul (by omega) hpow
      exact Nat.lt_of_lt_of_le hstep hle

theorem f64SubnormalUnits_inj {a b : BitVec 64} (ha : a < f64PosInf) (hb : b < f64PosInf)
    (heq : f64SubnormalUnits a = f64SubnormalUnits b) : a = b := by
  by_cases hlt : a < b
  · exact absurd heq (Nat.ne_of_lt (f64SubnormalUnits_strictMono hlt hb))
  · by_cases hgt : b < a
    · exact absurd heq.symm (Nat.ne_of_lt (f64SubnormalUnits_strictMono hgt ha))
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.lt_def] at hlt hgt
      omega

theorem getLsbD_zero_eq_false_iff (b : BitVec 64) :
    b.getLsbD 0 = false ↔ b.toNat % 2 = 0 := by
  change b.toNat.testBit 0 = false ↔ b.toNat % 2 = 0
  simp only [Nat.testBit_zero, decide_eq_false_iff_not]
  omega

theorem mag_toNat (b : BitVec 64) :
    (b &&& 0x7fff_ffff_ffff_ffff#64).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and]
  change b.toNat &&& (2 ^ 63 - 1) = b.toNat % 2 ^ 63
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 63

theorem eq_of_msb_eq_and_mag_eq {a b : BitVec 64}
    (hmsb : a.msb = b.msb)
    (hmag : a &&& 0x7fff_ffff_ffff_ffff#64 = b &&& 0x7fff_ffff_ffff_ffff#64) :
    a = b := by
  apply BitVec.eq_of_toNat_eq
  have ha64 : a.toNat < 2 ^ 64 := a.isLt
  have hb64 : b.toNat < 2 ^ 64 := b.isLt
  have hm : a.toNat % 2 ^ 63 = b.toNat % 2 ^ 63 := by
    have := congrArg BitVec.toNat hmag
    rwa [mag_toNat, mag_toNat] at this
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide] at hmsb
  by_cases ha : 2 ^ 63 ≤ a.toNat
  · have hb : 2 ^ 63 ≤ b.toNat := by simpa [ha] using hmsb
    omega
  · have hb : ¬(2 ^ 63 ≤ b.toNat) := by simpa [ha] using hmsb
    omega

theorem sign_or_msb_and_mag (neg : Bool) {mag : BitVec 64} (hmag : mag.toNat < 2 ^ 63) :
    let b : BitVec 64 := if neg then 0x8000000000000000#64 ||| mag else mag
    b.msb = neg ∧ b &&& 0x7fff_ffff_ffff_ffff#64 = mag := by
  cases neg with
  | false =>
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
    · apply BitVec.eq_of_toNat_eq
      rw [mag_toNat, Nat.mod_eq_of_lt hmag]
  | true =>
    dsimp only
    simp only [↓reduceIte]
    have hor : (0x8000000000000000#64 ||| mag).toNat = 2 ^ 63 + mag.toNat := by
      rw [BitVec.toNat_or]
      simpa [Nat.one_mul] using mul_two_pow_or_eq_add (a := 1) hmag
    constructor
    · rw [BitVec.msb_eq_decide, hor]; exact decide_eq_true (by omega)
    · apply BitVec.eq_of_toNat_eq
      rw [mag_toNat, hor]; omega

/-! ## 2. Distance Helpers & Nearest-Even Optimality of `IsRneQuot` -/

theorem natDist_strict_mid {X A M B : Nat} (h1 : A < M) (h2 : M < B)
    (heq : (Int.ofNat X - Int.ofNat A).natAbs = (Int.ofNat X - Int.ofNat B).natAbs) :
    (Int.ofNat X - Int.ofNat M).natAbs < (Int.ofNat X - Int.ofNat A).natAbs := by
  simp only [Int.ofNat_eq_natCast] at heq ⊢
  omega

theorem natDist_mono_below {X A B : Nat} (h1 : A < B) (h2 : B ≤ X) :
    (Int.ofNat X - Int.ofNat B).natAbs < (Int.ofNat X - Int.ofNat A).natAbs := by
  simp only [Int.ofNat_eq_natCast]
  omega

theorem isRneQuot_nearest_even {X D q : Nat} (hD : 0 < D) (hq : IsRneQuot X D q) (k : Nat) :
    (Int.ofNat X - Int.ofNat (q * D)).natAbs ≤ (Int.ofNat X - Int.ofNat (k * D)).natAbs ∧
    ((Int.ofNat X - Int.ofNat (q * D)).natAbs = (Int.ofNat X - Int.ofNat (k * D)).natAbs →
      k ≠ q → q % 2 = 0) := by
  simp only [Int.ofNat_eq_natCast]
  unfold IsRneQuot at hq
  by_cases hq0 : q = 0
  · subst hq0
    have hq' : 2 * X ≤ D := by simpa using hq
    clear hq
    simp only [Nat.zero_mul, Int.natCast_zero, Int.sub_zero, Int.natAbs_natCast]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkD : D ≤ k * D := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right D (show 1 ≤ k by omega)
      exact ⟨by omega, fun _ _ => trivial⟩
  · simp only [hq0, ↓reduceIte] at hq
    have hq1 : (2 * q - 1) * D + D = 2 * (q * D) := by
      calc (2 * q - 1) * D + D = (2 * q - 1 + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * (q * D) := by rw [show 2 * q - 1 + 1 = 2 * q by omega, Nat.mul_assoc]
    have hq2 : (2 * q + 1) * D = 2 * (q * D) + D := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    by_cases hkq : k = q
    · subst hkq; simp
    · by_cases hlt : k < q
      · have hkle : k * D + D ≤ q * D := by
          calc k * D + D = (k + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ q * D := Nat.mul_le_mul_right D (by omega)
        by_cases hev : q % 2 = 0
        · simp only [hev, ↓reduceIte] at hq
          refine ⟨by omega, fun _ _ => hev⟩
        · simp only [hev, ↓reduceIte] at hq
          omega
      · have hkge : q * D + D ≤ k * D := by
          calc q * D + D = (q + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ k * D := Nat.mul_le_mul_right D (by omega)
        by_cases hev : q % 2 = 0
        · simp only [hev, ↓reduceIte] at hq
          refine ⟨by omega, fun _ _ => hev⟩
        · simp only [hev, ↓reduceIte] at hq
          omega

theorem ratToF64_toNat_le_posInf {num den : Nat} (hn : 0 < num) (hd : 0 < den) :
    (ratToF64 false num den).toNat ≤ f64PosInf.toNat := by
  have hb := ratToF64_q_bounds hn hd
  unfold ratToF64
  dsimp only at hb ⊢
  rw [f64PosInf_toNat]
  by_cases he : ratLog2 num den < -1022
  · rw [packF64FromRounded_toNat_subnormal he (hb.1 he)]
    exact Nat.le_trans (hb.1 he) (by decide)
  · rw [packF64FromRounded_toNat_normal he (hb.2 he).1 (hb.2 he).2]
    exact Nat.min_le_left _ _

/-! ## 3. Overflow Threshold & Finite Grid Characterization of `ratToF64` -/

private theorem ovf_pos : 0 < (2 ^ 54 - 1) * 2 ^ 970 := by decide +kernel

private theorem pow2_1023_lt_ovf : 2 ^ 1023 < (2 ^ 54 - 1) * 2 ^ 970 := by decide +kernel

private theorem ovf_lt_pow2_1024 : (2 ^ 54 - 1) * 2 ^ 970 < 2 ^ 1024 := by decide +kernel

private theorem rne_1023_thresh_eq :
    (2 * 2 ^ 53 - 1) * 2 ^ 971 = 2 * ((2 ^ 54 - 1) * 2 ^ 970) := by decide +kernel

theorem ratToF64_overflow_iff {num den : Nat} (hn : 0 < num) (hd : 0 < den) :
    num ≥ den * (2 ^ 54 - 1) * 2 ^ 970 ↔ ratToF64 false num den = f64PosInf := by
  have hl := isRatLog2_ratLog2 hn hd
  have hb := ratToF64_q_bounds hn hd
  dsimp only at hb
  generalize he2_def : ratLog2 num den = e2 at hl hb
  let sc := scaleByPow2 num den (max (-1074) (e2 - 52))
  change (e2 < -1022 → rneQuot sc.1 sc.2 ≤ 2 ^ 52) ∧
         (¬(e2 < -1022) → 2 ^ 52 ≤ rneQuot sc.1 sc.2 ∧ rneQuot sc.1 sc.2 ≤ 2 ^ 53) at hb
  generalize hq_def : rneQuot sc.1 sc.2 = q at hb
  have hrat_eq : ratToF64 false num den = packF64FromRounded false e2 q := by
    unfold ratToF64; dsimp only; rw [he2_def]; exact congrArg (packF64FromRounded false e2) hq_def
  rw [hrat_eq]
  have hmag_eq : packF64FromRounded false e2 q = f64PosInf ↔
      (packF64FromRounded false e2 q).toNat = 2047 * 2 ^ 52 := by
    rw [← f64PosInf_toNat]
    exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [hmag_eq]
  by_cases he1024 : 1024 ≤ e2
  · have hnotlt : ¬(e2 < -1022) := by omega
    rw [packF64FromRounded_toNat_normal hnotlt (hb.2 hnotlt).1 (hb.2 hnotlt).2]
    have hge_min : 2047 * 2 ^ 52 ≤ (e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52) := by
      have hge1 : 2047 ≤ (e2 + 1023).toNat := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right _ hge1) (Nat.le_add_right _ _)
    rw [Nat.min_eq_left hge_min]
    simp only [iff_true]
    unfold IsRatLog2 at hl
    have he0 : e2 ≥ 0 := by omega
    simp only [he0, ↓reduceIte] at hl
    have h1 : den * 2 ^ 1024 ≤ den * 2 ^ e2.toNat :=
      Nat.mul_le_mul_left den (@Nat.pow_le_pow_right 2 (by decide) 1024 e2.toNat (by clear hl; omega))
    have h2 : den * (2 ^ 54 - 1) * 2 ^ 970 < den * 2 ^ 1024 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ovf_lt_pow2_1024 hd
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 hl.1))
  · by_cases he1023 : e2 = 1023
    · have hnotlt : ¬(e2 < -1022) := by omega
      have hqb := hb.2 hnotlt
      rw [packF64FromRounded_toNat_normal hnotlt hqb.1 hqb.2]
      have he2_val : (e2 + 1023).toNat = 2046 := by omega
      rw [he2_val]
      have hsc : sc = (num, den * 2 ^ 971) := by
        dsimp only [sc]
        rw [he1023, show max (-1074 : Int) (1023 - 52) = 971 by decide]
        unfold scaleByPow2
        simp only [show (971 : Int) ≥ 0 by decide, ↓reduceIte, Nat.shiftLeft_eq]
        have h971 : (971 : Int).toNat = 971 := rfl
        rw [h971]
      have hrpos : 0 < den * 2 ^ 971 := Nat.mul_pos hd (@Nat.pow_pos 2 971 (by decide))
      have hrne : IsRneQuot num (den * 2 ^ 971) q := by
        rw [← hq_def, hsc]; exact isRneQuot_rneQuot hrpos
      have hthresh : (2 * 2 ^ 53 - 1) * (den * 2 ^ 971) =
          2 * (den * (2 ^ 54 - 1) * 2 ^ 970) := by
        have h1 := congrArg (den * ·) rne_1023_thresh_eq
        generalize 2 ^ 970 = p0 at h1 ⊢
        generalize 2 ^ 971 = p1 at h1 ⊢
        calc (2 * 2 ^ 53 - 1) * (den * p1)
            = den * ((2 * 2 ^ 53 - 1) * p1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 * 2 ^ 53 - 1) den, Nat.mul_assoc]
          _ = den * (2 * ((2 ^ 54 - 1) * p0)) := h1
          _ = 2 * (den * (2 ^ 54 - 1) * p0) := by
              rw [← Nat.mul_assoc, Nat.mul_comm den 2, Nat.mul_assoc, Nat.mul_assoc]
      constructor
      · intro hge
        have hq_eq : q = 2 ^ 53 := by
          rw [← hq_def, hsc]
          apply rneQuot_eq_of_isRneQuot hrpos
          unfold IsRneQuot
          have hne0 : (2 ^ 53 : Nat) ≠ 0 := by decide
          have hev : (2 ^ 53 : Nat) % 2 = 0 := by decide
          simp only [hne0, hev, ↓reduceIte]
          rw [hthresh]
          refine ⟨Nat.mul_le_mul_left 2 hge, ?_⟩
          unfold IsRatLog2 at hl
          rw [he1023] at hl; simp only [show (1023 : Int) ≥ 0 by decide, ↓reduceIte] at hl
          have hpow1024 : 2 ^ ((1023 : Int).toNat + 1) = 2 ^ 53 * 2 ^ 971 := by decide +kernel
          have hlt_raw := hl.2
          rw [hpow1024] at hlt_raw
          generalize (2 ^ 971 : Nat) = p971 at hlt_raw ⊢
          have h1024_eq : den * (2 ^ 53 * p971) = 2 ^ 53 * (den * p971) := Nat.mul_left_comm _ _ _
          have hlt2 : 2 * num < 2 * (2 ^ 53 * (den * p971)) := by
            rw [← h1024_eq]; exact Nat.mul_lt_mul_of_pos_left hlt_raw (by decide)
          have hle_rhs : 2 * (2 ^ 53 * (den * p971)) ≤ (2 * 2 ^ 53 + 1) * (den * p971) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by decide : 2 * 2 ^ 53 ≤ 2 * 2 ^ 53 + 1)
          exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt2 hle_rhs)
        rw [hq_eq]
        decide
      · intro hmin
        have hq_eq : q = 2 ^ 53 := by
          clear hsc hrpos hrne hthresh hq_def hl hrat_eq hmag_eq
          by_cases hlt53 : q < 2 ^ 53
          · have hlt_sum : 2046 * 2 ^ 52 + (q - 2 ^ 52) < 2047 * 2 ^ 52 := by omega
            rw [Nat.min_eq_right (Nat.le_of_lt hlt_sum)] at hmin
            omega
          · omega
        rw [hq_eq] at hrne
        unfold IsRneQuot at hrne
        have hne0 : (2 ^ 53 : Nat) ≠ 0 := by decide
        have hev : (2 ^ 53 : Nat) % 2 = 0 := by decide
        simp only [hne0, hev, ↓reduceIte] at hrne
        rw [hthresh] at hrne
        exact Nat.le_of_mul_le_mul_left hrne.1 (by decide : 0 < 2)
    · have he_le : e2 ≤ 1022 := by omega
      have hnum_lt : ¬(num ≥ den * (2 ^ 54 - 1) * 2 ^ 970) := by
        unfold IsRatLog2 at hl
        by_cases he0 : e2 ≥ 0
        · simp only [he0, ↓reduceIte] at hl
          have h1 : den * 2 ^ (e2.toNat + 1) ≤ den * 2 ^ 1023 :=
            Nat.mul_le_mul_left den (@Nat.pow_le_pow_right 2 (by decide) (e2.toNat + 1) 1023 (by clear hl; omega))
          have h2 : den * 2 ^ 1023 < den * (2 ^ 54 - 1) * 2 ^ 970 := by
            rw [Nat.mul_assoc]
            exact Nat.mul_lt_mul_of_pos_left pow2_1023_lt_ovf hd
          exact Nat.not_le_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le hl.2 h1) h2)
        · simp only [he0, ↓reduceIte] at hl
          have h1 : num ≤ num * 2 ^ ((-e2).toNat - 1) :=
            Nat.le_mul_of_pos_right num (Nat.pow_pos (by decide))
          have h2 : den ≤ den * (2 ^ 54 - 1) * 2 ^ 970 := by
            rw [Nat.mul_assoc]
            exact Nat.le_mul_of_pos_right den ovf_pos
          exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 hl.2) h2)
      have hmag_lt : (packF64FromRounded false e2 q).toNat < 2047 * 2 ^ 52 := by
        clear hnum_lt hl
        by_cases hsub : e2 < -1022
        · rw [packF64FromRounded_toNat_subnormal hsub (hb.1 hsub)]
          exact Nat.lt_of_le_of_lt (hb.1 hsub) (by decide)
        · have hqb := hb.2 hsub
          rw [packF64FromRounded_toNat_normal hsub hqb.1 hqb.2]
          have hle2045 : (e2 + 1023).toNat ≤ 2045 := by omega
          have hsum_lt : (e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52) < 2047 * 2 ^ 52 := by
            have h1 : (e2 + 1023).toNat * 2 ^ 52 ≤ 2045 * 2 ^ 52 :=
              Nat.mul_le_mul_right _ hle2045
            omega
          exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hsum_lt
      exact ⟨fun h => absurd h hnum_lt, fun h => absurd h (Nat.ne_of_lt hmag_lt)⟩

theorem ratToF64_finite_props {num den : Nat} (hn : 0 < num) (hd : 0 < den)
    (hfin : ratToF64 false num den < f64PosInf)
    {e2 : Int} (he2 : e2 = ratLog2 num den)
    {s : Nat} (hs : s = (max (-1074) (e2 - 52) + 1074).toNat)
    {q : Nat} (hq : q = rneQuot (num * 2 ^ 1074) (den * 2 ^ s)) :
    f64SubnormalUnits (ratToF64 false num den) = q * 2 ^ s ∧
    (ratToF64 false num den).toNat % 2 = q % 2 ∧
    (¬(e2 < -1022) → s = (e2 + 1022).toNat ∧ 2 ^ 52 * (den * 2 ^ s) ≤ num * 2 ^ 1074) := by
  have hl : IsRatLog2 num den e2 := he2 ▸ isRatLog2_ratLog2 hn hd
  have hb := ratToF64_q_bounds hn hd
  dsimp only at hb
  rw [← he2] at hb
  let shift := max (-1074) (e2 - 52)
  let sc := scaleByPow2 num den shift
  -- Scale identity: `rneQuot sc.1 sc.2 = q`
  have hq_eq : rneQuot sc.1 sc.2 = q := by
    rw [hq]
    dsimp only [sc, scaleByPow2]
    by_cases hs0 : shift ≥ 0
    · simp only [hs0, ↓reduceIte, Nat.shiftLeft_eq]
      have hs_add : s = shift.toNat + 1074 := by clear hq hb hl hfin; rw [hs]; omega
      have hden_eq : den * 2 ^ s = (den * 2 ^ shift.toNat) * 2 ^ 1074 := by
        rw [hs_add, Nat.pow_add, Nat.mul_assoc]
      rw [hden_eq]
      exact (rneQuot_scale (Nat.mul_pos hd (Nat.pow_pos (by decide))) (@Nat.pow_pos 2 1074 (by decide))).symm
    · simp only [hs0, ↓reduceIte, Nat.shiftLeft_eq]
      have hs_add : (-shift).toNat + s = 1074 := by
        clear hq hb hl hfin
        have hge : -1074 ≤ shift := by dsimp only [shift]; omega
        rw [hs]; omega
      have hnum_eq : num * 2 ^ 1074 = (num * 2 ^ (-shift).toNat) * 2 ^ s := by
        rw [← hs_add, Nat.pow_add, Nat.mul_assoc]
      rw [hnum_eq]
      exact (rneQuot_scale hd (Nat.pow_pos (by decide))).symm
  have hmag_def : ratToF64 false num den = packF64FromRounded false e2 q := by
    unfold ratToF64; dsimp only; rw [← he2]; exact congrArg (packF64FromRounded false e2) hq_eq
  change (e2 < -1022 → rneQuot sc.1 sc.2 ≤ 2 ^ 52) ∧
         (¬(e2 < -1022) → 2 ^ 52 ≤ rneQuot sc.1 sc.2 ∧ rneQuot sc.1 sc.2 ≤ 2 ^ 53) at hb
  rw [hq_eq] at hb
  rw [f64SubnormalUnits_of_lt_posInf hfin, hmag_def]
  rw [hmag_def, BitVec.lt_def, f64PosInf_toNat] at hfin
  by_cases hsub : e2 < -1022
  · have hs_zero : s = 0 := by clear hq hb hl hq_eq; rw [hs]; omega
    have hq_le : q ≤ 2 ^ 52 := hb.1 hsub
    have htoNat := packF64FromRounded_toNat_subnormal hsub hq_le
    rw [htoNat, hs_zero, Nat.pow_zero, Nat.mul_one]
    refine ⟨?_, rfl, fun h => absurd hsub h⟩
    clear hq hb hl hq_eq hmag_def hfin htoNat
    by_cases hq52 : q < 2 ^ 52
    · simp [Nat.div_eq_of_lt hq52, Nat.mod_eq_of_lt hq52]
    · have hqeq : q = 2 ^ 52 := by omega
      rw [hqeq]; decide
  · have hs_eq : s = (e2 + 1022).toNat := by clear hq hb hl hq_eq; rw [hs]; omega
    have hqb := hb.2 hsub
    have htoNat := packF64FromRounded_toNat_normal hsub hqb.1 hqb.2
    have hsum_lt : (e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52) < 2047 * 2 ^ 52 := by
      clear hq hl hq_eq
      rw [htoNat] at hfin
      by_cases hge : 2047 * 2 ^ 52 ≤ (e2 + 1023).toNat * 2 ^ 52 + (q - 2 ^ 52)
      · rw [Nat.min_eq_left hge] at hfin; omega
      · omega
    rw [Nat.min_eq_right (Nat.le_of_lt hsum_lt)] at htoNat
    have he2_s : (e2 + 1023).toNat = s + 1 := by clear hq hl hq_eq; omega
    rw [he2_s] at htoNat
    rw [htoNat]
    have h52pos : 0 < 2 ^ 52 := by decide
    refine ⟨?_, ?_, fun _ => ⟨hs_eq, ?_⟩⟩
    · clear hq hl hq_eq hmag_def hfin htoNat
      by_cases hq53 : q < 2 ^ 53
      · have hrem_lt : q - 2 ^ 52 < 2 ^ 52 := by omega
        have hdiv : ((s + 1) * 2 ^ 52 + (q - 2 ^ 52)) / 2 ^ 52 = s + 1 := by
          rw [Nat.mul_comm (s + 1), Nat.mul_add_div h52pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
        have hmod : ((s + 1) * 2 ^ 52 + (q - 2 ^ 52)) % 2 ^ 52 = q - 2 ^ 52 := by
          rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrem_lt]
        rw [hdiv, hmod]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [show 2 ^ 52 + (q - 2 ^ 52) = q by omega]
      · have hqeq : q = 2 ^ 53 := by omega
        have htot : (s + 1) * 2 ^ 52 + (q - 2 ^ 52) = (s + 2) * 2 ^ 52 := by omega
        rw [htot, Nat.mul_div_cancel _ h52pos, Nat.mul_mod_left]
        have hs2_ne : s + 2 ≠ 0 := by omega
        have hs2_sub : s + 2 - 1 = 1 + s := by omega
        simp only [hs2_ne, ↓reduceIte, Nat.add_zero, hs2_sub]
        rw [hqeq, Nat.pow_add, ← Nat.mul_assoc]
    · clear hq hl hq_eq hmag_def hfin htoNat
      omega
    · clear hq hq_eq hmag_def hfin htoNat
      unfold IsRatLog2 at hl
      have hlhs : 2 ^ 52 * (den * 2 ^ s) = den * 2 ^ (s + 52) := by
        rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_comm 52 s]
      rw [hlhs]
      by_cases he0 : e2 ≥ 0
      · simp only [he0, ↓reduceIte] at hl
        have hexp : s + 52 = e2.toNat + 1074 := by clear hl; omega
        rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hl.1
      · simp only [he0, ↓reduceIte] at hl
        have hexp : (-e2).toNat + (s + 52) = 1074 := by clear hl; omega
        calc den * 2 ^ (s + 52)
            ≤ (num * 2 ^ (-e2).toNat) * 2 ^ (s + 52) := Nat.mul_le_mul_right _ hl.1
          _ = num * 2 ^ 1074 := by rw [Nat.mul_assoc, ← Nat.pow_add, hexp]

/-! ## 4. Rational Formulation `RatRoundsTiesToEvenAux` -/

/-- Auxiliary rational decomposition of `F64RoundsTiesToEven` parameterized by `ovf` and `pow1074`
    so `simp` / `rw` / `omega` never evaluate large literal exponents `2 ^ 970` or `2 ^ 1074`. -/
def RatRoundsTiesToEvenAux (ovf pow1074 : Nat) (neg : Bool) (m num den : Nat) (bits : BitVec 64) : Prop :=
  let mag := bits &&& 0x7fff_ffff_ffff_ffff#64
  bits.msb = neg ∧
  if m = 0 then
    mag = 0#64
  else if num ≥ den * ovf then
    mag = f64PosInf
  else
    mag < f64PosInf ∧
    ∀ alt : BitVec 64, alt < f64PosInf →
      (Int.ofNat (num * pow1074) - Int.ofNat (f64SubnormalUnits mag * den)).natAbs ≤
        (Int.ofNat (num * pow1074) - Int.ofNat (f64SubnormalUnits alt * den)).natAbs ∧
      ((Int.ofNat (num * pow1074) - Int.ofNat (f64SubnormalUnits mag * den)).natAbs =
        (Int.ofNat (num * pow1074) - Int.ofNat (f64SubnormalUnits alt * den)).natAbs →
        alt ≠ mag → mag.getLsbD 0 = false)

theorem f64RoundsTiesToEven_iff_rat (neg : Bool) (m : Nat) (e10 : Int) (bits : BitVec 64) :
    F64RoundsTiesToEven neg m e10 bits ↔
      if e10 ≥ 0 then
        RatRoundsTiesToEvenAux ((2 ^ 54 - 1) * 2 ^ 970) (2 ^ 1074) neg m (m * 10 ^ e10.toNat) 1 bits
      else
        RatRoundsTiesToEvenAux ((2 ^ 54 - 1) * 2 ^ 970) (2 ^ 1074) neg m m (10 ^ (-e10).toNat) bits := by
  have hmul_assoc : ∀ d a b : Nat, d * a * b = d * (a * b) := fun d a b => Nat.mul_assoc d a b
  unfold F64RoundsTiesToEven f64Abs
  generalize (2 ^ 54 - 1 : Nat) = c54
  generalize (2 ^ 970 : Nat) = c970
  generalize (2 ^ 1074 : Nat) = c1074
  by_cases he : e10 ≥ 0
  · simp only [he, ↓reduceIte, RatRoundsTiesToEvenAux, hmul_assoc]
  · simp only [he, ↓reduceIte, RatRoundsTiesToEvenAux, hmul_assoc]

theorem ratRoundsTiesToEven_zero (ovf pow1074 : Nat) (neg : Bool) (num den : Nat) :
    RatRoundsTiesToEvenAux ovf pow1074 neg 0 num den (if neg then 0x8000000000000000#64 else 0#64) := by
  unfold RatRoundsTiesToEvenAux
  dsimp only
  simp only [↓reduceIte]
  cases neg <;> decide

theorem ratRoundsTiesToEven_unique {ovf pow1074 : Nat} {neg : Bool} {m num den : Nat} (hd : 0 < den)
    {b₁ b₂ : BitVec 64}
    (h₁ : RatRoundsTiesToEvenAux ovf pow1074 neg m num den b₁)
    (h₂ : RatRoundsTiesToEvenAux ovf pow1074 neg m num den b₂) :
    b₁ = b₂ := by
  unfold RatRoundsTiesToEvenAux at h₁ h₂
  dsimp only at h₁ h₂
  apply eq_of_msb_eq_and_mag_eq (h₁.1.trans h₂.1.symm)
  rcases h₁ with ⟨_, h₁⟩
  rcases h₂ with ⟨_, h₂⟩
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte] at h₁ h₂
    exact h₁.trans h₂.symm
  · simp only [hm, ↓reduceIte] at h₁ h₂
    by_cases hovf : num ≥ den * ovf
    · simp only [hovf, ↓reduceIte] at h₁ h₂
      exact h₁.trans h₂.symm
    · simp only [hovf, ↓reduceIte] at h₁ h₂
      clear hovf
      generalize num * pow1074 = X at h₁ h₂
      generalize hmag₁ : b₁ &&& 0x7fff_ffff_ffff_ffff#64 = mag₁ at h₁
      generalize hmag₂ : b₂ &&& 0x7fff_ffff_ffff_ffff#64 = mag₂ at h₂
      rcases h₁ with ⟨hfin₁, hall₁⟩
      rcases h₂ with ⟨hfin₂, hall₂⟩
      have no_lt : ∀ (c₁ c₂ : BitVec 64),
          c₁ < c₂ → c₁ < f64PosInf → c₂ < f64PosInf →
          (∀ alt < f64PosInf,
            (Int.ofNat X - Int.ofNat (f64SubnormalUnits c₁ * den)).natAbs ≤
              (Int.ofNat X - Int.ofNat (f64SubnormalUnits alt * den)).natAbs ∧
            ((Int.ofNat X - Int.ofNat (f64SubnormalUnits c₁ * den)).natAbs =
              (Int.ofNat X - Int.ofNat (f64SubnormalUnits alt * den)).natAbs →
              alt ≠ c₁ → c₁.getLsbD 0 = false)) →
          (∀ alt < f64PosInf,
            (Int.ofNat X - Int.ofNat (f64SubnormalUnits c₂ * den)).natAbs ≤
              (Int.ofNat X - Int.ofNat (f64SubnormalUnits alt * den)).natAbs ∧
            ((Int.ofNat X - Int.ofNat (f64SubnormalUnits c₂ * den)).natAbs =
              (Int.ofNat X - Int.ofNat (f64SubnormalUnits alt * den)).natAbs →
              alt ≠ c₂ → c₂.getLsbD 0 = false)) → False := by
        intro c₁ c₂ hlt hc₁ hc₂ ha₁ ha₂
        have hc₁₂ := ha₁ c₂ hc₂
        have hc₂₁ := ha₂ c₁ hc₁
        have hne₂₁ : c₂ ≠ c₁ := fun h => by subst h; exact BitVec.lt_irrefl _ hlt
        have hd_eq :
            (Int.ofNat X - Int.ofNat (f64SubnormalUnits c₁ * den)).natAbs =
            (Int.ofNat X - Int.ofNat (f64SubnormalUnits c₂ * den)).natAbs :=
          Nat.le_antisymm hc₁₂.1 hc₂₁.1
        have hev₁ : c₁.toNat % 2 = 0 :=
          (getLsbD_zero_eq_false_iff c₁).mp (hc₁₂.2 hd_eq hne₂₁)
        have hev₂ : c₂.toNat % 2 = 0 :=
          (getLsbD_zero_eq_false_iff c₂).mp (hc₂₁.2 hd_eq.symm hne₂₁.symm)
        rw [BitVec.lt_def] at hlt
        have hc₂_lt64 : c₂.toNat < 2 ^ 64 := c₂.isLt
        have hmid_lt : c₁.toNat + 1 < c₂.toNat := by omega
        let mid : BitVec 64 := BitVec.ofNat 64 (c₁.toNat + 1)
        have hmid_toNat : mid.toNat = c₁.toNat + 1 :=
          Nat.mod_eq_of_lt (Nat.lt_trans hmid_lt hc₂_lt64)
        have hc₁_mid : c₁ < mid := by rw [BitVec.lt_def, hmid_toNat]; omega
        have hmid_c₂ : mid < c₂ := by rw [BitVec.lt_def, hmid_toNat]; exact hmid_lt
        have hmid_fin : mid < f64PosInf := BitVec.lt_trans hmid_c₂ hc₂
        have hu₁ : f64SubnormalUnits c₁ * den < f64SubnormalUnits mid * den :=
          Nat.mul_lt_mul_of_pos_right (f64SubnormalUnits_strictMono hc₁_mid hmid_fin) hd
        have hu₂ : f64SubnormalUnits mid * den < f64SubnormalUnits c₂ * den :=
          Nat.mul_lt_mul_of_pos_right (f64SubnormalUnits_strictMono hmid_c₂ hc₂) hd
        exact Nat.not_le_of_gt (natDist_strict_mid hu₁ hu₂ hd_eq) (ha₁ mid hmid_fin).1
      by_cases hlt : mag₁ < mag₂
      · exact False.elim (no_lt mag₁ mag₂ hlt hfin₁ hfin₂ hall₁ hall₂)
      · by_cases hgt : mag₂ < mag₁
        · exact False.elim (no_lt mag₂ mag₁ hgt hfin₂ hfin₁ hall₂ hall₁)
        · apply BitVec.eq_of_toNat_eq
          rw [BitVec.lt_def] at hlt hgt
          omega

theorem ratToF64_roundsTiesToEven {ovf pow1074 : Nat}
    (hovf_def : ovf = (2 ^ 54 - 1) * 2 ^ 970) (hp1074_def : pow1074 = 2 ^ 1074)
    (neg : Bool) {m num den : Nat}
    (hm : m ≠ 0) (hn : 0 < num) (hd : 0 < den) :
    RatRoundsTiesToEvenAux ovf pow1074 neg m num den (ratToF64 neg num den) := by
  have hovf_iff : num ≥ den * ovf ↔ ratToF64 false num den = f64PosInf := by
    have h := ratToF64_overflow_iff hn hd
    have heq : den * ovf = den * (2 ^ 54 - 1) * 2 ^ 970 := by
      rw [hovf_def, Nat.mul_assoc]
    exact ⟨fun hge => h.mp (heq ▸ hge), fun hr => heq.symm ▸ h.mpr hr⟩
  clear hovf_def
  unfold RatRoundsTiesToEvenAux
  dsimp only
  generalize hmag_def : ratToF64 false num den = mag
  have hmag_le_inf : mag.toNat ≤ f64PosInf.toNat := by
    rw [← hmag_def]; exact ratToF64_toNat_le_posInf hn hd
  have hmag_lt63 : mag.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hmag_le_inf (by decide)
  have hsign : ratToF64 neg num den =
      if neg then 0x8000000000000000#64 ||| mag else mag := by
    rw [← hmag_def]; unfold ratToF64; exact packF64FromRounded_sign neg _ _
  rw [hsign]
  obtain ⟨hmsb, hmag_mask⟩ := sign_or_msb_and_mag neg hmag_lt63
  refine ⟨hmsb, ?_⟩
  simp only [hm, ↓reduceIte, hmag_mask]
  by_cases hovf : num ≥ den * ovf
  · simp only [hovf, ↓reduceIte, ← hmag_def]
    exact hovf_iff.mp hovf
  · simp only [hovf, ↓reduceIte]
    have hne_inf : mag ≠ f64PosInf := by
      rw [← hmag_def]; exact fun h => hovf (hovf_iff.mpr h)
    clear hovf hovf_iff
    have hfin : mag < f64PosInf := by
      rw [BitVec.lt_def]
      have hne : mag.toNat ≠ f64PosInf.toNat := fun h => hne_inf (BitVec.eq_of_toNat_eq h)
      omega
    refine ⟨hfin, fun alt halt => ?_⟩
    generalize he2_def : ratLog2 num den = e2
    generalize hs_def : (max (-1074) (e2 - 52) + 1074).toNat = s
    generalize hX_def : num * pow1074 = X
    generalize hD_def : den * 2 ^ s = D
    generalize hq_def : rneQuot X D = q
    have hfin_raw : ratToF64 false num den < f64PosInf := hmag_def.symm ▸ hfin
    have hX_raw : num * 2 ^ 1074 = X := hp1074_def ▸ hX_def
    clear hp1074_def hX_def
    have hq_arg : q = rneQuot (num * 2 ^ 1074) (den * 2 ^ s) := by
      subst hX_raw; subst hD_def; exact hq_def.symm
    obtain ⟨hu_mag, hpar_mag, hnorm_bound⟩ := ratToF64_finite_props (q := q) hn hd hfin_raw
      he2_def.symm hs_def.symm hq_arg
    rw [hmag_def] at hu_mag hpar_mag
    have hnorm_bound' : ¬(e2 < -1022) → 2 ^ 52 * D ≤ X := fun h => by
      have hb := (hnorm_bound h).2
      rwa [hD_def, hX_raw] at hb
    clear hnorm_bound hX_raw
    have hD_pos : 0 < D := by rw [← hD_def]; exact Nat.mul_pos hd (Nat.pow_pos (by decide))
    have hq_rne : IsRneQuot X D q := by rw [← hq_def]; exact isRneQuot_rneQuot hD_pos
    have hu_mag_den : f64SubnormalUnits mag * den = q * D := by
      rw [hu_mag, Nat.mul_assoc, Nat.mul_comm (2 ^ s) den, hD_def]
    by_cases hsub : e2 < -1022
    · have hs0 : s = 0 := by rw [← hs_def]; omega
      have hD_eq : D = den := by rw [← hD_def, hs0, Nat.pow_zero, Nat.mul_one]
      let k := f64SubnormalUnits alt
      have hkD : f64SubnormalUnits alt * den = k * D := by rw [hD_eq]
      obtain ⟨hd_le, hd_tie⟩ := isRneQuot_nearest_even hD_pos hq_rne k
      rw [hu_mag_den, hkD]
      refine ⟨hd_le, fun hd_eq hne => ?_⟩
      have hkq : k ≠ q := by
        intro hkeq
        apply hne
        apply f64SubnormalUnits_inj halt hfin
        change k = f64SubnormalUnits mag
        rw [hu_mag, hs0, Nat.pow_zero, Nat.mul_one, hkeq]
      rw [getLsbD_zero_eq_false_iff, hpar_mag]
      exact hd_tie hd_eq hkq
    · have hlow_X := hnorm_bound' hsub
      generalize hea_def : alt.toNat / 2 ^ 52 = ea
      generalize hma_def : alt.toNat % 2 ^ 52 = ma
      have hma : ma < 2 ^ 52 := by rw [← hma_def]; exact Nat.mod_lt _ (by decide)
      have hu_alt := f64SubnormalUnits_of_lt_posInf halt
      rw [hea_def, hma_def] at hu_alt
      by_cases hea : s + 1 ≤ ea
      · have hea0 : ea ≠ 0 := by omega
        let k := (2 ^ 52 + ma) * 2 ^ (ea - 1 - s)
        have hu_grid : f64SubnormalUnits alt = k * 2 ^ s := by
          rw [hu_alt]
          simp only [hea0, ↓reduceIte]
          dsimp only [k]
          rw [Nat.mul_assoc, ← Nat.pow_add, show ea - 1 - s + s = ea - 1 by omega]
        have hkD : f64SubnormalUnits alt * den = k * D := by
          rw [hu_grid, Nat.mul_assoc, Nat.mul_comm (2 ^ s) den, hD_def]
        obtain ⟨hd_le, hd_tie⟩ := isRneQuot_nearest_even hD_pos hq_rne k
        rw [hu_mag_den, hkD]
        refine ⟨hd_le, fun hd_eq hne => ?_⟩
        have hkq : k ≠ q := by
          intro hkeq
          apply hne
          apply f64SubnormalUnits_inj halt hfin
          rw [hu_grid, hu_mag, hkeq]
        rw [getLsbD_zero_eq_false_iff, hpar_mag]
        exact hd_tie hd_eq hkq
      · -- Lower binade (`ea ≤ s`): `f64SubnormalUnits alt < 2 ^ 52 * 2 ^ s`, dominated by `k = 2 ^ 52`
        have hu_lt : f64SubnormalUnits alt < 2 ^ 52 * 2 ^ s := by
          rw [hu_alt]
          by_cases hea0 : ea = 0
          · simp only [hea0, ↓reduceIte]
            calc ma < 2 ^ 52 := hma
              _ = 2 ^ 52 * 1 := (Nat.mul_one _).symm
              _ ≤ 2 ^ 52 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))
          · simp only [hea0, ↓reduceIte]
            have hlt2 : 2 ^ 52 + ma < 2 ^ 52 * 2 ^ 1 := by omega
            have hstep : (2 ^ 52 + ma) * 2 ^ (ea - 1) < 2 ^ 52 * 2 ^ ea := by
              calc (2 ^ 52 + ma) * 2 ^ (ea - 1) < (2 ^ 52 * 2 ^ 1) * 2 ^ (ea - 1) :=
                    Nat.mul_lt_mul_of_pos_right hlt2 (Nat.pow_pos (by decide))
                _ = 2 ^ 52 * (2 ^ 1 * 2 ^ (ea - 1)) := by rw [Nat.mul_assoc]
                _ = 2 ^ 52 * 2 ^ ea := by
                    rw [← Nat.pow_add, show 1 + (ea - 1) = ea by omega]
            exact Nat.lt_of_lt_of_le hstep
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        have halt_lt_grid : f64SubnormalUnits alt * den < 2 ^ 52 * D := by
          have hmul := Nat.mul_lt_mul_of_pos_right hu_lt hd
          rwa [Nat.mul_assoc, Nat.mul_comm (2 ^ s) den, hD_def] at hmul
        have hc0_le := (isRneQuot_nearest_even hD_pos hq_rne (2 ^ 52)).1
        have hstrict := Nat.lt_of_le_of_lt hc0_le (natDist_mono_below halt_lt_grid hlow_X)
        rw [hu_mag_den]
        exact ⟨Nat.le_of_lt hstrict, fun hd_eq _ => absurd hd_eq (Nat.ne_of_lt hstrict)⟩

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

namespace VerifiedLibraries.RustStd.Pure.Float

open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-- **Uniqueness of `F64RoundsTiesToEven`**: at most one IEEE 754 binary64 bit pattern satisfies
    `F64RoundsTiesToEven neg m e10`. -/
theorem roundsTiesToEven_unique {neg : Bool} {m : Nat} {e10 : Int} {b₁ b₂ : BitVec 64}
    (h₁ : F64RoundsTiesToEven neg m e10 b₁) (h₂ : F64RoundsTiesToEven neg m e10 b₂) :
    b₁ = b₂ := by
  have h₁' := (f64RoundsTiesToEven_iff_rat neg m e10 b₁).mp h₁
  have h₂' := (f64RoundsTiesToEven_iff_rat neg m e10 b₂).mp h₂
  clear h₁ h₂
  generalize ((2 ^ 54 - 1) * 2 ^ 970 : Nat) = ovf at h₁' h₂'
  generalize (2 ^ 1074 : Nat) = pow1074 at h₁' h₂'
  by_cases he : e10 ≥ 0
  · simp only [he, ↓reduceIte] at h₁' h₂'
    exact ratRoundsTiesToEven_unique Nat.zero_lt_one h₁' h₂'
  · simp only [he, ↓reduceIte] at h₁' h₂'
    exact ratRoundsTiesToEven_unique (Nat.pow_pos (by decide)) h₁' h₂'

/-- **Soundness of `decToF64`**: on every sign, significand, and base-10 exponent, the executable
    pure-integer `decToF64` conversion satisfies `F64RoundsTiesToEven`. -/
theorem decToF64_roundsTiesToEven (neg : Bool) (m : Nat) (e10 : Int) :
    F64RoundsTiesToEven neg m e10 (decToF64 neg m e10) := by
  apply (f64RoundsTiesToEven_iff_rat neg m e10 (decToF64 neg m e10)).mpr
  generalize hovf : ((2 ^ 54 - 1) * 2 ^ 970 : Nat) = ovf
  generalize hp1074 : (2 ^ 1074 : Nat) = pow1074
  by_cases hm0 : m = 0
  · subst hm0
    clear hovf hp1074
    rw [decToF64_zero]
    by_cases he : e10 ≥ 0
    · simp only [he, ↓reduceIte]; exact ratRoundsTiesToEven_zero ovf pow1074 neg _ _
    · simp only [he, ↓reduceIte]; exact ratRoundsTiesToEven_zero ovf pow1074 neg _ _
  · have hm : 0 < m := by clear hovf hp1074; omega
    have hdec := decToF64_eq_ratToF64 neg hm e10
    by_cases he : e10 ≥ 0
    · simp only [he, ↓reduceIte] at hdec ⊢
      rw [hdec]
      exact ratToF64_roundsTiesToEven hovf.symm hp1074.symm neg hm0
        (Nat.mul_pos hm (Nat.pow_pos (by decide))) Nat.zero_lt_one
    · simp only [he, ↓reduceIte] at hdec ⊢
      rw [hdec]
      exact ratToF64_roundsTiesToEven hovf.symm hp1074.symm neg hm0 hm (Nat.pow_pos (by decide))

/-- **Exact Equivalence of `decToF64` and `F64RoundsTiesToEven`**: `decToF64 neg m e10` equals
    `bits` if and only if `bits` satisfies the declarative IEEE 754-2008 §4.3.1
    `F64RoundsTiesToEven` specification. -/
theorem decToF64_iff_roundsTiesToEven (neg : Bool) (m : Nat) (e10 : Int) (bits : BitVec 64) :
    decToF64 neg m e10 = bits ↔ F64RoundsTiesToEven neg m e10 bits :=
  ⟨fun h => h ▸ decToF64_roundsTiesToEven neg m e10,
   fun h => roundsTiesToEven_unique (decToF64_roundsTiesToEven neg m e10) h⟩

end VerifiedLibraries.RustStd.Pure.Float

end
