/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts

/-!
# Pure 128-Bit Unsigned Division Arithmetic (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivPure`)

Pure arithmetic lemmas for all five branches of `compiler_builtins::int::specialized_div_rem::u128_div_rem`:
- Euclidean division uniqueness for `(lo, hi)` 128-bit register pairs
- Two-limb carry/borrow arithmetic (`ADDS`/`ADC`, `SUBS`/`SBC`, 192-bit `u128 × u64`)
- 128-bit `clz128` characterization and branch guards
- Universal 128-bit shift gadgets (`shr128`, `shl128`)
- Branch 1 (`lz_d ≤ lz_n`), Branch 2 (`64`-bit), Branch 3 (3-limb `d < 2^32`),
  Branch 4 (normalized trial quotient `q_hat`), and Branch 5 (long-division loop step invariant)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.U128DivPure

open Arm64 AtomSep VerifiedLibraries.RustStd

private theorem bv_toNat_pos_of_ne_zero {w : Nat} {x : BitVec w} (h : x ≠ 0#w) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))

private theorem two_pow_128_eq : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
private theorem two_pow_64_eq : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]

private theorem clz_loop_le {n : Nat} (bv : BitVec n) (k : Nat) :
    AsmCore.countLeadingZeros.loop bv k ≤ n := by
  induction k with
  | zero => simp [AsmCore.countLeadingZeros.loop]
  | succ k ih =>
    simp only [AsmCore.countLeadingZeros.loop]
    split <;> omega

private theorem countLeadingZeros_le {n : Nat} (bv : BitVec n) :
    Arm64.countLeadingZeros bv ≤ n :=
  clz_loop_le bv n

private theorem clz_loop_eq_iff {n : Nat} (bv : BitVec n) {k : Nat} (hk : k ≤ n) :
    AsmCore.countLeadingZeros.loop bv k = n ↔ ∀ i, i < k → bv.getLsbD i = false := by
  induction k with
  | zero => simp [AsmCore.countLeadingZeros.loop]
  | succ k ih =>
    simp only [AsmCore.countLeadingZeros.loop]
    by_cases h : bv.getLsbD k = true
    · simp only [h, ↓reduceIte]
      constructor
      · intro h0; omega
      · intro hall; have := hall k (by omega); simp [h] at this
    · have hf : bv.getLsbD k = false := by cases hbv : bv.getLsbD k <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h1 i hi
        by_cases hik : i = k
        · subst hik; exact hf
        · exact (ih (by omega)).mp h1 i (by omega)
      · intro hall
        exact (ih (by omega)).mpr (fun i hi => hall i (by omega))

private theorem countLeadingZeros_eq_width_iff {n : Nat} (bv : BitVec n) :
    Arm64.countLeadingZeros bv = n ↔ bv = 0#n := by
  rw [Arm64.countLeadingZeros, clz_loop_eq_iff bv (Nat.le_refl n)]
  constructor
  · intro hall
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simpa [BitVec.getLsbD_zero] using hall i hi
  · intro h0 i _; subst h0; simp

private theorem countLeadingZeros_lt_of_ne_zero {n : Nat} {bv : BitVec n} (hne : bv ≠ 0#n) :
    Arm64.countLeadingZeros bv < n := by
  have hle := countLeadingZeros_le bv
  have hne' : Arm64.countLeadingZeros bv ≠ n := fun h => hne ((countLeadingZeros_eq_width_iff bv).mp h)
  omega

private theorem clz_loop_pow2_bounds {n : Nat} (bv : BitVec n) {k : Nat} (hk : k ≤ n)
    (hhi : ∀ i, k ≤ i → i < n → bv.getLsbD i = false)
    (hlt : AsmCore.countLeadingZeros.loop bv k < n) :
    2 ^ (n - 1 - AsmCore.countLeadingZeros.loop bv k) ≤ bv.toNat ∧
    bv.toNat < 2 ^ (n - AsmCore.countLeadingZeros.loop bv k) := by
  induction k with
  | zero => simp [AsmCore.countLeadingZeros.loop] at hlt
  | succ k ih =>
    simp only [AsmCore.countLeadingZeros.loop] at hlt ⊢
    by_cases h : bv.getLsbD k = true
    · simp only [h, ↓reduceIte]
      have hk_lt : k < n := by omega
      have hsub1 : n - 1 - (n - 1 - k) = k := by omega
      have hsub2 : n - (n - 1 - k) = k + 1 := by omega
      rw [hsub1, hsub2]
      constructor
      · have htb : bv.toNat.testBit k = true := by
          simpa [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, hk_lt] using h
        rw [Nat.testBit_eq_decide_div_mod_eq] at htb
        have hdiv : bv.toNat / 2 ^ k ≠ 0 := fun h0 => by simp [h0] at htb
        have hpos : 1 ≤ bv.toNat / 2 ^ k := Nat.pos_of_ne_zero hdiv
        have hdm := Nat.div_add_mod bv.toNat (2 ^ k)
        have hmul := Nat.mul_le_mul_left (2 ^ k) hpos
        rw [Nat.mul_one] at hmul
        omega
      · exact Classical.byContradiction fun hge => by
          have hge' : 2 ^ (k + 1) ≤ bv.toNat := by omega
          have hdiv_ne : bv.toNat / 2 ^ (k + 1) ≠ 0 := fun h0 => by
            have hdm := Nat.div_add_mod bv.toNat (2 ^ (k + 1))
            have hltm := Nat.mod_lt bv.toNat (Nat.two_pow_pos (k + 1))
            rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
            omega
          have hne_shr : (bv >>> (k + 1)) ≠ 0#n := by
            intro h0
            have ht := congrArg BitVec.toNat h0
            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero] at ht
            exact hdiv_ne ht
          have hex : ∃ m, m < n ∧ (bv >>> (k + 1)).getLsbD m = true :=
            Classical.byContradiction fun hall => hne_shr <| by
              apply BitVec.eq_of_getLsbD_eq; intro m hm
              simp only [BitVec.getLsbD_zero]
              cases hb : (bv >>> (k + 1)).getLsbD m
              · rfl
              · exact False.elim (hall ⟨m, hm, hb⟩)
          rcases hex with ⟨m, _, hm⟩
          rw [BitVec.getLsbD_ushiftRight] at hm
          have hlt' : k + 1 + m < n := Classical.byContradiction fun hge2 => by
            have := BitVec.getLsbD_of_ge bv (k + 1 + m) (by omega)
            simp [hm] at this
          have := hhi (k + 1 + m) (by omega) hlt'
          simp [hm] at this
    · have hf : bv.getLsbD k = false := by cases hbv : bv.getLsbD k <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have hhi' : ∀ i, k ≤ i → i < n → bv.getLsbD i = false := fun i hi1 hi2 => by
        by_cases hik : i = k
        · subst hik; exact hf
        · exact hhi i (by omega) hi2
      exact ih (by omega) hhi' hlt

private theorem countLeadingZeros_pow2_bounds {n : Nat} {bv : BitVec n} (hne : bv ≠ 0#n) :
    2 ^ (n - 1 - Arm64.countLeadingZeros bv) ≤ bv.toNat ∧
    bv.toNat < 2 ^ (n - Arm64.countLeadingZeros bv) :=
  clz_loop_pow2_bounds bv (Nat.le_refl n) (fun _ h1 h2 => by omega) (countLeadingZeros_lt_of_ne_zero hne)

private theorem bv64_and_two_pow_sub_one_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt : x.toNat % 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by omega) hk)
  have heq : x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_eq_getElem,
      BitVec.getElem_eq_testBit_toNat]
    by_cases hik : i < k
    · have h1 : (2 ^ k - 1).testBit i = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
        have hdiv : (2 ^ k - 1) / 2 ^ i = 2 ^ (k - i) - 1 := by
          rw [hpow, show 2 ^ i * 2 ^ (k - i) - 1 = (2 ^ i - 1) + 2 ^ i * (2 ^ (k - i) - 1) by
            have h1 := Nat.two_pow_pos i; have h2 := Nat.two_pow_pos (k - i)
            have hle := Nat.le_mul_of_pos_right (2 ^ i) h2
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
            Nat.div_eq_of_lt (by have := Nat.two_pow_pos i; omega), Nat.zero_add]
        have hodd : (2 ^ (k - i) - 1) % 2 = 1 := by
          have hki : k - i = (k - i - 1) + 1 := by omega
          rw [hki, Nat.pow_succ]
          have := Nat.two_pow_pos (k - i - 1); omega
        rw [hdiv, hodd]; decide
      rw [h1, Bool.and_true, Nat.testBit_mod_two_pow]
      simp [hik]
    · have h1 : (2 ^ k - 1).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by have := Nat.two_pow_pos k; omega : 2 ^ k - 1 < 2 ^ k)
              (Nat.pow_le_pow_right (by omega) (by omega)))]
        decide
      rw [h1, Bool.and_false, Nat.testBit_mod_two_pow]
      simp [hik]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem bv64_shl_or_and_toNat {a b : BitVec 64} {k : Nat} (hk : k ≤ 64)
    (ha : a.toNat * 2 ^ k < 2 ^ 64) :
    ((a <<< k) ||| (b &&& BitVec.ofNat 64 (2 ^ k - 1))).toNat = a.toNat * 2 ^ k + b.toNat % 2 ^ k := by
  have hmod_lt := Nat.mod_lt b.toNat (Nat.two_pow_pos k)
  have hsum_lt : a.toNat * 2 ^ k + b.toNat % 2 ^ k < 2 ^ 64 := by
    have hpow : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
    rcases hpow with ⟨m, hm⟩
    have : a.toNat < m := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul_right (2 ^ k) (by omega : m ≤ a.toNat)
      rw [Nat.mul_comm] at hm; omega
    have := Nat.mul_le_mul_right (2 ^ k) (by omega : a.toNat + 1 ≤ m)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm] at hm; omega
  have heq : ((a <<< k) ||| (b &&& BitVec.ofNat 64 (2 ^ k - 1))) =
      BitVec.ofNat 64 (a.toNat * 2 ^ k + b.toNat % 2 ^ k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    have hlo_bit : (b &&& BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = (b.toNat % 2 ^ k).testBit i := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
          bv64_and_two_pow_sub_one_toNat b hk]
    rw [hlo_bit]
    by_cases hik : i < k
    · simp only [hik, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
      have heven : 2 ∣ 2 ^ (k - i) := by
        have : k - i = (k - i - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      rcases heven with ⟨q, hq⟩
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hpow, ← Nat.mul_assoc, Nat.mul_comm a.toNat (2 ^ i), Nat.mul_assoc,
          Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
          hq, Nat.mul_left_comm a.toNat 2 q, Nat.add_mul_mod_self_left]
    · have hhi0 : (b.toNat % 2 ^ k).testBit i = false := by
        rw [Nat.testBit_mod_two_pow]; simp [hik]
      simp only [hik, decide_false, Bool.not_false, Bool.true_and, hhi0, Bool.or_false]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_comm a.toNat (2 ^ k),
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hmod_lt, Nat.zero_add]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]

private theorem bv64_msub_udiv_eq_umod (a d : BitVec 64) :
    a - (a / d) * d = a % d := by
  apply BitVec.eq_of_toNat_eq
  by_cases hd : d.toNat = 0
  · have hd0 : d = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hd)
    subst hd0; simp
  · have ha := a.isLt
    have hmul_le : (a.toNat / d.toNat) * d.toNat ≤ a.toNat := by
      have := Nat.div_add_mod a.toNat d.toNat
      rw [Nat.mul_comm] at this; omega
    have hmul_lt : (a.toNat / d.toNat) * d.toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
        Nat.mod_eq_of_lt hmul_lt]
    have hdiv := Nat.div_add_mod a.toNat d.toNat
    rw [Nat.mul_comm] at hdiv
    have h1 : 2 ^ 64 - (a.toNat / d.toNat) * d.toNat + a.toNat = a.toNat % d.toNat + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## Section 1: Euclidean Uniqueness & 128-Bit Pair Arithmetic -/

/-- Uniqueness of unsigned 128-bit Euclidean division `(n / d, n % d)`. -/
theorem u128_div_mod_unique {n d q r : BitVec 128}
    (hd : d ≠ 0#128)
    (heq : q.toNat * d.toNat + r.toNat = n.toNat)
    (hr : r.toNat < d.toNat) :
    q = n / d ∧ r = n % d := by
  have hd_pos : 0 < d.toNat := bv_toNat_pos_of_ne_zero hd
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, ← heq, Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos,
        Nat.div_eq_of_lt hr, Nat.zero_add]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, ← heq, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hr]

/-- Register-pair form of `u128_div_mod_unique`: derives all four 64-bit limbs of `(n / d, n % d)`. -/
theorem u128_pair_div_mod_of_eq {n_lo n_hi d_lo d_hi q_lo q_hi r_lo r_hi : BitVec 64}
    (hd : u128OfPair d_lo d_hi ≠ 0#128)
    (heq : (u128OfPair q_lo q_hi).toNat * (u128OfPair d_lo d_hi).toNat +
        (u128OfPair r_lo r_hi).toNat = (u128OfPair n_lo n_hi).toNat)
    (hr : (u128OfPair r_lo r_hi).toNat < (u128OfPair d_lo d_hi).toNat) :
    q_lo = u128Lo (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi) ∧
    q_hi = u128Hi (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi) ∧
    r_lo = u128Lo (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi) ∧
    r_hi = u128Hi (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi) := by
  obtain ⟨hq, hrem⟩ := u128_div_mod_unique hd heq hr
  exact ⟨by rw [← hq, u128Lo_ofPair], by rw [← hq, u128Hi_ofPair],
         by rw [← hrem, u128Lo_ofPair], by rw [← hrem, u128Hi_ofPair]⟩

theorem sbcPState_z {w : Nat} (x y : BitVec w) (c : Bool) :
    (sbcPState x y c).z = (sbcVal x y c == 0#w) := rfl

theorem conditionHolds_NE_sbcPState {w : Nat} (x y : BitVec w) (c : Bool) :
    ConditionHolds .NE (sbcPState x y c) = (sbcVal x y c != 0#w) := by
  simp [ConditionHolds, sbcPState_z, bne]

theorem conditionHolds_CS_sbcPState {w : Nat} (x y : BitVec w) (c : Bool) :
    ConditionHolds .CS (sbcPState x y c) = (sbcPState x y c).c := rfl

theorem conditionHolds_CC_sbcPState {w : Nat} (x y : BitVec w) (c : Bool) :
    ConditionHolds .CC (sbcPState x y c) = !(sbcPState x y c).c := rfl

/-- Two-limb `CMP` + `SBCS` carry flag equals `decide (b ≤ a)` on 128-bit pairs. -/
theorem u128_cmp_carry (a_lo a_hi b_lo b_hi : BitVec 64) :
    (sbcPState a_hi b_hi (subPState a_lo b_lo).c).c =
      decide ((u128OfPair b_lo b_hi).toNat ≤ (u128OfPair a_lo a_hi).toNat) := by
  have h := sbc2_toNat_borrow a_lo a_hi b_lo b_hi true
  simp only [sbcVal_true, ↓reduceIte, Nat.add_zero] at h
  change (a_lo - b_lo).toNat + 2 ^ 64 * (sbcVal a_hi b_hi (subPState a_lo b_lo).c).toNat +
      (b_lo.toNat + 2 ^ 64 * b_hi.toNat) =
      (a_lo.toNat + 2 ^ 64 * a_hi.toNat) +
        2 ^ (2 * 64) * (if (sbcPState a_hi b_hi (subPState a_lo b_lo).c).c then 0 else 1) at h
  simp only [u128OfPair_toNat]
  have hlo := (a_lo - b_lo).isLt
  have hhi := (sbcVal a_hi b_hi (subPState a_lo b_lo).c).isLt
  have ha0 := a_lo.isLt; have ha1 := a_hi.isLt
  have hb0 := b_lo.isLt; have hb1 := b_hi.isLt
  cases hc : (sbcPState a_hi b_hi (subPState a_lo b_lo).c).c <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · symm; exact decide_eq_false (by omega)
  · symm; exact decide_eq_true (by omega)

/-- Two-limb `SUBS` + `SBC` computes exact `a - b` when `b ≤ a`. -/
theorem u128_sub_toNat {a_lo a_hi b_lo b_hi : BitVec 64}
    (hle : (u128OfPair b_lo b_hi).toNat ≤ (u128OfPair a_lo a_hi).toNat) :
    (u128OfPair (a_lo - b_lo) (sbcVal a_hi b_hi (subPState a_lo b_lo).c)).toNat =
      (u128OfPair a_lo a_hi).toNat - (u128OfPair b_lo b_hi).toNat := by
  have hc := u128_cmp_carry a_lo a_hi b_lo b_hi
  rw [decide_eq_true hle] at hc
  have h := sbc2_toNat_borrow a_lo a_hi b_lo b_hi true
  simp only [sbcVal_true, ↓reduceIte, Nat.add_zero] at h
  change (a_lo - b_lo).toNat + 2 ^ 64 * (sbcVal a_hi b_hi (subPState a_lo b_lo).c).toNat +
      (b_lo.toNat + 2 ^ 64 * b_hi.toNat) =
      (a_lo.toNat + 2 ^ 64 * a_hi.toNat) +
        2 ^ (2 * 64) * (if (sbcPState a_hi b_hi (subPState a_lo b_lo).c).c then 0 else 1) at h
  rw [hc] at h
  simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at h
  simp only [u128OfPair_toNat]; omega

/-- Two-limb `ADDS` + `ADC` computes exact `a + b` when `a + b < 2^128`. -/
theorem u128_add_toNat {a_lo a_hi b_lo b_hi : BitVec 64}
    (hlt : (u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat < 2 ^ 128) :
    (u128OfPair (a_lo + b_lo) (adcVal a_hi b_hi (addPState a_lo b_lo).c)).toNat =
      (u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat := by
  have h := adc2_toNat_carry a_lo a_hi b_lo b_hi false
  simp only [adcVal_false, Bool.toNat_false, Nat.add_zero] at h
  change (a_lo + b_lo).toNat + 2 ^ 64 * (adcVal a_hi b_hi (addPState a_lo b_lo).c).toNat +
      2 ^ (2 * 64) * (adcPState a_hi b_hi (addPState a_lo b_lo).c).c.toNat =
      (a_lo.toNat + 2 ^ 64 * a_hi.toNat) + (b_lo.toNat + 2 ^ 64 * b_hi.toNat) at h
  simp only [u128OfPair_toNat] at hlt ⊢
  cases hc : (adcPState a_hi b_hi (addPState a_lo b_lo).c).c <;>
    simp only [hc, Bool.toNat_false, Bool.toNat_true] at h <;> omega

/-- Two-limb `ADDS` + `CINC` (`q + v` for 64-bit `v`) when `q + v < 2^128`. -/
theorem u128_add_cinc_toNat {a_lo a_hi b : BitVec 64}
    (hlt : (u128OfPair a_lo a_hi).toNat + b.toNat < 2 ^ 128) :
    (u128OfPair (a_lo + b) (if (addPState a_lo b).c then a_hi + 1#64 else a_hi)).toNat =
      (u128OfPair a_lo a_hi).toNat + b.toNat := by
  have h := u128_add_toNat (a_lo := a_lo) (a_hi := a_hi) (b_lo := b) (b_hi := 0#64)
  have h0 : (u128OfPair b 0#64).toNat = b.toNat := by simp [u128OfPair_toNat]
  rw [h0] at h
  have h' := h hlt
  have heq : adcVal a_hi 0#64 (addPState a_lo b).c =
      if (addPState a_lo b).c then a_hi + 1#64 else a_hi := by
    cases (addPState a_lo b).c <;> simp [adcVal_eq]
  rw [heq] at h'
  exact h'

/-- Two-limb `ADDS` + `ADC` computes `a + b` in `BitVec 128` (mod `2^128`). -/
theorem u128_add_pair_bv (a_lo a_hi b_lo b_hi : BitVec 64) :
    u128OfPair (a_lo + b_lo) (adcVal a_hi b_hi (addPState a_lo b_lo).c) =
      u128OfPair a_lo a_hi + u128OfPair b_lo b_hi := by
  apply BitVec.eq_of_toNat_eq
  have h := adc2_toNat_carry a_lo a_hi b_lo b_hi false
  simp only [adcVal_false, Bool.toNat_false, Nat.add_zero] at h
  change (a_lo + b_lo).toNat + 2 ^ 64 * (adcVal a_hi b_hi (addPState a_lo b_lo).c).toNat +
      2 ^ 128 * (adcPState a_hi b_hi (addPState a_lo b_lo).c).c.toNat =
      (a_lo.toNat + 2 ^ 64 * a_hi.toNat) + (b_lo.toNat + 2 ^ 64 * b_hi.toNat) at h
  rw [BitVec.toNat_add, u128OfPair_toNat, u128OfPair_toNat, u128OfPair_toNat, ← h,
      Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (by have := (a_lo + b_lo).isLt; have := (adcVal a_hi b_hi (addPState a_lo b_lo).c).isLt; omega)).symm

/-- Two-limb `SUBS` + `SBC` computes `a - b` in `BitVec 128` (mod `2^128`). -/
theorem u128_sub_pair_bv (a_lo a_hi b_lo b_hi : BitVec 64) :
    u128OfPair (a_lo - b_lo) (sbcVal a_hi b_hi (subPState a_lo b_lo).c) =
      u128OfPair a_lo a_hi - u128OfPair b_lo b_hi := by
  have h := sbc2_toNat_borrow a_lo a_hi b_lo b_hi true
  simp only [sbcVal_true, ↓reduceIte, Nat.add_zero] at h
  change (a_lo - b_lo).toNat + 2 ^ 64 * (sbcVal a_hi b_hi (subPState a_lo b_lo).c).toNat +
      (b_lo.toNat + 2 ^ 64 * b_hi.toNat) =
      (a_lo.toNat + 2 ^ 64 * a_hi.toNat) +
        2 ^ 128 * (if (sbcPState a_hi b_hi (subPState a_lo b_lo).c).c then 0 else 1) at h
  have hsum : u128OfPair (a_lo - b_lo) (sbcVal a_hi b_hi (subPState a_lo b_lo).c) +
      u128OfPair b_lo b_hi = u128OfPair a_lo a_hi := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, u128OfPair_toNat, u128OfPair_toNat, u128OfPair_toNat, h,
        Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have := a_lo.isLt; have := a_hi.isLt; omega)
  rw [← hsum]; bv_omega

/-- Modular 128-bit `((a + b) - P)` identity: holds even when `a + b ≥ 2^128` or `P ≥ 2^128`,
    provided `P ≤ a + b` and `a + b - P < 2^128`. -/
theorem u128_add_sub_wrap_toNat {a_lo a_hi b_lo b_hi p_lo p_hi : BitVec 64} {P : Nat}
    (hP : P % 2 ^ 128 = (u128OfPair p_lo p_hi).toNat)
    (hlo : P ≤ (u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat)
    (hhi : (u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat - P < 2 ^ 128) :
    let s_lo := b_lo + a_lo
    let s_hi := adcVal b_hi a_hi (addPState b_lo a_lo).c
    (u128OfPair (s_lo - p_lo) (sbcVal s_hi p_hi (subPState s_lo p_lo).c)).toNat =
      (u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat - P := by
  intro s_lo s_hi
  have hp_bv : BitVec.ofNat 128 P = u128OfPair p_lo p_hi :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hP])
  have hab_bv : u128OfPair s_lo s_hi =
      BitVec.ofNat 128 ((u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat) := by
    rw [u128_add_pair_bv, BitVec.add_comm]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hsub_bv : u128OfPair (s_lo - p_lo) (sbcVal s_hi p_hi (subPState s_lo p_lo).c) =
      BitVec.ofNat 128 ((u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat - P) := by
    rw [u128_sub_pair_bv, hab_bv, ← hp_bv]
    have hback : BitVec.ofNat 128 ((u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat - P) +
        BitVec.ofNat 128 P =
        BitVec.ofNat 128 ((u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [← Nat.add_mod, show (u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat - P + P =
          (u128OfPair a_lo a_hi).toNat + (u128OfPair b_lo b_hi).toNat by omega]
    rw [← hback]; bv_omega
  rw [hsub_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]

/-- `umulh64` returns `(a * b) / 2^64`. -/
theorem umulh64_toNat (a b : BitVec 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    rw [two_pow_128_eq]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← two_pow_128_eq]; exact hprod)
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hdiv]

/-- Exact 128-bit product decomposition of `mul` + `umulh`. -/
theorem mul64_toNat_decomp (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64).toNat =
      a.toNat * b.toNat := by
  rw [umulh64_toNat, BitVec.toNat_mul]
  have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  omega

/-- Exact 192-bit decomposition of `u128 × u64` as computed by Branch 4 (`+0110..+0128`). -/
theorem u128_mul_u64_decomp (d_lo d_hi q : BitVec 64) :
    let lo := d_lo * q
    let hi0 := ((d_lo.zeroExtend 128 * q.zeroExtend 128) >>> 64).truncate 64
    let hi1 := d_hi * q
    let hi := hi0 + hi1
    let top :=
      if !(addPState hi0 hi1).c then
        ((d_hi.zeroExtend 128 * q.zeroExtend 128) >>> 64).truncate 64
      else
        ((d_hi.zeroExtend 128 * q.zeroExtend 128) >>> 64).truncate 64 + 1#64
    (u128OfPair lo hi).toNat + 2 ^ 128 * top.toNat =
      (u128OfPair d_lo d_hi).toNat * q.toNat := by
  intro lo hi0 hi1 hi top
  have hm0 := mul64_toNat_decomp d_lo q
  have hm1 := mul64_toNat_decomp d_hi q
  have hadd := add_toNat_carry hi0 hi1
  let uh := ((d_hi.zeroExtend 128 * q.zeroExtend 128) >>> 64).truncate 64
  have huh_lt : uh.toNat < 2 ^ 64 - 1 := by
    dsimp only [uh]; rw [umulh64_toNat]
    have hd := d_hi.isLt; have hq := q.isLt
    have h1 : d_hi.toNat * q.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hd) (Nat.le_sub_one_of_lt hq)
    have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) < (2 ^ 64 - 1) * 2 ^ 64 :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ 64)]; exact Nat.lt_of_le_of_lt h1 h2)
  have htop : top.toNat = uh.toNat + (addPState hi0 hi1).c.toNat := by
    dsimp only [top]
    cases hc : (addPState hi0 hi1).c
    · simp only [Bool.not_false, ↓reduceIte, Bool.toNat_false, Nat.add_zero]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      change (uh.toNat + 1 % 2 ^ 64) % 2 ^ 64 = uh.toNat + 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [u128OfPair_toNat, u128OfPair_toNat, htop, Nat.add_mul, two_pow_128_eq]
  change lo.toNat + 2 ^ 64 * hi0.toNat = d_lo.toNat * q.toNat at hm0
  change hi1.toNat + 2 ^ 64 * uh.toNat = d_hi.toNat * q.toNat at hm1
  have h2 : 2 ^ 64 * (hi.toNat + 2 ^ 64 * (addPState hi0 hi1).c.toNat) =
      2 ^ 64 * (hi0.toNat + hi1.toNat) := congrArg (2 ^ 64 * ·) hadd
  have h3 : 2 ^ 64 * (hi1.toNat + 2 ^ 64 * uh.toNat) =
      2 ^ 64 * (d_hi.toNat * q.toNat) := congrArg (2 ^ 64 * ·) hm1
  have h4 : 2 ^ 64 * d_hi.toNat * q.toNat = 2 ^ 64 * (d_hi.toNat * q.toNat) :=
    Nat.mul_assoc _ _ _
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h2 h3 ⊢
  omega

/-- Exact 128-bit `u128 × u64` product when `d * q < 2^128` (no top overflow). -/
theorem u128_mul_u64_toNat {d_lo d_hi q : BitVec 64}
    (hlt : (u128OfPair d_lo d_hi).toNat * q.toNat < 2 ^ 128) :
    (u128OfPair (d_lo * q)
      (((d_lo.zeroExtend 128 * q.zeroExtend 128) >>> 64).truncate 64 + d_hi * q)).toNat =
      (u128OfPair d_lo d_hi).toNat * q.toNat := by
  have h := u128_mul_u64_decomp d_lo d_hi q
  dsimp only at h; omega

/-! ## Section 2: `clz128` Characterization -/

/-- Number of leading zero bits of the 128-bit unsigned integer `(lo, hi)`. -/
@[expose] def clz128 (lo hi : BitVec 64) : Nat :=
  if hi ≠ 0#64 then Arm64.countLeadingZeros hi
  else Arm64.countLeadingZeros lo + 64

theorem clz128_le (lo hi : BitVec 64) : clz128 lo hi ≤ 128 := by
  unfold clz128; split
  · have := countLeadingZeros_le hi; omega
  · have := countLeadingZeros_le lo; omega

theorem clz128_lt_of_ne_zero {lo hi : BitVec 64} (hne : u128OfPair lo hi ≠ 0#128) :
    clz128 lo hi < 128 := by
  unfold clz128
  by_cases hhi : hi ≠ 0#64
  · rw [ite_eq_left hhi]
    have := countLeadingZeros_lt_of_ne_zero hhi; omega
  · rw [ite_eq_right hhi]
    have hhi0 : hi = 0#64 := Classical.not_not.mp hhi
    have hlo : lo ≠ 0#64 := fun hlo0 => hne ((u128OfPair_eq_zero_iff lo hi).mpr ⟨hlo0, hhi0⟩)
    have := countLeadingZeros_lt_of_ne_zero hlo; omega

theorem clz128_pow2_bounds {lo hi : BitVec 64} (hne : u128OfPair lo hi ≠ 0#128) :
    2 ^ (127 - clz128 lo hi) ≤ (u128OfPair lo hi).toNat ∧
    (u128OfPair lo hi).toNat < 2 ^ (128 - clz128 lo hi) := by
  rw [u128OfPair_toNat]; unfold clz128
  by_cases hhi : hi ≠ 0#64
  · rw [ite_eq_left hhi]
    have hlt := countLeadingZeros_lt_of_ne_zero hhi
    obtain ⟨h1, h2⟩ := countLeadingZeros_pow2_bounds hhi
    have hlo := lo.isLt
    have hp1 : 2 ^ (127 - Arm64.countLeadingZeros hi) =
        2 ^ 64 * 2 ^ (63 - Arm64.countLeadingZeros hi) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ (128 - Arm64.countLeadingZeros hi) =
        2 ^ 64 * 2 ^ (64 - Arm64.countLeadingZeros hi) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hp1, hp2]
    refine ⟨Nat.le_trans (Nat.mul_le_mul_left (2 ^ 64) h1) (Nat.le_add_left _ _), ?_⟩
    have hmul : 2 ^ 64 * (hi.toNat + 1) ≤ 2 ^ 64 * 2 ^ (64 - Arm64.countLeadingZeros hi) :=
      Nat.mul_le_mul_left (2 ^ 64) h2
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · rw [ite_eq_right hhi]
    have hhi0 : hi = 0#64 := Classical.not_not.mp hhi
    have hlo : lo ≠ 0#64 := fun hlo0 => hne ((u128OfPair_eq_zero_iff lo hi).mpr ⟨hlo0, hhi0⟩)
    obtain ⟨h1, h2⟩ := countLeadingZeros_pow2_bounds hlo
    subst hhi0
    simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]
    rw [show 127 - (Arm64.countLeadingZeros lo + 64) = 63 - Arm64.countLeadingZeros lo by omega,
        show 128 - (Arm64.countLeadingZeros lo + 64) = 64 - Arm64.countLeadingZeros lo by omega]
    exact ⟨h1, h2⟩

theorem clz128_gt_63_iff (lo hi : BitVec 64) : 63 < clz128 lo hi ↔ hi = 0#64 := by
  unfold clz128
  by_cases hhi : hi ≠ 0#64
  · rw [ite_eq_left hhi]
    have := countLeadingZeros_lt_of_ne_zero hhi
    exact ⟨fun h => by omega, fun h => absurd h hhi⟩
  · rw [ite_eq_right hhi]
    have hhi0 : hi = 0#64 := Classical.not_not.mp hhi
    simp [hhi0]

theorem clz128_gt_95_iff (lo hi : BitVec 64) :
    95 < clz128 lo hi ↔ hi = 0#64 ∧ lo.toNat < 2 ^ 32 := by
  unfold clz128
  by_cases hhi : hi ≠ 0#64
  · rw [ite_eq_left hhi]
    have := countLeadingZeros_lt_of_ne_zero hhi
    exact ⟨fun h => by omega, fun ⟨h, _⟩ => absurd h hhi⟩
  · rw [ite_eq_right hhi]
    have hhi0 : hi = 0#64 := Classical.not_not.mp hhi
    simp only [hhi0, true_and]
    by_cases hlo : lo = 0#64
    · subst hlo
      rw [(countLeadingZeros_eq_width_iff 0#64).mpr rfl]; simp
    · obtain ⟨h1, h2⟩ := countLeadingZeros_pow2_bounds hlo
      have hlt := countLeadingZeros_lt_of_ne_zero hlo
      refine ⟨fun hgt => ?_, fun hlo32 => ?_⟩
      · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 64 - Arm64.countLeadingZeros lo ≤ 32 by omega)
        omega
      · exact Classical.byContradiction fun hle => by
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show 32 ≤ 64 - 1 - Arm64.countLeadingZeros lo by omega)
          omega

/-- Exact match for the machine `clz` + `add w, #0x40` + `csel w, ne` sequence. -/
theorem clz128_bv32_eq (lo hi : BitVec 64) :
    (if (hi != 0#64) then
      (BitVec.ofNat 64 (Arm64.countLeadingZeros hi)).truncate 32
    else
      (BitVec.ofNat 64 (Arm64.countLeadingZeros lo)).truncate 32 + 64#32) =
      BitVec.ofNat 32 (clz128 lo hi) := by
  unfold clz128
  by_cases hhi : hi = 0#64
  · subst hhi
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    apply BitVec.eq_of_toNat_eq
    have hle := countLeadingZeros_le lo
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · simp only [bne_iff_ne.mpr hhi, ↓reduceIte, ne_eq, hhi, not_false_eq_true]
    apply BitVec.eq_of_toNat_eq
    have hle := countLeadingZeros_le hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- If `lz_d ≤ lz_n`, then `n < 2 * d`. -/
theorem clz128_le_imp_lt_two_mul {n_lo n_hi d_lo d_hi : BitVec 64}
    (hd : u128OfPair d_lo d_hi ≠ 0#128)
    (hle : clz128 d_lo d_hi ≤ clz128 n_lo n_hi) :
    (u128OfPair n_lo n_hi).toNat < 2 * (u128OfPair d_lo d_hi).toNat := by
  obtain ⟨hd1, _⟩ := clz128_pow2_bounds hd
  have hd_lt := clz128_lt_of_ne_zero hd
  by_cases hn : u128OfPair n_lo n_hi = 0#128
  · rw [hn]; simp only [BitVec.toNat_zero]
    have := Nat.two_pow_pos (127 - clz128 d_lo d_hi); omega
  · obtain ⟨_, hn2⟩ := clz128_pow2_bounds hn
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (show 128 - clz128 n_lo n_hi ≤ 128 - clz128 d_lo d_hi by omega)
    have h2 : 2 ^ (128 - clz128 d_lo d_hi) = 2 * 2 ^ (127 - clz128 d_lo d_hi) := by
      rw [show 128 - clz128 d_lo d_hi = (127 - clz128 d_lo d_hi) + 1 by omega,
          Nat.pow_succ, Nat.mul_comm]
    omega

/-- If `lz_a < lz_b`, then `b < a`. -/
theorem clz128_lt_imp_lt {a_lo a_hi b_lo b_hi : BitVec 64}
    (ha : u128OfPair a_lo a_hi ≠ 0#128)
    (hlt : clz128 a_lo a_hi < clz128 b_lo b_hi) :
    (u128OfPair b_lo b_hi).toNat < (u128OfPair a_lo a_hi).toNat := by
  obtain ⟨ha1, _⟩ := clz128_pow2_bounds ha
  by_cases hb : u128OfPair b_lo b_hi = 0#128
  · rw [hb]; simp only [BitVec.toNat_zero]
    have := Nat.two_pow_pos (127 - clz128 a_lo a_hi); omega
  · obtain ⟨_, hb2⟩ := clz128_pow2_bounds hb
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (show 128 - clz128 b_lo b_hi ≤ 127 - clz128 a_lo a_hi by omega)
    omega

/-! ## Section 3: Universal 128-Bit Shift Gadgets (`shr128` & `shl128`) -/

/-- Disjoint OR addition for `(hi <<< k) ||| lo` when `lo < 2^k` and `hi * 2^k < 2^64`. -/
theorem bv64_shl_or_toNat {hi lo : BitVec 64} {k : Nat} (hk : k ≤ 64)
    (hlo : lo.toNat < 2 ^ k) (hhi : hi.toNat * 2 ^ k < 2 ^ 64) :
    ((hi <<< k) ||| lo).toNat = hi.toNat * 2 ^ k + lo.toNat := by
  have hmask : lo &&& BitVec.ofNat 64 (2 ^ k - 1) = lo := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_and_two_pow_sub_one_toNat lo hk, Nat.mod_eq_of_lt hlo]
  have h := bv64_shl_or_and_toNat (a := hi) (b := lo) hk hhi
  rw [hmask, Nat.mod_eq_of_lt hlo] at h
  exact h

/-- Universal 128-bit right-shift gadget used at all four shift sites in `u128_div_rem`:
    computes `(u128OfPair lo hi).toNat / 2^s` for `1 ≤ s ≤ 96` whenever `x < 2^(64 + s)`. -/
theorem shr128_gadget_toNat (lo hi : BitVec 64) {s : Nat} {shlAmt : BitVec 64}
    (hs1 : 1 ≤ s) (hs96 : s ≤ 96)
    (hbound : (u128OfPair lo hi).toNat < 2 ^ (64 + s))
    (hshl : s < 64 → shlAmt.toNat % 64 = 63 - s) :
    let s64 : BitVec 64 := BitVec.ofNat 64 s
    (if ((s64 &&& 64#64) != 0#64) then
      hi >>> (s64.toNat % 64)
    else
      ((hi <<< 1) <<< (shlAmt.toNat % 64)) ||| (lo >>> (s64.toNat % 64))).toNat =
      (u128OfPair lo hi).toNat / 2 ^ s := by
  intro s64
  have hs64_toNat : s64.toNat = s := by
    simp only [s64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [u128OfPair_toNat] at hbound ⊢
  by_cases h64 : s < 64
  · have hand0 : s64 &&& 64#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
      by_cases hi6 : i = 6
      · subst hi6; left
        simp only [s64, BitVec.getLsbD_ofNat, show (6 : Nat) < 64 by omega, decide_true,
          Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h64]; decide
      · right; simp only [BitVec.getLsbD_ofNat, hi_lt, decide_true, Bool.true_and,
          Nat.testBit_eq_decide_div_mod_eq]
        have : (64 : Nat).testBit i = false := by
          by_cases hlt : i < 6
          · match i, hlt with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
          · rw [Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega) : 2 ^ 6 < 2 ^ i)]
            decide
        simpa [Nat.testBit_eq_decide_div_mod_eq] using this
    simp only [hand0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs64_toNat,
      Nat.mod_eq_of_lt h64, hshl h64]
    have hhi_lt : hi.toNat < 2 ^ s := by
      rw [Nat.pow_add] at hbound
      exact Classical.byContradiction fun hge => by
        have := Nat.mul_le_mul_left (2 ^ 64) (show 2 ^ s ≤ hi.toNat by omega); omega
    rw [show (hi <<< 1) <<< (63 - s) = hi <<< (64 - s) by rw [← BitVec.shiftLeft_add]; congr 1; omega]
    have hp : 2 ^ s * 2 ^ (64 - s) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have hhi_mul : hi.toNat * 2 ^ (64 - s) < 2 ^ 64 := by
      rw [← hp]; exact Nat.mul_lt_mul_of_pos_right hhi_lt (Nat.two_pow_pos _)
    have hlo_lt : (lo >>> s).toNat < 2 ^ (64 - s) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [hp]; exact lo.isLt)
    rw [bv64_shl_or_toNat (by omega) hlo_lt hhi_mul,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [← hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
        Nat.mul_comm (2 ^ (64 - s)) hi.toNat, Nat.add_comm]
  · have hand_ne : (s64 &&& 64#64) ≠ 0#64 := by
      intro h0
      have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 6) h0
      simp only [BitVec.getLsbD_and,
        show (64#64).getLsbD 6 = true by decide, Bool.and_true, s64,
        BitVec.getLsbD_ofNat, show (6 : Nat) < 64 by omega, decide_true, Bool.true_and,
        Nat.testBit_eq_decide_div_mod_eq] at hbit
      have : s / 2 ^ 6 = 1 := by omega
      simp [this] at hbit
    simp only [bne_iff_ne.mpr hand_ne, ↓reduceIte, hs64_toNat, show s % 64 = s - 64 by omega,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ s = 2 ^ 64 * 2 ^ (s - 64) by rw [← Nat.pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64),
        Nat.div_eq_of_lt lo.isLt, Nat.zero_add]

/-- Universal 128-bit left-shift gadget (`0 ≤ s < 64`) used in the Branch 5 loop body. -/
theorem shl128_gadget_toNat (lo hi : BitVec 64) {s : Nat}
    (hs : s < 64)
    (hbound : (u128OfPair lo hi).toNat * 2 ^ s < 2 ^ 128) :
    (u128OfPair (lo <<< s) ((hi <<< s) ||| ((lo >>> 1) >>> (63 - s)))).toNat =
      (u128OfPair lo hi).toNat * 2 ^ s := by
  simp only [u128OfPair_toNat] at hbound ⊢
  by_cases hs0 : s = 0
  · subst hs0
    have h0 : (lo >>> 1) >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero]
      exact Nat.div_eq_of_lt (by have := lo.isLt; omega)
    simp [h0, BitVec.shiftLeft_zero]
  · have hhi_mul : hi.toNat * 2 ^ s < 2 ^ 64 := by
      rw [Nat.add_mul, Nat.mul_assoc, two_pow_128_eq] at hbound
      exact Classical.byContradiction fun hge => by
        have := Nat.mul_le_mul_left (2 ^ 64) (show 2 ^ 64 ≤ hi.toNat * 2 ^ s by omega); omega
    have hp : 2 ^ (64 - s) * 2 ^ s = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have hmid_toNat : ((lo >>> 1) >>> (63 - s)).toNat = lo.toNat / 2 ^ (64 - s) := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      congr 1; rw [← Nat.pow_add]; congr 1; omega
    have hmid_lt : ((lo >>> 1) >>> (63 - s)).toNat < 2 ^ s := by
      rw [hmid_toNat]; exact Nat.div_lt_of_lt_mul (by rw [hp]; exact lo.isLt)
    have hlo_tot : lo.toNat * 2 ^ s =
        (lo.toNat % 2 ^ (64 - s)) * 2 ^ s + 2 ^ 64 * (lo.toNat / 2 ^ (64 - s)) := by
      have hdec : lo.toNat = lo.toNat % 2 ^ (64 - s) + 2 ^ (64 - s) * (lo.toNat / 2 ^ (64 - s)) := by
        have := Nat.div_add_mod lo.toNat (2 ^ (64 - s)); omega
      conv => lhs; rw [hdec]
      rw [Nat.add_mul, Nat.mul_right_comm, hp]
    have hlo_shl : (lo <<< s).toNat = (lo.toNat % 2 ^ (64 - s)) * 2 ^ s := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hlo_tot, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        rw [← hp]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
    rw [bv64_shl_or_toNat (by omega) hmid_lt hhi_mul, hmid_toNat, hlo_shl,
        Nat.add_mul, Nat.mul_add, hlo_tot, Nat.mul_assoc]
    omega

/-! ## Section 4: Branch 2 (`u64`) and Branch 3 (3-Limb `d < 2^32`) -/

/-- Branch 2: 64-bit unsigned division when `n_hi = 0` and `d_hi = 0`. -/
theorem branch2_correct {n_lo d_lo : BitVec 64} (hd : d_lo ≠ 0#64) :
    let q := n_lo / d_lo
    let r := n_lo - q * d_lo
    q = u128Lo (u128OfPair n_lo 0#64 / u128OfPair d_lo 0#64) ∧
    0#64 = u128Hi (u128OfPair n_lo 0#64 / u128OfPair d_lo 0#64) ∧
    r = u128Lo (u128OfPair n_lo 0#64 % u128OfPair d_lo 0#64) ∧
    0#64 = u128Hi (u128OfPair n_lo 0#64 % u128OfPair d_lo 0#64) := by
  intro q r
  have hd128 : u128OfPair d_lo 0#64 ≠ 0#128 := fun h => hd ((u128OfPair_eq_zero_iff d_lo 0#64).mp h).1
  have hr_eq : r = n_lo % d_lo := bv64_msub_udiv_eq_umod n_lo d_lo
  apply u128_pair_div_mod_of_eq hd128
  · simp only [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hr_eq,
      BitVec.toNat_umod]
    have := Nat.div_add_mod n_lo.toNat d_lo.toNat
    simp only [q, BitVec.toNat_udiv]
    rw [Nat.mul_comm] at this; exact this
  · simp only [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hr_eq,
      BitVec.toNat_umod]
    exact Nat.mod_lt _ (bv_toNat_pos_of_ne_zero hd)

/-- Branch 3: 3-limb base-`2^32` short division when `d_hi = 0` and `0 < d_lo < 2^32`.
    Matches the exact AArch64 sequence at `+0074..+009c`. -/
theorem branch3_correct (n_lo n_hi : BitVec 64) {d_lo : BitVec 64}
    (hd_ne : d_lo ≠ 0#64) (hd32 : d_lo.toNat < 2 ^ 32) :
    let d64 := (d_lo.truncate 32).zeroExtend 64
    let q2 := n_hi / d64
    let r2_32 := n_hi.truncate 32 - q2.truncate 32 * d_lo.truncate 32
    let mid := (((r2_32.zeroExtend 64) ++ n_lo) >>> 32).truncate 64
    let q1 := mid / d64
    let r1_32 := mid.truncate 32 - q1.truncate 32 * d_lo.truncate 32
    let q_hi := q2 ||| (q1 >>> 32)
    let lo_in := Arm64.evalBitfield .W64 .BFM n_lo (r1_32.zeroExtend 64) 32 31
    let q0 := lo_in / d64
    let r0 := lo_in - q0 * d64
    let q_lo := q0 ||| (q1 <<< 32)
    q_lo = u128Lo (u128OfPair n_lo n_hi / u128OfPair d_lo 0#64) ∧
    q_hi = u128Hi (u128OfPair n_lo n_hi / u128OfPair d_lo 0#64) ∧
    r0 = u128Lo (u128OfPair n_lo n_hi % u128OfPair d_lo 0#64) ∧
    0#64 = u128Hi (u128OfPair n_lo n_hi % u128OfPair d_lo 0#64) := by
  intro d64 q2 r2_32 mid q1 r1_32 q_hi lo_in q0 r0 q_lo
  have hd128 : u128OfPair d_lo 0#64 ≠ 0#128 := fun h => hd_ne ((u128OfPair_eq_zero_iff d_lo 0#64).mp h).1
  have hD_pos : 0 < d_lo.toNat := bv_toNat_pos_of_ne_zero hd_ne
  have hd64 : d64 = d_lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [d64, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt (by omega)]
  have msub32_rem : ∀ x : BitVec 64,
      (x.truncate 32 - (x / d_lo).truncate 32 * d_lo.truncate 32).toNat = x.toNat % d_lo.toNat := by
    intro x
    have hrem : x - (x / d_lo) * d_lo = x % d_lo := bv64_msub_udiv_eq_umod x d_lo
    have htr : (x - (x / d_lo) * d_lo).truncate 32 =
        x.truncate 32 - (x / d_lo).truncate 32 * d_lo.truncate 32 := by
      bv_solve
    rw [← htr, hrem, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_umod]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hD_pos) hd32)
  have hq2 : q2.toNat = n_hi.toNat / d_lo.toNat := by simp [q2, hd64, BitVec.toNat_udiv]
  have hr2 : r2_32.toNat = n_hi.toNat % d_lo.toNat := by simpa [r2_32, q2, hd64] using msub32_rem n_hi
  have hr2_lt : r2_32.toNat < d_lo.toNat := by rw [hr2]; exact Nat.mod_lt _ hD_pos
  have hmid : mid.toNat = r2_32.toNat * 2 ^ 32 + n_lo.toNat / 2 ^ 32 := by
    have hz : (r2_32.zeroExtend 64).toNat = r2_32.toNat := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans r2_32.isLt (Nat.pow_lt_pow_right (by omega) (by omega)))
    have happ : (r2_32.zeroExtend 64 ++ n_lo).toNat = n_lo.toNat + 2 ^ 64 * r2_32.toNat := by
      simpa [u128OfPair, hz] using u128OfPair_toNat n_lo (r2_32.zeroExtend 64)
    simp only [mid, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, happ]
    rw [two_pow_64_eq, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32),
        Nat.mul_comm (2 ^ 32) r2_32.toNat, Nat.add_comm]
    exact Nat.mod_eq_of_lt (by have := n_lo.isLt; have := r2_32.isLt; omega)
  have hq1 : q1.toNat = mid.toNat / d_lo.toNat := by simp [q1, hd64, BitVec.toNat_udiv]
  have hq1_lt : q1.toNat < 2 ^ 32 := by
    rw [hq1, hmid]
    have h1 : (r2_32.toNat + 1) * 2 ^ 32 ≤ d_lo.toNat * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.div_lt_of_lt_mul (by have := n_lo.isLt; omega)
  have hq_hi : q_hi = q2 := by
    have hshr0 : q1 >>> 32 = 0#64 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero]
      exact Nat.div_eq_of_lt hq1_lt)
    simp [q_hi, hshr0]
  have hr1 : r1_32.toNat = mid.toNat % d_lo.toNat := by simpa [r1_32, q1, hd64] using msub32_rem mid
  have hr1_lt : r1_32.toNat < d_lo.toNat := by rw [hr1]; exact Nat.mod_lt _ hD_pos
  have hlo_in : lo_in.toNat = r1_32.toNat * 2 ^ 32 + n_lo.toNat % 2 ^ 32 := by
    have hbfi := AtomSep.BV.evalBitfield_W64_BFM_lt n_lo (r1_32.zeroExtend 64) 32 31 32 (2 ^ 32 - 1)
      (by omega) (by omega) (by omega) rfl
    change lo_in = _ at hbfi; rw [hbfi]
    have hdst : (n_lo &&& ~~~(BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32)) =
        n_lo &&& BitVec.ofNat 64 (2 ^ 32 - 1) := by
      have : ~~~(BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      rw [this]
    have hr1_z : (r1_32.zeroExtend 64).toNat = r1_32.toNat := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans r1_32.isLt (Nat.pow_lt_pow_right (by omega) (by omega)))
    have hsrc : (r1_32.zeroExtend 64 &&& BitVec.ofNat 64 (2 ^ 32 - 1)) = r1_32.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_and_two_pow_sub_one_toNat _ (by omega), hr1_z, Nat.mod_eq_of_lt r1_32.isLt]
    rw [hdst, hsrc, BitVec.or_comm]
    have hlo_lt : (n_lo &&& BitVec.ofNat 64 (2 ^ 32 - 1)).toNat < 2 ^ 32 := by
      rw [bv64_and_two_pow_sub_one_toNat _ (by omega)]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
    rw [bv64_shl_or_toNat (by omega) hlo_lt (by rw [hr1_z]; have := r1_32.isLt; omega),
        bv64_and_two_pow_sub_one_toNat _ (by omega), hr1_z]
  have hq0 : q0.toNat = lo_in.toNat / d_lo.toNat := by simp [q0, hd64, BitVec.toNat_udiv]
  have hq0_lt : q0.toNat < 2 ^ 32 := by
    rw [hq0, hlo_in]
    have h1 : (r1_32.toNat + 1) * 2 ^ 32 ≤ d_lo.toNat * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hmod := Nat.mod_lt n_lo.toNat (Nat.two_pow_pos 32)
    exact Nat.div_lt_of_lt_mul (by omega)
  have hr0 : r0.toNat = lo_in.toNat % d_lo.toNat := by
    rw [show r0 = lo_in % d_lo by simpa [r0, q0, hd64] using bv64_msub_udiv_eq_umod lo_in d_lo,
        BitVec.toNat_umod]
  have hq_lo : q_lo.toNat = q1.toNat * 2 ^ 32 + q0.toNat := by
    dsimp only [q_lo]; rw [BitVec.or_comm]; exact bv64_shl_or_toNat (by omega) hq0_lt (by omega)
  apply u128_pair_div_mod_of_eq hd128
  · simp only [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hq_hi, hq_lo, hr0]
    have heq2 : q2.toNat * d_lo.toNat + r2_32.toNat = n_hi.toNat := by
      rw [hq2, hr2, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have heq1 : q1.toNat * d_lo.toNat + r1_32.toNat = mid.toNat := by
      rw [hq1, hr1, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have heq0 : q0.toNat * d_lo.toNat + lo_in.toNat % d_lo.toNat = lo_in.toNat := by
      rw [hq0, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hn_dec : n_lo.toNat % 2 ^ 32 + 2 ^ 32 * (n_lo.toNat / 2 ^ 32) = n_lo.toNat := by
      have := Nat.div_add_mod n_lo.toNat (2 ^ 32); omega
    calc (q1.toNat * 2 ^ 32 + q0.toNat + 2 ^ 64 * q2.toNat) * d_lo.toNat + lo_in.toNat % d_lo.toNat
        = (q0.toNat * d_lo.toNat + lo_in.toNat % d_lo.toNat) +
            2 ^ 32 * (q1.toNat * d_lo.toNat) + 2 ^ 64 * (q2.toNat * d_lo.toNat) := by
          have h1 : q1.toNat * 2 ^ 32 * d_lo.toNat = 2 ^ 32 * (q1.toNat * d_lo.toNat) := by
            rw [Nat.mul_comm q1.toNat, Nat.mul_assoc]
          have h2 : 2 ^ 64 * q2.toNat * d_lo.toNat = 2 ^ 64 * (q2.toNat * d_lo.toNat) :=
            Nat.mul_assoc _ _ _
          simp only [Nat.add_mul, h1, h2]; omega
      _ = n_lo.toNat % 2 ^ 32 + 2 ^ 32 * (q1.toNat * d_lo.toNat + r1_32.toNat) +
            2 ^ 64 * (q2.toNat * d_lo.toNat) := by rw [heq0, hlo_in, Nat.mul_add]; omega
      _ = (n_lo.toNat % 2 ^ 32 + 2 ^ 32 * (n_lo.toNat / 2 ^ 32)) +
            2 ^ 64 * (q2.toNat * d_lo.toNat + r2_32.toNat) := by
          rw [heq1, hmid, Nat.mul_add, Nat.mul_add, two_pow_64_eq]; simp only [Nat.mul_assoc]; omega
      _ = n_lo.toNat + 2 ^ 64 * n_hi.toNat := by rw [hn_dec, heq2]
  · simp only [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hr0]
    exact Nat.mod_lt _ hD_pos

/-! ## Section 5: Branch 4 (Normalized Trial Quotient `q_hat`) -/

/-- Core trial-quotient bounds for Branch 4 AND Branch 5's Exit 5.3:
    when `lz_a ≤ 63`, `lz_a < lz_d`, and `lz_d - lz_a < 32`, dividing the top 64-bit
    normalized limbs gives `q_hat` with `a / d ≤ q_hat` and `q_hat * d < a + d`. -/
theorem branch4_qhat_bounds {a_lo a_hi d_lo d_hi : BitVec 64}
    (hd : u128OfPair d_lo d_hi ≠ 0#128)
    (ha63 : clz128 a_lo a_hi ≤ 63)
    (hlt : clz128 a_lo a_hi < clz128 d_lo d_hi)
    (hdiff : clz128 d_lo d_hi - clz128 a_lo a_hi < 32) :
    let a := (u128OfPair a_lo a_hi).toNat
    let d := (u128OfPair d_lo d_hi).toNat
    let s := 64 - clz128 a_lo a_hi
    let a_top := a / 2 ^ s
    let d_top := d / 2 ^ s
    let q_hat := a_top / d_top
    1 ≤ s ∧ s ≤ 64 ∧
    a < 2 ^ (64 + s) ∧ d < 2 ^ (64 + s) ∧
    2 ^ 32 ≤ d_top ∧ d_top < 2 ^ 64 ∧
    q_hat < 2 ^ 32 ∧
    a / d ≤ q_hat ∧
    q_hat * d < a + d := by
  intro a d s a_top d_top q_hat
  have ha_ne : u128OfPair a_lo a_hi ≠ 0#128 := fun h0 => by
    have := (clz128_gt_63_iff a_lo a_hi).mpr ((u128OfPair_eq_zero_iff a_lo a_hi).mp h0).2; omega
  obtain ⟨ha1, ha2⟩ := clz128_pow2_bounds ha_ne
  obtain ⟨hd1, hd2⟩ := clz128_pow2_bounds hd
  have ha_bound : a < 2 ^ (64 + s) := by
    rw [show 64 + s = 128 - clz128 a_lo a_hi by omega]; exact ha2
  have hd_bound : d < 2 ^ (64 + s) :=
    Nat.lt_of_lt_of_le hd2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hd_top_ge : 2 ^ 32 ≤ d_top :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr (by
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd1)
  have hd_top_lt : d_top < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_comm]; exact hd_bound)
  have ha_top_lt : a_top < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_comm]; exact ha_bound)
  have hq_hat_lt : q_hat < 2 ^ 32 := Nat.div_lt_of_lt_mul (by
    calc a_top < 2 ^ 32 * 2 ^ 32 := by rw [← two_pow_64_eq]; exact ha_top_lt
      _ ≤ d_top * 2 ^ 32 := Nat.mul_le_mul_right (2 ^ 32) hd_top_ge)
  have hq_le : a / d ≤ q_hat := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d_top)).mpr
    have h1 : (a / d) * d ≤ a := by rw [Nat.mul_comm]; exact Nat.mul_div_le a d
    have h2 : d_top * 2 ^ s ≤ d := by rw [Nat.mul_comm]; exact Nat.mul_div_le d (2 ^ s)
    have h3 : a < (a_top + 1) * 2 ^ s := by
      have hdec : a_top * 2 ^ s + a % 2 ^ s = a := by
        dsimp only [a_top]; rw [Nat.mul_comm]; exact Nat.div_add_mod a (2 ^ s)
      have := Nat.mod_lt a (Nat.two_pow_pos s)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (a / d) * d_top * 2 ^ s < (a_top + 1) * 2 ^ s :=
      Nat.lt_of_le_of_lt (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2) h1) h3
    have := Nat.lt_of_mul_lt_mul_right h4; omega
  have hq_ub : q_hat * d < a + d := by
    have hd_dec : d = d_top * 2 ^ s + d % 2 ^ s := by
      dsimp only [d_top]; rw [Nat.mul_comm]; exact (Nat.div_add_mod d (2 ^ s)).symm
    have hterm1 : q_hat * (d_top * 2 ^ s) ≤ a := by
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; exact Nat.mul_div_le a_top d_top))
        (by rw [Nat.mul_comm]; exact Nat.mul_div_le a (2 ^ s))
    have hterm2 : q_hat * (d % 2 ^ s) < d :=
      Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.mod_lt d (Nat.two_pow_pos s))))
          (Nat.mul_lt_mul_of_pos_right hq_hat_lt (Nat.two_pow_pos s)))
        (Nat.le_trans (Nat.mul_le_mul_right _ hd_top_ge) (by rw [Nat.mul_comm]; exact Nat.mul_div_le d (2 ^ s)))
    conv => lhs; rw [hd_dec]
    rw [Nat.mul_add]; omega
  exact ⟨by omega, by omega, ha_bound, hd_bound, hd_top_ge, hd_top_lt, hq_hat_lt, hq_le, hq_ub⟩

/-! ## Section 6: Branch 5 (Long-Division Loop Step Invariant) -/

/-- Properties of the precomputed reciprocal divisor `d_hat = d / 2^(96 - lz_d) + 1`. -/
theorem branch5_dhat_bounds {d_lo d_hi : BitVec 64}
    (hd : u128OfPair d_lo d_hi ≠ 0#128)
    (hd95 : clz128 d_lo d_hi ≤ 95) :
    let d := (u128OfPair d_lo d_hi).toNat
    let d_shift := 96 - clz128 d_lo d_hi
    let d_hat := d / 2 ^ d_shift + 1
    1 ≤ d_shift ∧ d_shift ≤ 96 ∧
    d < 2 ^ (64 + d_shift) ∧
    d / 2 ^ d_shift < 2 ^ 32 ∧
    2 ^ 31 + 1 ≤ d_hat ∧ d_hat ≤ 2 ^ 32 ∧
    d < d_hat * 2 ^ d_shift ∧
    (d_hat - 1) * 2 ^ d_shift ≤ d := by
  intro d d_shift d_hat
  obtain ⟨hd1, hd2⟩ := clz128_pow2_bounds hd
  have hd_bound : d < 2 ^ (64 + d_shift) :=
    Nat.lt_of_lt_of_le hd2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hd_div_lt : d / 2 ^ d_shift < 2 ^ 32 := Nat.div_lt_of_lt_mul (by
    rw [← Nat.pow_add, show d_shift + 32 = 128 - clz128 d_lo d_hi by omega]; exact hd2)
  have hd_div_ge : 2 ^ 31 ≤ d / 2 ^ d_shift := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d_shift)).mpr (by
    rw [← Nat.pow_add, show 31 + d_shift = 127 - clz128 d_lo d_hi by omega]; exact hd1)
  have hd_lt_mul : d < d_hat * 2 ^ d_shift := by
    have := Nat.div_add_mod d (2 ^ d_shift); have := Nat.mod_lt d (Nat.two_pow_pos d_shift)
    dsimp only [d_hat]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (d / 2 ^ d_shift)]; omega
  have hd_ge_mul : (d_hat - 1) * 2 ^ d_shift ≤ d := by
    rw [show d_hat - 1 = d / 2 ^ d_shift by omega, Nat.mul_comm]; exact Nat.mul_div_le d (2 ^ d_shift)
  exact ⟨by omega, by omega, hd_bound, hd_div_lt, by omega, by omega, hd_lt_mul, hd_ge_mul⟩

/-- Complete one-step invariant, no-overflow, strict decrease, and `< 2^127` post-step bound
    for the Branch 5 long-division loop (`+0188..+0228`). -/
theorem branch5_step_spec {n_lo n_hi d_lo d_hi q_lo q_hi r_lo r_hi : BitVec 64}
    (hd : u128OfPair d_lo d_hi ≠ 0#128)
    (hd95 : clz128 d_lo d_hi ≤ 95)
    (hr63 : clz128 r_lo r_hi ≤ 63)
    (hdiff : 32 ≤ clz128 d_lo d_hi - clz128 r_lo r_hi)
    (hinv : (u128OfPair q_lo q_hi).toNat * (u128OfPair d_lo d_hi).toNat +
        (u128OfPair r_lo r_hi).toNat = (u128OfPair n_lo n_hi).toNat) :
    let n := (u128OfPair n_lo n_hi).toNat
    let d := (u128OfPair d_lo d_hi).toNat
    let q := (u128OfPair q_lo q_hi).toNat
    let r := (u128OfPair r_lo r_hi).toNat
    let d_shift := 96 - clz128 d_lo d_hi
    let d_hat := d / 2 ^ d_shift + 1
    let r_shift := 64 - clz128 r_lo r_hi
    let r_top := r / 2 ^ r_shift
    let shift_step := r_shift - d_shift
    let q_step := r_top / d_hat
    let sub_term := q_step * d * 2 ^ shift_step
    let q_add := q_step * 2 ^ shift_step
    1 ≤ r_shift ∧ r_shift ≤ 64 ∧ r < 2 ^ (64 + r_shift) ∧
    d_shift ≤ r_shift ∧ shift_step < 64 ∧
    1 ≤ q_step ∧ q_step < 2 ^ 33 ∧
    q_step * d < 2 ^ 128 ∧
    q_add < 2 ^ 128 ∧
    q + q_add < 2 ^ 128 ∧
    0 < sub_term ∧ sub_term < r ∧
    (q + q_add) * d + (r - sub_term) = n ∧
    r - sub_term < r ∧
    r - sub_term < 2 ^ 127 := by
  intro n d q r d_shift d_hat r_shift r_top shift_step q_step sub_term q_add
  have hr_ne : u128OfPair r_lo r_hi ≠ 0#128 := fun h0 => by
    have := (clz128_gt_63_iff r_lo r_hi).mpr ((u128OfPair_eq_zero_iff r_lo r_hi).mp h0).2; omega
  obtain ⟨hr1, hr2⟩ := clz128_pow2_bounds hr_ne
  obtain ⟨hds1, _, _, _, hd_hat_ge, hd_hat_le, hd_lt_mul, hd_ge_mul⟩ := branch5_dhat_bounds hd hd95
  change 1 ≤ d_shift at hds1
  change 2 ^ 31 + 1 ≤ d_hat at hd_hat_ge
  change d_hat ≤ 2 ^ 32 at hd_hat_le
  change d < d_hat * 2 ^ d_shift at hd_lt_mul
  change (d_hat - 1) * 2 ^ d_shift ≤ d at hd_ge_mul
  change q * d + r = n at hinv
  have hr_bound : r < 2 ^ (64 + r_shift) := by
    rw [show 64 + r_shift = 128 - clz128 r_lo r_hi by omega]; exact hr2
  have hshift_sum : d_shift + shift_step = r_shift := by omega
  have hr_top_ge : 2 ^ 63 ≤ r_top := (Nat.le_div_iff_mul_le (Nat.two_pow_pos r_shift)).mpr (by
    rw [← Nat.pow_add, show 63 + r_shift = 127 - clz128 r_lo r_hi by omega]; exact hr1)
  have hr_top_lt : r_top < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_comm]; exact hr_bound)
  have hq_step_ge : 1 ≤ q_step := (Nat.le_div_iff_mul_le (by omega : 0 < d_hat)).mpr (by
    have h32_63 : 2 ^ 32 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    omega)
  have hq_step_lt : q_step < 2 ^ 33 := Nat.div_lt_of_lt_mul (by
    have h64 : 2 ^ 64 = 2 ^ 31 * 2 ^ 33 := by rw [← Nat.pow_add]
    calc r_top < 2 ^ 31 * 2 ^ 33 := by rw [← h64]; exact hr_top_lt
      _ ≤ d_hat * 2 ^ 33 := Nat.mul_le_mul_right (2 ^ 33) (by omega))
  have hd_pos : 0 < d := bv_toNat_pos_of_ne_zero hd
  have hsub_pos : 0 < sub_term :=
    Nat.mul_pos (Nat.mul_pos (by omega) hd_pos) (Nat.two_pow_pos shift_step)
  have hsub_lt_r : sub_term < r := by
    have hq_dhat : q_step * d_hat ≤ r_top := by rw [Nat.mul_comm]; exact Nat.mul_div_le r_top d_hat
    have hr_ge : r_top * 2 ^ r_shift ≤ r := by rw [Nat.mul_comm]; exact Nat.mul_div_le r (2 ^ r_shift)
    calc sub_term < (q_step * (d_hat * 2 ^ d_shift)) * 2 ^ shift_step :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hd_lt_mul (by omega)) (Nat.two_pow_pos _)
      _ = (q_step * d_hat) * (2 ^ d_shift * 2 ^ shift_step) := by simp only [Nat.mul_assoc]
      _ = (q_step * d_hat) * 2 ^ r_shift := by rw [← Nat.pow_add, hshift_sum]
      _ ≤ r_top * 2 ^ r_shift := Nat.mul_le_mul_right _ hq_dhat
      _ ≤ r := hr_ge
  have hr_lt_128 : r < 2 ^ 128 := (u128OfPair r_lo r_hi).isLt
  have hn_lt_128 : n < 2 ^ 128 := (u128OfPair n_lo n_hi).isLt
  have hqd_lt : q_step * d < 2 ^ 128 := by
    have := Nat.le_mul_of_pos_right (q_step * d) (Nat.two_pow_pos shift_step); omega
  have hqadd_lt : q_add < 2 ^ 128 := by
    have : q_add ≤ sub_term := by
      calc q_add = q_step * 1 * 2 ^ shift_step := by simp [q_add]
        _ ≤ q_step * d * 2 ^ shift_step := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd_pos)
    omega
  have hnew_inv : (q + q_add) * d + (r - sub_term) = n := by
    rw [Nat.add_mul, show q_add * d = sub_term by dsimp only [q_add, sub_term]; rw [Nat.mul_right_comm]]
    omega
  have hqnew_lt : q + q_add < 2 ^ 128 := by
    have := Nat.mul_le_mul_left (q + q_add) hd_pos; rw [Nat.mul_one] at this; omega
  have hr_new_lt_127 : r - sub_term < 2 ^ 127 := by
    have hr_ub : r < (r_top + 1) * 2 ^ r_shift := by
      have hdec : r_top * 2 ^ r_shift + r % 2 ^ r_shift = r := by
        dsimp only [r_top]; rw [Nat.mul_comm]; exact Nat.div_add_mod r (2 ^ r_shift)
      have := Nat.mod_lt r (Nat.two_pow_pos r_shift)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hr_top_ub : r_top + 1 ≤ (q_step + 1) * d_hat := by
      have hdec : q_step * d_hat + r_top % d_hat = r_top := by
        dsimp only [q_step]; rw [Nat.mul_comm]; exact Nat.div_add_mod r_top d_hat
      have := Nat.mod_lt r_top (by omega : 0 < d_hat)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hr_ub2 : r < (q_step * d_hat + d_hat) * 2 ^ r_shift := by
      rw [Nat.add_mul, Nat.one_mul] at hr_top_ub
      exact Nat.lt_of_lt_of_le hr_ub (Nat.mul_le_mul_right (2 ^ r_shift) hr_top_ub)
    have hsub_lb : q_step * (d_hat - 1) * 2 ^ r_shift ≤ sub_term := by
      calc q_step * (d_hat - 1) * 2 ^ r_shift
          = q_step * ((d_hat - 1) * 2 ^ d_shift) * 2 ^ shift_step := by
              rw [← hshift_sum, Nat.pow_add]; simp only [Nat.mul_assoc]
        _ ≤ q_step * d * 2 ^ shift_step := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd_ge_mul)
    have hdiff_factor : q_step * d_hat + d_hat = q_step * (d_hat - 1) + (d_hat + q_step) := by
      conv => lhs; arg 1; rw [show d_hat = (d_hat - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hr_diff : r - sub_term < (d_hat + q_step) * 2 ^ r_shift := by
      rw [hdiff_factor, Nat.add_mul] at hr_ub2; omega
    have hcoeff : d_hat + q_step < 2 ^ 34 := by
      have h34 : 2 ^ 34 = 2 ^ 33 * 2 := Nat.pow_succ 2 33
      have h32_33 : 2 ^ 32 ≤ 2 ^ 33 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc r - sub_term < (d_hat + q_step) * 2 ^ r_shift := hr_diff
      _ ≤ (d_hat + q_step) * 2 ^ 64 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ < 2 ^ 34 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hcoeff (Nat.two_pow_pos 64)
      _ = 2 ^ 98 := by rw [← Nat.pow_add]
      _ < 2 ^ 127 := Nat.pow_lt_pow_right (by omega) (by omega)
  exact ⟨by omega, by omega, hr_bound, by omega, by omega, hq_step_ge, hq_step_lt,
         hqd_lt, hqadd_lt, hqnew_lt, hsub_pos, hsub_lt_r, hnew_inv, by omega, hr_new_lt_127⟩

end VerifiedLibraries.RustStd.U128DivPure

end
