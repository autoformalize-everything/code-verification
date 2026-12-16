/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Float64
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecGrisu
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecDragon

/-!
# Pure Rust `flt2dec` Shortest Decimal Formatting & `<f64 as Display>::fmt` (`Flt2DecDisplay`)

Pure, machine-independent mirror and soundness proofs for Rust's shortest decimal
`f64` formatting pipeline (`core::num::imp::flt2dec` and `<f64 as core::fmt::Display>::fmt`):

- `pureF64DecimalDigits`: Grisu3 fast path (`grisuShortest`) with Dragon fallback
  (`dragonShortest`).
- `pureDigitsToDecStr`: mirror of `core::num::imp::flt2dec::digits_to_dec_str` with
  `Sign::Minus` and `frac_digits = 0`.
- `pureF64Display`: mirror of `<f64 as core::fmt::Display>::fmt`
  (`float_to_decimal_common_shortest::<f64>` with `sign_plus = false`, `frac_digits = 0`).

Key exported theorems:
- `pureF64DecimalDigits_sound`: digit validity, length `≤ 17`, exponent bounds, halfway-interval
  membership, and exact-integer `ds.length ≤ exp` bound.
- `f64RoundsTiesToEven_of_in_interval` & `pureF64DecimalDigits_rounds_ties_to_even`:
  IEEE 754 round-to-nearest-even round-trip correctness.
- `nonIntF64_exp_lt_length`: non-integer finite `f64` values always emit a decimal point.
- `f64RoundsTiesToEven_scale10`: scaling invariance of `F64RoundsTiesToEven`.
- `pureDigitsToDecStr_length` & `pureF64Display_length`: `≤ 327`-byte output length bound.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd.Pure.Float

/-! ## 1. Pure `flt2dec` & `<f64 as Display>::fmt` Mirrors -/

/-- Shortest decimal digits and base-10 exponent `(ds, exp)` (representing `0.ds * 10^exp`)
    for a finite non-zero `f64`, matching `flt2dec::to_shortest_str` (Grisu3 with Dragon fallback). -/
@[expose] def pureF64DecimalDigits (bits : BitVec 64) : List Nat × Int :=
  match (decodeF64 bits).2 with
  | .finite d =>
    match grisuShortest d with
    | some res => res
    | none => dragonShortest d
  | _ => ([], 0)

/-- Pure mirror of `core::num::imp::flt2dec::digits_to_dec_str` with `Sign::Minus` and
    `frac_digits = 0` (`Display` formatting for non-zero finite `f64`). -/
@[expose] def pureDigitsToDecStr (sign : Bool) (ds : List Nat) (exp : Int) : List (BitVec 8) :=
  let signBytes : List (BitVec 8) := if sign then [0x2D#8] else []
  let asciiDigits : List (BitVec 8) := digitsToAscii ds
  if exp ≤ 0 then
    signBytes ++ [0x30#8, 0x2E#8] ++ List.replicate (-exp).toNat (BitVec.ofNat 8 48) ++ asciiDigits
  else if exp.toNat < ds.length then
    signBytes ++ asciiDigits.take exp.toNat ++ [0x2E#8] ++ asciiDigits.drop exp.toNat
  else
    signBytes ++ asciiDigits ++ List.replicate (exp.toNat - ds.length) (BitVec.ofNat 8 48)

/-- Pure mirror of `<f64 as core::fmt::Display>::fmt` (`float_to_decimal_common_shortest` with
    `sign_plus = false`, `frac_digits = 0`). -/
@[expose] def pureF64Display (bits : BitVec 64) : List (BitVec 8) :=
  match decodeF64 bits with
  | (_, .nan) => [0x4E#8, 0x61#8, 0x4E#8]
  | (sign, .infinite) => (if sign then [0x2D#8] else []) ++ [0x69#8, 0x6E#8, 0x66#8]
  | (sign, .zero) => (if sign then [0x2D#8] else []) ++ [0x30#8]
  | (sign, .finite _) =>
    let (ds, exp) := pureF64DecimalDigits bits
    pureDigitsToDecStr sign ds exp

/-! ## 2. Combined Grisu3 + Dragon Digits Soundness -/

theorem pureF64DecimalDigits_sound {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d)) :
    let (ds, exp) := pureF64DecimalDigits bits
    ds ≠ [] ∧
    (∀ c ∈ ds, c < 10) ∧
    1 ≤ ds.head! ∧
    ds.length ≤ 17 ∧
    exp ≤ 309 ∧
    (ds.length : Int) - exp ≤ 324 ∧
    InDecodedInterval d (!d.inclusive) (evalDigits 10 ds) (exp - ds.length) ∧
    (isExactIntF64 bits = true → (ds.length : Int) ≤ exp) := by
  unfold pureF64DecimalDigits
  rw [hdec]
  dsimp only
  cases hgrisu : grisuShortest d with
  | some res =>
    have hg := grisuShortest_sound hdec hgrisu
    rcases res with ⟨ds, exp⟩
    dsimp only at hg ⊢
    rcases hg with ⟨hne, hdigs, hhead, hlen, hexp, h324, hin, hint⟩
    refine ⟨hne, hdigs, hhead, hlen, hexp, h324, ?_, hint⟩
    cases hinc : d.inclusive
    · simp only [Bool.not_false]; exact hin
    · simp only [Bool.not_true]; exact inDecodedInterval_weaken hin
  | none =>
    exact dragonShortest_sound hdec

/-! ## 3. BitVec 64 / `f64SubnormalUnits` & Halfway-Interval to `F64RoundsTiesToEven` -/

private theorem f64PosInf_toNat : f64PosInf.toNat = 2047 * 2 ^ 52 := by decide

private theorem f64Abs_toNat (bits : BitVec 64) :
    (f64Abs bits).toNat = bits.toNat % 2 ^ 63 := by
  unfold f64Abs
  rw [BitVec.toNat_and]
  have hmask : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem bits_exp_frac_eq (b : BitVec 64) (hlt : b < f64PosInf) :
    ((b >>> 52) &&& 0x7ff#64).toNat = b.toNat / 2 ^ 52 ∧
    (b &&& 0x000f_ffff_ffff_ffff#64).toNat = b.toNat % 2 ^ 52 ∧
    b.toNat / 2 ^ 52 < 2047 := by
  have hb_lt : b.toNat < 2047 * 2 ^ 52 := by
    have h := BitVec.lt_def.mp hlt
    rw [f64PosInf_toNat] at h; exact h
  have hdiv_lt : b.toNat / 2 ^ 52 < 2047 := Nat.div_lt_of_lt_mul (by omega)
  refine ⟨?_, ?_, hdiv_lt⟩
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have hshift : b.toNat >>> 52 = b.toNat / 2 ^ 52 := Nat.shiftRight_eq_div_pow _ _
    have hmask : (0x7ff#64).toNat = 2 ^ 11 - 1 := by decide
    rw [hshift, hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_and]
    have hmask : (0x000f_ffff_ffff_ffff#64).toNat = 2 ^ 52 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem bits_exp_frac_abs (bits : BitVec 64) :
    ((bits >>> 52) &&& 0x7ff#64).toNat = ((f64Abs bits >>> 52) &&& 0x7ff#64).toNat ∧
    (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = (f64Abs bits &&& 0x000f_ffff_ffff_ffff#64).toNat := by
  constructor
  · rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        f64Abs_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hmask : (0x7ff#64).toNat = 2 ^ 11 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    rw [h63, Nat.mod_mul_right_div_self]
    exact (Nat.mod_mod _ _).symm
  · rw [BitVec.toNat_and, BitVec.toNat_and, f64Abs_toNat]
    have hmask : (0x000f_ffff_ffff_ffff#64).toNat = 2 ^ 52 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    rw [h63, Nat.mod_mul_right_mod]

private theorem f64SubnormalUnits_eq_div_mod (b : BitVec 64) (hlt : b < f64PosInf) :
    f64SubnormalUnits b =
      if b.toNat / 2 ^ 52 = 0 then b.toNat % 2 ^ 52
      else (2 ^ 52 + b.toNat % 2 ^ 52) * 2 ^ (b.toNat / 2 ^ 52 - 1) := by
  have ⟨he, hf, _⟩ := bits_exp_frac_eq b hlt
  unfold f64SubnormalUnits
  rw [he, hf]

private theorem f64SubnormalUnits_strictMono {a b : BitVec 64}
    (hab : a < b) (hb : b < f64PosInf) :
    f64SubnormalUnits a < f64SubnormalUnits b := by
  have ha : a < f64PosInf := BitVec.lt_trans hab hb
  rw [f64SubnormalUnits_eq_div_mod a ha, f64SubnormalUnits_eq_div_mod b hb]
  have hlt : a.toNat < b.toNat := BitVec.lt_def.mp hab
  let ea := a.toNat / 2 ^ 52
  let fa := a.toNat % 2 ^ 52
  let eb := b.toNat / 2 ^ 52
  let fb := b.toNat % 2 ^ 52
  have hda : 2 ^ 52 * ea + fa = a.toNat := Nat.div_add_mod _ _
  have hdb : 2 ^ 52 * eb + fb = b.toNat := Nat.div_add_mod _ _
  have hfa_lt : fa < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfb_lt : fb < 2 ^ 52 := Nat.mod_lt _ (by decide)
  change (if ea = 0 then fa else (2 ^ 52 + fa) * 2 ^ (ea - 1)) <
         (if eb = 0 then fb else (2 ^ 52 + fb) * 2 ^ (eb - 1))
  have hea_le_eb : ea ≤ eb := by omega
  by_cases heq : ea = eb
  · rw [heq]
    have hfa_lt_fb : fa < fb := by omega
    by_cases h0 : eb = 0
    · simp only [h0, ite_true]; exact hfa_lt_fb
    · simp only [h0, ite_false]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  · have hea_lt_eb : ea < eb := by omega
    have heb_ne : eb ≠ 0 := by omega
    simp only [heb_ne, ite_false]
    have hrhs : 2 ^ 52 * 2 ^ (eb - 1) ≤ (2 ^ 52 + fb) * 2 ^ (eb - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    by_cases h0 : ea = 0
    · simp only [h0, ite_true]
      have hpow : 1 ≤ 2 ^ (eb - 1) := Nat.one_le_pow _ _ (by omega)
      have h1 : 2 ^ 52 ≤ 2 ^ 52 * 2 ^ (eb - 1) := Nat.le_mul_of_pos_right _ hpow
      omega
    · simp only [h0, ite_false]
      have h1 : (2 ^ 52 + fa) * 2 ^ (ea - 1) < (2 ^ 52 + 2 ^ 52) * 2 ^ (ea - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      have h2 : (2 ^ 52 + 2 ^ 52) * 2 ^ (ea - 1) = 2 ^ 52 * 2 ^ ea := by
        have h2a : 2 ^ 52 + 2 ^ 52 = 2 ^ 52 * 2 := by omega
        rw [h2a, Nat.mul_assoc, ← Nat.pow_succ']
        congr 2; omega
      have h3 : 2 ^ 52 * 2 ^ ea ≤ 2 ^ 52 * 2 ^ (eb - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.lt_of_lt_of_le (by rw [← h2]; exact h1) (Nat.le_trans h3 hrhs)

private theorem f64SubnormalUnits_mono {a b : BitVec 64}
    (hab : a ≤ b) (hb : b < f64PosInf) :
    f64SubnormalUnits a ≤ f64SubnormalUnits b := by
  by_cases heq : a = b
  · rw [heq]; exact Nat.le_refl _
  · have hlt : a < b := by
      rw [BitVec.lt_def]
      have hle := BitVec.le_def.mp hab
      have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      omega
    exact Nat.le_of_lt (f64SubnormalUnits_strictMono hlt hb)

private theorem pow5_odd (k : Nat) : (5 ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- 2-adic parity lemma: no decimal `m * 10^e10` with `e10 ≥ -1074` can equal an odd multiple
    of `2^(-1075)`. Used to upgrade subnormal intervals from closed to strict even for odd subnormals. -/
private theorem subnormal_midpoint_ne_decimal {m odd : Nat} {e10 : Int}
    (hodd : odd % 2 = 1) (he10 : -1074 ≤ e10) :
    let num10 := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
    let den10 := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
    num10 * 2 ^ 1075 ≠ odd * den10 := by
  dsimp only
  intro heq
  by_cases hge : e10 ≥ 0
  · simp only [hge, ite_true, Nat.mul_one] at heq
    have h2 : (m * 10 ^ e10.toNat * 2 ^ 1075) % 2 = 0 := by
      have hpow : 2 ^ 1075 = 2 ^ 1074 * 2 := Nat.pow_succ 2 1074
      rw [hpow, ← Nat.mul_assoc]; omega
    omega
  · simp only [hge, ite_false] at heq
    let k := (-e10).toNat
    have hk_le : k ≤ 1074 := by omega
    have h10k : 10 ^ k = 2 ^ k * 5 ^ k := by
      have : (10 : Nat) = 2 * 5 := rfl
      rw [this, Nat.mul_pow]
    have h2split : 2 ^ 1075 = 2 ^ (1075 - k) * 2 ^ k := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul : (m * 2 ^ (1075 - k)) * 2 ^ k = (odd * 5 ^ k) * 2 ^ k := by
      calc (m * 2 ^ (1075 - k)) * 2 ^ k = m * (2 ^ (1075 - k) * 2 ^ k) := by rw [Nat.mul_assoc]
        _ = m * 2 ^ 1075 := by rw [← h2split]
        _ = odd * (2 ^ k * 5 ^ k) := by rw [← h10k]; exact heq
        _ = (odd * 5 ^ k) * 2 ^ k := by ac_rfl
    have hcancel : m * 2 ^ (1075 - k) = odd * 5 ^ k :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hmul
    have hlhs_even : (m * 2 ^ (1075 - k)) % 2 = 0 := by
      have hpow : 2 ^ (1075 - k) = 2 ^ (1074 - k) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc]; omega
    have hrhs_odd : (odd * 5 ^ k) % 2 = 1 := by
      have h5 := pow5_odd k
      rw [Nat.mul_mod, hodd, h5]
    omega

private theorem dist_le_lower {x A B : Nat} (hAB : A < B) (hmid : A + B ≤ 2 * x) :
    Int.natAbs (Int.ofNat x - Int.ofNat B) ≤ Int.natAbs (Int.ofNat x - Int.ofNat A) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem dist_lt_lower {x A B : Nat} (hAB : A < B) (hmid : A + B < 2 * x) :
    Int.natAbs (Int.ofNat x - Int.ofNat B) < Int.natAbs (Int.ofNat x - Int.ofNat A) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem dist_le_upper {x B C : Nat} (hBC : B < C) (hmid : 2 * x ≤ B + C) :
    Int.natAbs (Int.ofNat x - Int.ofNat B) ≤ Int.natAbs (Int.ofNat x - Int.ofNat C) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem dist_lt_upper {x B C : Nat} (hBC : B < C) (hmid : 2 * x < B + C) :
    Int.natAbs (Int.ofNat x - Int.ofNat B) < Int.natAbs (Int.ofNat x - Int.ofNat C) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem dist_mono_lower {x A' A B : Nat} (hA : A' ≤ A) (hAB : A < B) (hmid : A + B ≤ 2 * x) :
    Int.natAbs (Int.ofNat x - Int.ofNat A) ≤ Int.natAbs (Int.ofNat x - Int.ofNat A') := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem dist_mono_upper {x B C C' : Nat} (hC : C ≤ C') (hBC : B < C) (hmid : 2 * x ≤ B + C) :
    Int.natAbs (Int.ofNat x - Int.ofNat C) ≤ Int.natAbs (Int.ofNat x - Int.ofNat C') := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem scale_pow2_le_left {a lhs rhs den num p q : Nat}
    (hrhs : 0 < rhs) (hrel : lhs * q = rhs * p)
    (h : a * lhs * den ≤ num * rhs) : a * p * den ≤ num * q := by
  have h1 := Nat.mul_le_mul_right q h
  have hL : a * lhs * den * q = a * p * den * rhs := by
    rw [Nat.mul_right_comm (a * lhs) den q, Nat.mul_assoc a lhs q, hrel,
        Nat.mul_comm rhs p, ← Nat.mul_assoc a p rhs, Nat.mul_right_comm (a * p) rhs den]
  have hR : num * rhs * q = num * q * rhs := Nat.mul_right_comm num rhs q
  rw [hL, hR] at h1
  exact Nat.le_of_mul_le_mul_right h1 hrhs

private theorem scale_pow2_lt_left {a lhs rhs den num p q : Nat}
    (hq : 0 < q) (hrel : lhs * q = rhs * p)
    (h : a * lhs * den < num * rhs) : a * p * den < num * q := by
  have h1 := Nat.mul_lt_mul_of_pos_right h hq
  have hL : a * lhs * den * q = a * p * den * rhs := by
    rw [Nat.mul_right_comm (a * lhs) den q, Nat.mul_assoc a lhs q, hrel,
        Nat.mul_comm rhs p, ← Nat.mul_assoc a p rhs, Nat.mul_right_comm (a * p) rhs den]
  have hR : num * rhs * q = num * q * rhs := Nat.mul_right_comm num rhs q
  rw [hL, hR] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

private theorem scale_pow2_le_right {a lhs rhs den num p q : Nat}
    (hrhs : 0 < rhs) (hrel : lhs * q = rhs * p)
    (h : num * rhs ≤ a * lhs * den) : num * q ≤ a * p * den := by
  have h1 := Nat.mul_le_mul_right q h
  have hL : num * rhs * q = num * q * rhs := Nat.mul_right_comm num rhs q
  have hR : a * lhs * den * q = a * p * den * rhs := by
    rw [Nat.mul_right_comm (a * lhs) den q, Nat.mul_assoc a lhs q, hrel,
        Nat.mul_comm rhs p, ← Nat.mul_assoc a p rhs, Nat.mul_right_comm (a * p) rhs den]
  rw [hL, hR] at h1
  exact Nat.le_of_mul_le_mul_right h1 hrhs

private theorem scale_pow2_lt_right {a lhs rhs den num p q : Nat}
    (hq : 0 < q) (hrel : lhs * q = rhs * p)
    (h : num * rhs < a * lhs * den) : num * q < a * p * den := by
  have h1 := Nat.mul_lt_mul_of_pos_right h hq
  have hL : num * rhs * q = num * q * rhs := Nat.mul_right_comm num rhs q
  have hR : a * lhs * den * q = a * p * den * rhs := by
    rw [Nat.mul_right_comm (a * lhs) den q, Nat.mul_assoc a lhs q, hrel,
        Nat.mul_comm rhs p, ← Nat.mul_assoc a p rhs, Nat.mul_right_comm (a * p) rhs den]
  rw [hL, hR] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

private theorem f64RoundsTiesToEven_of_neighbors {bits : BitVec 64} {sign : Bool}
    {m : Nat} {e10 : Int}
    (hm_pos : 0 < m)
    (hmag_lt_inf : f64Abs bits < f64PosInf)
    (hmsb : bits.msb = sign)
    (_hmag_pos : 0 < (f64Abs bits).toNat)
    (hno_ovf : (if e10 ≥ 0 then m * 10 ^ e10.toNat else m) <
      (if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat) * (2 ^ 54 - 1) * 2 ^ 970)
    (hmid :
      let mag := f64Abs bits
      let num := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
      let den := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
      let U := f64SubnormalUnits mag
      let magPrev := BitVec.ofNat 64 (mag.toNat - 1)
      let Up := f64SubnormalUnits magPrev
      let x := num * 2 ^ 1074
      (Up * den + U * den ≤ 2 * x ∧ (mag.getLsbD 0 = true → Up * den + U * den < 2 * x)) ∧
      (mag.toNat + 1 < f64PosInf.toNat →
        let magNext := BitVec.ofNat 64 (mag.toNat + 1)
        let Un := f64SubnormalUnits magNext
        2 * x ≤ U * den + Un * den ∧ (mag.getLsbD 0 = true → 2 * x < U * den + Un * den))) :
    F64RoundsTiesToEven sign m e10 bits := by
  let mag := f64Abs bits
  let num := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
  let den := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  have hden_pos : 0 < den := by
    dsimp [den]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  rcases hmid with ⟨⟨hlo_le, hlo_lt⟩, hhi⟩
  have hpair : (if e10 ≥ 0 then (m * 10 ^ e10.toNat, 1) else (m, 10 ^ (-e10).toNat)) = (num, den) := by
    dsimp only [num, den]; by_cases h : e10 ≥ 0 <;> simp [h]
  unfold F64RoundsTiesToEven
  rw [hpair]
  dsimp only
  have hm_ne : m ≠ 0 := by omega
  have hnot_ovf : ¬(num ≥ den * (2 ^ 54 - 1) * 2 ^ 970) := by omega
  refine ⟨hmsb, ?_⟩
  simp only [hm_ne, hnot_ovf, ite_false]
  refine ⟨hmag_lt_inf, fun alt halt_inf => ?_⟩
  by_cases heq : alt = mag
  · subst heq; exact ⟨Nat.le_refl _, fun _ h => absurd rfl h⟩
  · have halt_ne : alt.toNat ≠ mag.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    by_cases hlt : alt.toNat < mag.toNat
    · let magPrev := BitVec.ofNat 64 (mag.toNat - 1)
      have hmp_toNat : magPrev.toNat = mag.toNat - 1 := by
        dsimp [magPrev]; rw [BitVec.toNat_ofNat]
        have : mag.toNat < 2 ^ 64 := mag.isLt
        exact Nat.mod_eq_of_lt (by omega)
      have halt_le_mp : alt ≤ magPrev := by rw [BitVec.le_def, hmp_toNat]; omega
      have hmp_lt_mag : magPrev < mag := by rw [BitVec.lt_def, hmp_toNat]; omega
      have hmp_lt_inf : magPrev < f64PosInf := BitVec.lt_trans hmp_lt_mag hmag_lt_inf
      have hUa_le_Up : f64SubnormalUnits alt ≤ f64SubnormalUnits magPrev :=
        f64SubnormalUnits_mono halt_le_mp hmp_lt_inf
      have hUp_lt_U : f64SubnormalUnits magPrev < f64SubnormalUnits mag :=
        f64SubnormalUnits_strictMono hmp_lt_mag hmag_lt_inf
      have hUa_den : f64SubnormalUnits alt * den ≤ f64SubnormalUnits magPrev * den :=
        Nat.mul_le_mul_right den hUa_le_Up
      have hUp_den_lt : f64SubnormalUnits magPrev * den < f64SubnormalUnits mag * den :=
        Nat.mul_lt_mul_of_pos_right hUp_lt_U hden_pos
      have hle_mp := dist_le_lower hUp_den_lt hlo_le
      have hmp_le_alt := dist_mono_lower hUa_den hUp_den_lt hlo_le
      refine ⟨Nat.le_trans hle_mp hmp_le_alt, fun htie _ => ?_⟩
      cases hlsb : mag.getLsbD 0
      · rfl
      · exfalso
        have hlt_mp := dist_lt_lower hUp_den_lt (hlo_lt hlsb)
        exact Nat.not_lt_of_ge (Nat.le_of_eq htie.symm) (Nat.lt_of_lt_of_le hlt_mp hmp_le_alt)
    · have halt_lt_inf_nat : alt.toNat < f64PosInf.toNat := BitVec.lt_def.mp halt_inf
      have hnext : mag.toNat + 1 < f64PosInf.toNat := by omega
      have ⟨hhi_le, hhi_lt⟩ := hhi hnext
      let magNext := BitVec.ofNat 64 (mag.toNat + 1)
      have hmn_toNat : magNext.toNat = mag.toNat + 1 := by
        dsimp [magNext]; rw [BitVec.toNat_ofNat]
        have : f64PosInf.toNat < 2 ^ 64 := f64PosInf.isLt
        exact Nat.mod_eq_of_lt (by omega)
      have hmag_lt_mn : mag < magNext := by rw [BitVec.lt_def, hmn_toNat]; omega
      have hmn_le_alt : magNext ≤ alt := by rw [BitVec.le_def, hmn_toNat]; omega
      have hmn_lt_inf : magNext < f64PosInf := by rw [BitVec.lt_def, hmn_toNat]; exact hnext
      have hU_lt_Un : f64SubnormalUnits mag < f64SubnormalUnits magNext :=
        f64SubnormalUnits_strictMono hmag_lt_mn hmn_lt_inf
      have hUn_le_Ua : f64SubnormalUnits magNext ≤ f64SubnormalUnits alt :=
        f64SubnormalUnits_mono hmn_le_alt halt_inf
      have hU_den_lt : f64SubnormalUnits mag * den < f64SubnormalUnits magNext * den :=
        Nat.mul_lt_mul_of_pos_right hU_lt_Un hden_pos
      have hUn_den : f64SubnormalUnits magNext * den ≤ f64SubnormalUnits alt * den :=
        Nat.mul_le_mul_right den hUn_le_Ua
      have hle_mn := dist_le_upper hU_den_lt hhi_le
      have hmn_le_alt := dist_mono_upper hUn_den hU_den_lt hhi_le
      refine ⟨Nat.le_trans hle_mn hmn_le_alt, fun htie _ => ?_⟩
      cases hlsb : mag.getLsbD 0
      · rfl
      · exfalso
        have hlt_mn := dist_lt_upper hU_den_lt (hhi_lt hlsb)
        exact Nat.not_lt_of_ge (Nat.le_of_eq htie.symm) (Nat.lt_of_lt_of_le hlt_mn hmn_le_alt)

private theorem f64Rounds_subnormal_case {bits : BitVec 64} {m frac : Nat} {e10 : Int}
    (hm_pos : 0 < m) (he10 : -1074 ≤ e10)
    (hfp : 1 ≤ frac) (hfracLt : frac < 2 ^ 52)
    (hmag_lt_inf : f64Abs bits < f64PosInf)
    (hmag_div : (f64Abs bits).toNat / 2 ^ 52 = 0)
    (hmag_mod : (f64Abs bits).toNat % 2 ^ 52 = frac)
    (hmag_toNat : (f64Abs bits).toNat = frac)
    (hin : InDecodedInterval ⟨frac * 2, 1, 1, -1075, true⟩ false m e10) :
    F64RoundsTiesToEven bits.msb m e10 bits := by
  let mag := f64Abs bits
  let num := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
  let den := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  have hden_pos : 0 < den := by
    dsimp [den]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  simp only [InDecodedInterval] at hin
  have hneg1075 : ¬((-1075 : Int) ≥ 0) := by decide
  have htoNat1075 : (-(-1075 : Int)).toNat = 1075 := by decide
  simp only [hneg1075, ite_false, htoNat1075, Nat.mul_one] at hin
  change (frac * 2 - 1) * den ≤ num * 2 ^ 1075 ∧ num * 2 ^ 1075 ≤ (frac * 2 + 1) * den at hin
  have hne_lo := subnormal_midpoint_ne_decimal (m := m) (odd := frac * 2 - 1) (by omega) he10
  have hne_hi := subnormal_midpoint_ne_decimal (m := m) (odd := frac * 2 + 1) (by omega) he10
  have hlo_str : (frac * 2 - 1) * den < num * 2 ^ 1075 := by
    have : num * 2 ^ 1075 ≠ (frac * 2 - 1) * den := hne_lo
    omega
  have hhi_str : num * 2 ^ 1075 < (frac * 2 + 1) * den := by
    have : num * 2 ^ 1075 ≠ (frac * 2 + 1) * den := hne_hi
    omega
  have h2_1075 : (2 ^ 1075 : Nat) = 2 * 2 ^ 1074 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2x_eq : num * 2 ^ 1075 = 2 * (num * 2 ^ 1074) := by rw [h2_1075, Nat.mul_left_comm]
  have hU_eq : f64SubnormalUnits mag = frac := by
    rw [f64SubnormalUnits_eq_div_mod mag hmag_lt_inf, hmag_div, hmag_mod]; simp
  apply f64RoundsTiesToEven_of_neighbors hm_pos hmag_lt_inf rfl (by omega)
  · have h1 : (frac * 2 + 1) * den < 2 ^ 1075 * den :=
      Nat.mul_lt_mul_of_pos_right (by
        have h53 : 2 ^ 53 < 2 ^ 1075 := Nat.pow_lt_pow_right (by decide) (by omega)
        omega) hden_pos
    have hnum_lt_den : num < den := by
      have hlt2 : num * 2 ^ 1075 < den * 2 ^ 1075 := by
        rw [Nat.mul_comm (2 ^ 1075) den] at h1; exact Nat.lt_trans hhi_str h1
      exact Nat.lt_of_mul_lt_mul_right hlt2
    have hpos : 1 ≤ (2 ^ 54 - 1) * 2 ^ 970 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hle : den ≤ den * ((2 ^ 54 - 1) * 2 ^ 970) := Nat.le_mul_of_pos_right den hpos
    rw [Nat.mul_assoc]; exact Nat.lt_of_lt_of_le hnum_lt_den hle
  · refine ⟨?_, ?_⟩
    · have hmp_eq : f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat - 1)) = frac - 1 := by
        have hmp_nat : (BitVec.ofNat 64 (mag.toNat - 1)).toNat = frac - 1 := by
          rw [BitVec.toNat_ofNat, hmag_toNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hmp_inf : BitVec.ofNat 64 (mag.toNat - 1) < f64PosInf := by
          rw [BitVec.lt_def, hmp_nat, f64PosInf_toNat]; omega
        rw [f64SubnormalUnits_eq_div_mod _ hmp_inf, hmp_nat]
        have hdiv0 : (frac - 1) / 2 ^ 52 = 0 := Nat.div_eq_of_lt (by omega)
        have hmod0 : (frac - 1) % 2 ^ 52 = frac - 1 := Nat.mod_eq_of_lt (by omega)
        simp [hdiv0, hmod0]
      rw [hU_eq, hmp_eq]
      have hsum : (frac - 1) * den + frac * den = (frac * 2 - 1) * den := by
        rw [← Nat.add_mul, show frac - 1 + frac = frac * 2 - 1 by omega]
      rw [hsum, ← h2x_eq]
      exact ⟨Nat.le_of_lt hlo_str, fun _ => hlo_str⟩
    · intro hnext
      have hmn_eq : f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat + 1)) = frac + 1 := by
        have hmn_nat : (BitVec.ofNat 64 (mag.toNat + 1)).toNat = frac + 1 := by
          rw [BitVec.toNat_ofNat, hmag_toNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hmn_inf : BitVec.ofNat 64 (mag.toNat + 1) < f64PosInf := by
          rw [BitVec.lt_def, hmn_nat, f64PosInf_toNat]; omega
        rw [f64SubnormalUnits_eq_div_mod _ hmn_inf, hmn_nat]
        by_cases hmax : frac + 1 < 2 ^ 52
        · have hdiv0 : (frac + 1) / 2 ^ 52 = 0 := Nat.div_eq_of_lt hmax
          have hmod0 : (frac + 1) % 2 ^ 52 = frac + 1 := Nat.mod_eq_of_lt hmax
          simp [hdiv0, hmod0]
        · have hfeq : frac + 1 = 2 ^ 52 := by omega
          rw [hfeq]; simp
      dsimp only
      rw [hU_eq, hmn_eq]
      have hsum : frac * den + (frac + 1) * den = (frac * 2 + 1) * den := by
        rw [← Nat.add_mul, show frac + (frac + 1) = frac * 2 + 1 by omega]
      rw [hsum, ← h2x_eq]
      exact ⟨Nat.le_of_lt hhi_str, fun _ => hhi_str⟩

private theorem f64Rounds_normal_frac0_case {bits : BitVec 64} {m expField : Nat} {e10 : Int}
    (hm_pos : 0 < m) (hexp_pos : 1 ≤ expField) (hexp_lt : expField < 2047)
    (hmag_lt_inf : f64Abs bits < f64PosInf)
    (hmag_toNat : (f64Abs bits).toNat = expField * 2 ^ 52)
    (hmag_lsb : (f64Abs bits).getLsbD 0 = false)
    (hU_eq : f64SubnormalUnits (f64Abs bits) = 2 ^ 52 * 2 ^ (expField - 1))
    (hin : InDecodedInterval ⟨2 ^ 52 * 4, 1, 2, (expField : Int) - 1075 - 2, true⟩ false m e10) :
    F64RoundsTiesToEven bits.msb m e10 bits := by
  let mag := f64Abs bits
  let num := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
  let den := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  have hden_pos : 0 < den := by
    dsimp [den]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  simp only [InDecodedInterval, Bool.false_eq_true, ↓reduceIte] at hin
  let lhs2 := if (expField : Int) - 1075 - 2 ≥ 0 then 2 ^ ((expField : Int) - 1075 - 2).toNat else 1
  let rhs2 := if (expField : Int) - 1075 - 2 ≥ 0 then 1 else 2 ^ (-((expField : Int) - 1075 - 2)).toNat
  have hrhs2_pos : 0 < rhs2 := by
    dsimp [rhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  have h2rel : lhs2 * 2 ^ 1077 = rhs2 * 2 ^ expField := by
    dsimp only [lhs2, rhs2]
    by_cases hge : (expField : Int) - 1075 - 2 ≥ 0
    · simp only [hge, ite_true, Nat.one_mul, ← Nat.pow_add]; congr 1; omega
    · simp only [hge, ite_false, Nat.one_mul, ← Nat.pow_add]; congr 1; omega
  change (2 ^ 52 * 4 - 1) * lhs2 * den ≤ num * rhs2 ∧
         num * rhs2 ≤ (2 ^ 52 * 4 + 2) * lhs2 * den at hin
  have hlo_scaled : (2 ^ 52 * 4 - 1) * 2 ^ expField * den ≤ num * 2 ^ 1077 :=
    scale_pow2_le_left hrhs2_pos h2rel hin.1
  have hhi_scaled : num * 2 ^ 1077 ≤ (2 ^ 52 * 4 + 2) * 2 ^ expField * den :=
    scale_pow2_le_right hrhs2_pos h2rel hin.2
  have h2_1077 : (2 ^ 1077 : Nat) = 8 * 2 ^ 1074 := by
    have : 1077 = 3 + 1074 := rfl
    rw [this, Nat.pow_add]
  have h2_exp : 2 ^ expField = 2 * 2 ^ (expField - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  apply f64RoundsTiesToEven_of_neighbors hm_pos hmag_lt_inf rfl
    (by rw [hmag_toNat]; exact Nat.mul_pos hexp_pos (by decide))
  · have hpow_le : 2 ^ expField ≤ 2 ^ 2046 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2046 : 2 ^ 2046 = 2 ^ 969 * 2 ^ 1077 := by rw [← Nat.pow_add]
    have h970 : 2 ^ 970 = 2 * 2 ^ 969 := by rw [← Nat.pow_succ']
    have hcmp : (2 ^ 52 * 4 + 2) * 2 ^ expField < (2 ^ 54 - 1) * 2 ^ 970 * 2 ^ 1077 := by
      have h1 : (2 ^ 52 * 4 + 2) * 2 ^ expField ≤ (2 ^ 54 + 2) * 2 ^ 2046 :=
        Nat.mul_le_mul (by decide) hpow_le
      have h2 : (2 ^ 54 + 2) * (2 ^ 969 * 2 ^ 1077) < ((2 ^ 54 - 1) * 2) * (2 ^ 969 * 2 ^ 1077) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      rw [h2046] at h1
      have h3 : ((2 ^ 54 - 1) * 2) * (2 ^ 969 * 2 ^ 1077) = (2 ^ 54 - 1) * 2 ^ 970 * 2 ^ 1077 := by
        rw [h970]
      exact Nat.lt_of_le_of_lt h1 (by rw [← h3]; exact h2)
    have hmul := Nat.mul_lt_mul_of_pos_right hcmp hden_pos
    have hlt := Nat.lt_of_le_of_lt hhi_scaled hmul
    have hR : (2 ^ 54 - 1) * 2 ^ 970 * 2 ^ 1077 * den = (den * (2 ^ 54 - 1) * 2 ^ 970) * 2 ^ 1077 := by
      rw [Nat.mul_right_comm ((2 ^ 54 - 1) * 2 ^ 970), Nat.mul_comm ((2 ^ 54 - 1) * 2 ^ 970) den,
          ← Nat.mul_assoc den]
    rw [hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  · refine ⟨⟨?_, fun h => by rw [hmag_lsb] at h; cases h⟩, fun hnext => ⟨?_, fun h => by rw [hmag_lsb] at h; cases h⟩⟩
    · have hmp_nat : (BitVec.ofNat 64 (mag.toNat - 1)).toNat = (expField - 1) * 2 ^ 52 + (2 ^ 52 - 1) := by
        rw [BitVec.toNat_ofNat, hmag_toNat]
        have h1 : expField * 2 ^ 52 - 1 = (expField - 1) * 2 ^ 52 + (2 ^ 52 - 1) := by
          have h2 : expField * 2 ^ 52 = (expField - 1) * 2 ^ 52 + 2 ^ 52 := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hexp_pos]
          omega
        have hlt64 : expField * 2 ^ 52 - 1 < 2 ^ 64 := by
          have : 2047 * 2 ^ 52 < 2 ^ 64 := by decide
          have hle : expField * 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [Nat.mod_eq_of_lt hlt64, h1]
      have hmp_inf : BitVec.ofNat 64 (mag.toNat - 1) < f64PosInf := by
        rw [BitVec.lt_def, hmp_nat, f64PosInf_toNat]
        have hle : (expField - 1) * 2 ^ 52 ≤ 2045 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
        have h2046 : 2045 * 2 ^ 52 + (2 ^ 52 - 1) < 2047 * 2 ^ 52 := by decide
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle (2 ^ 52 - 1)) h2046
      have hmp_div : (BitVec.ofNat 64 (mag.toNat - 1)).toNat / 2 ^ 52 = expField - 1 := by
        rw [hmp_nat, Nat.mul_comm (expField - 1) (2 ^ 52), Nat.mul_add_div (by decide)]
        have h2 : (2 ^ 52 - 1) / 2 ^ 52 = 0 := Nat.div_eq_of_lt (by decide)
        omega
      have hmp_mod : (BitVec.ofNat 64 (mag.toNat - 1)).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
        rw [hmp_nat, Nat.mul_add_mod_self_right]
      have h4le : 4 * (f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat - 1)) + f64SubnormalUnits mag) ≤
          (2 ^ 52 * 4 - 1) * 2 ^ expField := by
        rw [f64SubnormalUnits_eq_div_mod _ hmp_inf, hmp_div, hmp_mod, hU_eq]
        by_cases he1 : expField = 1
        · subst he1; decide
        · have hne0 : expField - 1 ≠ 0 := by omega
          have hsub2 : expField - 1 - 1 = expField - 2 := by omega
          simp only [hne0, ite_false, hsub2]
          have h2a : 2 ^ (expField - 1) = 2 * 2 ^ (expField - 2) := by
            rw [← Nat.pow_succ']; congr 1; omega
          have h2b : 2 ^ expField = 4 * 2 ^ (expField - 2) := by
            have h4 : (4 : Nat) = 2 ^ 2 := rfl
            rw [h4, ← Nat.pow_add]; congr 1; omega
          rw [h2a, h2b]
          have hfactor : 4 * ((2 ^ 52 + (2 ^ 52 - 1)) * 2 ^ (expField - 2) + 2 ^ 52 * (2 * 2 ^ (expField - 2))) =
              (2 ^ 52 * 4 - 1) * (4 * 2 ^ (expField - 2)) := by
            calc 4 * ((2 ^ 52 + (2 ^ 52 - 1)) * 2 ^ (expField - 2) + 2 ^ 52 * (2 * 2 ^ (expField - 2)))
                = 4 * ((2 ^ 52 + (2 ^ 52 - 1) + 2 ^ 52 * 2) * 2 ^ (expField - 2)) := by
                    rw [← Nat.mul_assoc (2 ^ 52) 2, ← Nat.add_mul]
              _ = (2 ^ 52 * 4 - 1) * (4 * 2 ^ (expField - 2)) := by
                    have hc : 2 ^ 52 + (2 ^ 52 - 1) + 2 ^ 52 * 2 = 2 ^ 52 * 4 - 1 := by decide
                    rw [hc, Nat.mul_left_comm]
          rw [hfactor]; exact Nat.le_refl _
      have hmul4 : 4 * (f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat - 1)) * den + f64SubnormalUnits mag * den) ≤
          4 * (2 * (num * 2 ^ 1074)) := by
        have hL : 4 * (f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat - 1)) * den + f64SubnormalUnits mag * den) =
            4 * (f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat - 1)) + f64SubnormalUnits mag) * den := by
          rw [← Nat.add_mul, Nat.mul_assoc]
        have hR : 4 * (2 * (num * 2 ^ 1074)) = num * 2 ^ 1077 := by
          rw [h2_1077, ← Nat.mul_assoc 4 2, Nat.mul_left_comm 8 num]
        rw [hL, hR]
        exact Nat.le_trans (Nat.mul_le_mul_right den h4le) hlo_scaled
      exact Nat.le_of_mul_le_mul_left hmul4 (by decide)
    · have hmn_nat : (BitVec.ofNat 64 (mag.toNat + 1)).toNat = expField * 2 ^ 52 + 1 := by
        rw [BitVec.toNat_ofNat, hmag_toNat]
        have hle : expField * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
        have hlt64 : expField * 2 ^ 52 + 1 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 1) (by decide)
        exact Nat.mod_eq_of_lt hlt64
      have hmn_inf : BitVec.ofNat 64 (mag.toNat + 1) < f64PosInf := by
        rw [BitVec.lt_def, hmn_nat, f64PosInf_toNat]
        have hle : expField * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
        have h2046 : 2046 * 2 ^ 52 + 1 < 2047 * 2 ^ 52 := by decide
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 1) h2046
      have hmn_div : (BitVec.ofNat 64 (mag.toNat + 1)).toNat / 2 ^ 52 = expField := by
        rw [hmn_nat, Nat.mul_comm expField (2 ^ 52), Nat.mul_add_div (by decide)]
        have h2 : (1 : Nat) / 2 ^ 52 = 0 := by decide
        omega
      have hmn_mod : (BitVec.ofNat 64 (mag.toNat + 1)).toNat % 2 ^ 52 = 1 := by
        rw [hmn_nat, Nat.mul_add_mod_self_right]
      have h4eq : (2 ^ 52 * 4 + 2) * 2 ^ expField =
          4 * (f64SubnormalUnits mag + f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat + 1))) := by
        rw [f64SubnormalUnits_eq_div_mod _ hmn_inf, hmn_div, hmn_mod, hU_eq]
        have hne0 : expField ≠ 0 := by omega
        simp only [hne0, ite_false]
        rw [h2_exp]
        calc (2 ^ 52 * 4 + 2) * (2 * 2 ^ (expField - 1))
            = (4 * (2 ^ 52 + (2 ^ 52 + 1))) * 2 ^ (expField - 1) := by
                have hc : (2 ^ 52 * 4 + 2) * 2 = 4 * (2 ^ 52 + (2 ^ 52 + 1)) := by decide
                rw [← Nat.mul_assoc, hc]
          _ = 4 * (2 ^ 52 * 2 ^ (expField - 1) + (2 ^ 52 + 1) * 2 ^ (expField - 1)) := by
                rw [Nat.mul_assoc, Nat.add_mul]
      have hmul4 : 4 * (2 * (num * 2 ^ 1074)) ≤
          4 * (f64SubnormalUnits mag * den + f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat + 1)) * den) := by
        have hL : 4 * (2 * (num * 2 ^ 1074)) = num * 2 ^ 1077 := by
          rw [h2_1077, ← Nat.mul_assoc 4 2, Nat.mul_left_comm 8 num]
        have hR : 4 * (f64SubnormalUnits mag * den + f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat + 1)) * den) =
            (2 ^ 52 * 4 + 2) * 2 ^ expField * den := by
          rw [h4eq, ← Nat.add_mul, Nat.mul_assoc]
        rw [hL, hR]; exact hhi_scaled
      exact Nat.le_of_mul_le_mul_left hmul4 (by decide)

private theorem f64Rounds_normal_pos_case {bits : BitVec 64} {m expField frac : Nat} {e10 : Int}
    (hm_pos : 0 < m) (hexp_pos : 1 ≤ expField) (hexp_lt : expField < 2047)
    (hfp : 1 ≤ frac) (hfracLt : frac < 2 ^ 52)
    (hmag_lt_inf : f64Abs bits < f64PosInf)
    (hmag_toNat : (f64Abs bits).toNat = expField * 2 ^ 52 + frac)
    (hmag_lsb : (f64Abs bits).getLsbD 0 = decide (frac % 2 = 1))
    (hU_eq : f64SubnormalUnits (f64Abs bits) = (2 ^ 52 + frac) * 2 ^ (expField - 1))
    (hin : InDecodedInterval ⟨(2 ^ 52 + frac) * 2, 1, 1, (expField : Int) - 1075 - 1, (2 ^ 52 + frac) % 2 == 0⟩
      (!((2 ^ 52 + frac) % 2 == 0)) m e10) :
    F64RoundsTiesToEven bits.msb m e10 bits := by
  let mag := f64Abs bits
  let num := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
  let den := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  have hden_pos : 0 < den := by
    dsimp [den]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  have heven_eq : ((2 ^ 52 + frac) % 2 == 0) = !mag.getLsbD 0 := by
    rw [hmag_lsb]
    have h2_52 : (2 ^ 52 : Nat) = 2 ^ 51 * 2 := by decide
    cases hmod : frac % 2 with
    | zero => simp [Nat.add_mod, h2_52, hmod]
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0; simp [Nat.add_mod, h2_52, hmod]
  simp only [heven_eq, Bool.not_not, InDecodedInterval] at hin
  let lhs2 := if (expField : Int) - 1075 - 1 ≥ 0 then 2 ^ ((expField : Int) - 1075 - 1).toNat else 1
  let rhs2 := if (expField : Int) - 1075 - 1 ≥ 0 then 1 else 2 ^ (-((expField : Int) - 1075 - 1)).toNat
  have hrhs2_pos : 0 < rhs2 := by
    dsimp [rhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  have h2rel : lhs2 * 2 ^ 1076 = rhs2 * 2 ^ expField := by
    dsimp only [lhs2, rhs2]
    by_cases hge : (expField : Int) - 1075 - 1 ≥ 0
    · simp only [hge, ite_true, Nat.one_mul, ← Nat.pow_add]; congr 1; omega
    · simp only [hge, ite_false, Nat.one_mul, ← Nat.pow_add]; congr 1; omega
  have h2_1076 : (2 ^ 1076 : Nat) = 4 * 2 ^ 1074 := by
    have : 1076 = 2 + 1074 := rfl
    rw [this, Nat.pow_add]
  have h2_1076_pos : 0 < 2 ^ 1076 := Nat.pow_pos (by decide)
  have h2_exp : 2 ^ expField = 2 * 2 ^ (expField - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlo_sc_le : ((2 ^ 52 + frac) * 2 - 1) * 2 ^ expField * den ≤ num * 2 ^ 1076 := by
    cases hlsb : mag.getLsbD 0
    · simp only [hlsb, Bool.false_eq_true, ite_false] at hin
      exact scale_pow2_le_left hrhs2_pos h2rel hin.1
    · simp only [hlsb, ite_true] at hin
      exact Nat.le_of_lt (scale_pow2_lt_left h2_1076_pos h2rel hin.1)
  have hlo_sc_lt : mag.getLsbD 0 = true →
      ((2 ^ 52 + frac) * 2 - 1) * 2 ^ expField * den < num * 2 ^ 1076 := by
    intro hlsb; simp only [hlsb, ite_true] at hin
    exact scale_pow2_lt_left h2_1076_pos h2rel hin.1
  have hhi_sc_le : num * 2 ^ 1076 ≤ ((2 ^ 52 + frac) * 2 + 1) * 2 ^ expField * den := by
    cases hlsb : mag.getLsbD 0
    · simp only [hlsb, Bool.false_eq_true, ite_false] at hin
      exact scale_pow2_le_right hrhs2_pos h2rel hin.2
    · simp only [hlsb, ite_true] at hin
      exact Nat.le_of_lt (scale_pow2_lt_right h2_1076_pos h2rel hin.2)
  have hhi_sc_lt : mag.getLsbD 0 = true →
      num * 2 ^ 1076 < ((2 ^ 52 + frac) * 2 + 1) * 2 ^ expField * den := by
    intro hlsb; simp only [hlsb, ite_true] at hin
    exact scale_pow2_lt_right h2_1076_pos h2rel hin.2
  apply f64RoundsTiesToEven_of_neighbors hm_pos hmag_lt_inf rfl
    (by rw [hmag_toNat]; have : 1 ≤ expField * 2 ^ 52 := Nat.mul_pos hexp_pos (by decide); omega)
  · have h2046 : 2 ^ 2046 = 2 ^ 970 * 2 ^ 1076 := by rw [← Nat.pow_add]
    have hR : (2 ^ 54 - 1) * (2 ^ 970 * 2 ^ 1076) * den = (den * (2 ^ 54 - 1) * 2 ^ 970) * 2 ^ 1076 := by
      rw [← Nat.mul_assoc (2 ^ 54 - 1), Nat.mul_right_comm ((2 ^ 54 - 1) * 2 ^ 970),
          Nat.mul_comm ((2 ^ 54 - 1) * 2 ^ 970) den, ← Nat.mul_assoc den]
    by_cases hmax : expField = 2046 ∧ frac = 2 ^ 52 - 1
    · rcases hmax with ⟨hemax, hfmax⟩
      have hlsb_t : mag.getLsbD 0 = true := by rw [hmag_lsb, hfmax]; decide
      have hlt := hhi_sc_lt hlsb_t
      rw [hemax, hfmax, h2046] at hlt
      have hc : (2 ^ 52 + (2 ^ 52 - 1)) * 2 + 1 = 2 ^ 54 - 1 := by decide
      rw [hc, hR] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    · have hcmp : ((2 ^ 52 + frac) * 2 + 1) * 2 ^ expField < (2 ^ 54 - 1) * 2 ^ 2046 := by
        by_cases hemax : expField = 2046
        · subst hemax
          have hfl : frac < 2 ^ 52 - 1 := by omega
          exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
        · have hpow_le : 2 ^ expField ≤ 2 ^ 2045 := Nat.pow_le_pow_right (by decide) (by omega)
          have h2046' : 2 ^ 2046 = 2 * 2 ^ 2045 := by rw [← Nat.pow_succ']
          have h1 : ((2 ^ 52 + frac) * 2 + 1) * 2 ^ expField ≤ (2 ^ 54 - 1) * 2 ^ 2045 :=
            Nat.mul_le_mul (by omega) hpow_le
          have h2 : (2 ^ 54 - 1) * 2 ^ 2045 < (2 ^ 54 - 1) * (2 * 2 ^ 2045) :=
            Nat.mul_lt_mul_of_pos_left (by
              have hp : 0 < 2 ^ 2045 := Nat.pow_pos (by decide); omega) (by decide)
          rw [h2046']; exact Nat.lt_of_le_of_lt h1 h2
      have hmul := Nat.mul_lt_mul_of_pos_right hcmp hden_pos
      have hlt := Nat.lt_of_le_of_lt hhi_sc_le hmul
      rw [h2046, hR] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
  · refine ⟨?_, ?_⟩
    · have hmp_nat : (BitVec.ofNat 64 (mag.toNat - 1)).toNat = expField * 2 ^ 52 + (frac - 1) := by
        rw [BitVec.toNat_ofNat, hmag_toNat]
        have hlt64 : expField * 2 ^ 52 + frac - 1 < 2 ^ 64 := by
          have : 2047 * 2 ^ 52 < 2 ^ 64 := by decide
          have hle : expField * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [Nat.mod_eq_of_lt hlt64]; omega
      have hmp_inf : BitVec.ofNat 64 (mag.toNat - 1) < f64PosInf := by
        rw [BitVec.lt_def, hmp_nat, f64PosInf_toNat]
        have hle : expField * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
        omega
      have hmp_div : (BitVec.ofNat 64 (mag.toNat - 1)).toNat / 2 ^ 52 = expField := by
        rw [hmp_nat, Nat.mul_comm expField (2 ^ 52), Nat.mul_add_div (by decide)]
        have h2 : (frac - 1) / 2 ^ 52 = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hmp_mod : (BitVec.ofNat 64 (mag.toNat - 1)).toNat % 2 ^ 52 = frac - 1 := by
        rw [hmp_nat, Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
      have h2eq : ((2 ^ 52 + frac) * 2 - 1) * 2 ^ expField =
          2 * (f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat - 1)) + f64SubnormalUnits mag) := by
        rw [f64SubnormalUnits_eq_div_mod _ hmp_inf, hmp_div, hmp_mod, hU_eq]
        have hne0 : expField ≠ 0 := by omega
        simp only [hne0, ite_false]
        rw [h2_exp, ← Nat.add_mul]
        have hc : (2 ^ 52 + frac) * 2 - 1 = (2 ^ 52 + (frac - 1)) + (2 ^ 52 + frac) := by omega
        rw [hc, Nat.mul_left_comm]
      have hL_eq : 2 * (f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat - 1)) * den + f64SubnormalUnits mag * den) =
          ((2 ^ 52 + frac) * 2 - 1) * 2 ^ expField * den := by
        rw [h2eq, ← Nat.add_mul, Nat.mul_assoc]
      have hR_eq : 2 * (2 * (num * 2 ^ 1074)) = num * 2 ^ 1076 := by
        rw [h2_1076, ← Nat.mul_assoc 2 2, Nat.mul_left_comm 4 num]
      refine ⟨Nat.le_of_mul_le_mul_left (by rw [hL_eq, hR_eq]; exact hlo_sc_le) (by decide),
        fun hlsb => Nat.lt_of_mul_lt_mul_left (a := 2) (by rw [hL_eq, hR_eq]; exact hlo_sc_lt hlsb)⟩
    · intro hnext
      have hmn_nat : (BitVec.ofNat 64 (mag.toNat + 1)).toNat = expField * 2 ^ 52 + (frac + 1) := by
        rw [BitVec.toNat_ofNat]
        have hlt64 : mag.toNat + 1 < 2 ^ 64 := Nat.lt_trans hnext f64PosInf.isLt
        rw [Nat.mod_eq_of_lt hlt64, hmag_toNat, Nat.add_assoc]
      have hmn_inf : BitVec.ofNat 64 (mag.toNat + 1) < f64PosInf := by
        rw [BitVec.lt_def, hmn_nat, ← Nat.add_assoc, ← hmag_toNat]; exact hnext
      have hUn_eq : f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat + 1)) =
          (2 ^ 52 + frac + 1) * 2 ^ (expField - 1) := by
        rw [f64SubnormalUnits_eq_div_mod _ hmn_inf, hmn_nat]
        by_cases hfl : frac + 1 < 2 ^ 52
        · have hdiv : (expField * 2 ^ 52 + (frac + 1)) / 2 ^ 52 = expField := by
            have h1 := Nat.mul_add_div (by decide : 0 < 2 ^ 52) expField (frac + 1)
            have h2 : (frac + 1) / 2 ^ 52 = 0 := Nat.div_eq_of_lt hfl
            rw [Nat.mul_comm] at h1; omega
          have hmod : (expField * 2 ^ 52 + (frac + 1)) % 2 ^ 52 = frac + 1 := by
            rw [Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt hfl
          rw [hdiv, hmod]
          have hne0 : expField ≠ 0 := by omega
          simp only [hne0, ite_false, Nat.add_assoc]
        · have hfeq : frac + 1 = 2 ^ 52 := by omega
          have hsum : expField * 2 ^ 52 + (frac + 1) = (expField + 1) * 2 ^ 52 := by
            rw [hfeq, Nat.add_one_mul]
          rw [hsum, Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left]
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
            Nat.add_zero, Nat.add_sub_cancel]
          rw [h2_exp, ← Nat.mul_assoc]
          have hc : 2 ^ 52 + frac + 1 = 2 ^ 52 * 2 := by omega
          rw [hc]
      have h2eq : ((2 ^ 52 + frac) * 2 + 1) * 2 ^ expField =
          2 * (f64SubnormalUnits mag + f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat + 1))) := by
        rw [hU_eq, hUn_eq, h2_exp, ← Nat.add_mul]
        have hc : (2 ^ 52 + frac) * 2 + 1 = (2 ^ 52 + frac) + (2 ^ 52 + frac + 1) := by omega
        rw [hc, Nat.mul_left_comm]
      have hL_eq : 2 * (2 * (num * 2 ^ 1074)) = num * 2 ^ 1076 := by
        rw [h2_1076, ← Nat.mul_assoc 2 2, Nat.mul_left_comm 4 num]
      have hR_eq : 2 * (f64SubnormalUnits mag * den + f64SubnormalUnits (BitVec.ofNat 64 (mag.toNat + 1)) * den) =
          ((2 ^ 52 + frac) * 2 + 1) * 2 ^ expField * den := by
        rw [h2eq, ← Nat.add_mul, Nat.mul_assoc]
      refine ⟨Nat.le_of_mul_le_mul_left (by rw [hL_eq, hR_eq]; exact hhi_sc_le) (by decide),
        fun hlsb => Nat.lt_of_mul_lt_mul_left (a := 2) (by rw [hL_eq, hR_eq]; exact hhi_sc_lt hlsb)⟩

/-- Any decimal `m * 10^e10` (`m > 0`, `e10 ≥ -1074`) inside the decoded rounding interval
    `InDecodedInterval d (!d.inclusive) m e10` rounds ties-to-even back to `bits`. -/
theorem f64RoundsTiesToEven_of_in_interval {bits : BitVec 64} {sign : Bool} {d : Decoded}
    {m : Nat} {e10 : Int}
    (hdec : decodeF64 bits = (sign, .finite d))
    (hm_pos : 0 < m) (he10 : -1074 ≤ e10)
    (hin : InDecodedInterval d (!d.inclusive) m e10) :
    F64RoundsTiesToEven sign m e10 bits := by
  have hdec' := hdec
  unfold decodeF64 at hdec'
  have ⟨hexp_abs, hfrac_abs⟩ := bits_exp_frac_abs bits
  generalize hexpF : ((bits >>> 52) &&& 0x7ff#64).toNat = expField at hdec' hexp_abs
  generalize hfracF : (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = frac at hdec' hfrac_abs
  have hexpLe : expField ≤ 2047 := by
    rw [← hexpF, BitVec.toNat_and]; exact Nat.and_le_right
  have hfracLt : frac < 2 ^ 52 := by
    rw [← hfracF, BitVec.toNat_and]
    have h2 : (bits.toNat &&& (0x000f_ffff_ffff_ffff#64).toNat) ≤ (0x000f_ffff_ffff_ffff#64).toNat :=
      Nat.and_le_right
    have h3 : (0x000f_ffff_ffff_ffff#64).toNat = 2 ^ 52 - 1 := by decide
    omega
  by_cases h7ff : expField == 0x7ff
  · simp only [h7ff, ite_true] at hdec'; split at hdec' <;> cases hdec'
  · simp only [h7ff, Bool.false_eq_true, ite_false] at hdec'
    have hexp_lt : expField < 2047 := by
      have : expField ≠ 2047 := by simpa using h7ff
      omega
    let mag := f64Abs bits
    have hmag_lt_inf : mag < f64PosInf := by
      rw [BitVec.lt_def, f64PosInf_toNat]
      have hdiv : mag.toNat / 2 ^ 52 = expField := by
        have h1 : ((mag >>> 52) &&& 0x7ff#64).toNat = expField := hexp_abs.symm
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
        have hmask : (0x7ff#64).toNat = 2 ^ 11 - 1 := by decide
        have hlt63 : mag.toNat < 2 ^ 63 := by rw [f64Abs_toNat]; exact Nat.mod_lt _ (by decide)
        have hdiv11 : mag.toNat / 2 ^ 52 < 2 ^ 11 := by
          have : 2 ^ 63 = 2 ^ 11 * 2 ^ 52 := by decide
          exact Nat.div_lt_of_lt_mul (by omega)
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdiv11] at h1
        exact h1
      have hrem : mag.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
      have hdm := Nat.div_add_mod mag.toNat (2 ^ 52)
      omega
    have ⟨hmag_exp, hmag_frac, _⟩ := bits_exp_frac_eq mag hmag_lt_inf
    have hmag_div : mag.toNat / 2 ^ 52 = expField := by rw [← hmag_exp, ← hexp_abs]
    have hmag_mod : mag.toNat % 2 ^ 52 = frac := by rw [← hmag_frac, ← hfrac_abs]
    have hmag_toNat : mag.toNat = expField * 2 ^ 52 + frac := by
      have hdm := Nat.div_add_mod mag.toNat (2 ^ 52)
      rw [hmag_div, hmag_mod, Nat.mul_comm] at hdm; exact hdm.symm
    have hmag_lsb : mag.getLsbD 0 = decide (frac % 2 = 1) := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, hmag_toNat]
      simp only [Nat.testBit_zero]
      have h2_52 : (2 ^ 52 : Nat) = 2 ^ 51 * 2 := by decide
      rw [h2_52, ← Nat.mul_assoc]
      cases hmod : frac % 2 with
      | zero => simp [Nat.add_mod, hmod]
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0; simp [Nat.add_mod, hmod]
    by_cases h0 : expField == 0
    · simp only [h0, ite_true] at hdec'
      have hexp0 : expField = 0 := by simpa using h0
      by_cases hf0 : frac == 0
      · simp [hf0] at hdec'
      · simp only [hf0, Bool.false_eq_true, ite_false] at hdec'
        have hfp : 1 ≤ frac := by have hne : frac ≠ 0 := (by simpa using hf0); omega
        cases hdec'
        simp only [Bool.not_true] at hin
        exact f64Rounds_subnormal_case hm_pos he10 hfp hfracLt hmag_lt_inf
          (by rw [hmag_div, hexp0]) hmag_mod (by rw [hmag_toNat, hexp0, Nat.zero_mul, Nat.zero_add]) hin
    · simp only [h0, Bool.false_eq_true, ite_false] at hdec'
      have hexp_pos : 1 ≤ expField := by have hne : expField ≠ 0 := (by simpa using h0); omega
      have hU_eq : f64SubnormalUnits mag = (2 ^ 52 + frac) * 2 ^ (expField - 1) := by
        rw [f64SubnormalUnits_eq_div_mod mag hmag_lt_inf, hmag_div, hmag_mod]
        have hne : expField ≠ 0 := by omega
        simp [hne]
      by_cases hf0 : frac == 0
      · simp only [hf0, ite_true] at hdec'
        have hfeq : frac = 0 := by simpa using hf0
        cases hdec'
        have heven : (2 ^ 52 % 2 == 0) = true := by decide
        have hlsb_f : mag.getLsbD 0 = false := by rw [hmag_lsb, hfeq]; decide
        simp only [hfeq, Nat.add_zero] at hin hmag_toNat hU_eq
        simp only [heven, Bool.not_true] at hin
        exact f64Rounds_normal_frac0_case hm_pos hexp_pos hexp_lt hmag_lt_inf hmag_toNat hlsb_f hU_eq hin
      · simp only [hf0, Bool.false_eq_true, ite_false] at hdec'
        have hfp : 1 ≤ frac := by have hne : frac ≠ 0 := (by simpa using hf0); omega
        cases hdec'
        exact f64Rounds_normal_pos_case hm_pos hexp_pos hexp_lt hfp hfracLt hmag_lt_inf
          hmag_toNat hmag_lsb hU_eq hin

/-- For every finite non-zero `f64`, the shortest decimal `(ds, exp) = pureF64DecimalDigits bits`
    rounds ties-to-even back to `bits`. -/
theorem pureF64DecimalDigits_rounds_ties_to_even {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d)) :
    let (ds, exp) := pureF64DecimalDigits bits
    F64RoundsTiesToEven sign (evalDigits 10 ds) (exp - ds.length) bits := by
  have hs := pureF64DecimalDigits_sound hdec
  rcases hdd : pureF64DecimalDigits bits with ⟨ds, exp⟩
  rw [hdd] at hs
  dsimp only at hs ⊢
  rcases hs with ⟨hne, _, hhead, _, _, h324, hin, _⟩
  have hm_pos : 0 < evalDigits 10 ds :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (evalDigits_ge_pow ds hne hhead)
  exact f64RoundsTiesToEven_of_in_interval hdec hm_pos (by omega) hin

/-! ## 4. Non-Integer Interval Exclusion & Scaling Invariance -/

/-- If `bits` is a finite non-zero non-integer `f64`, its closed decoded halfway interval contains
    no integers, so any decimal `evalDigits 10 ds * 10^(exp - ds.length)` inside it has `exp < ds.length`. -/
theorem nonIntF64_exp_lt_length {bits : BitVec 64} {sign : Bool} {d : Decoded}
    {ds : List Nat} {exp : Int}
    (hdec : decodeF64 bits = (sign, .finite d))
    (hnotint : isExactIntF64 bits = false)
    (hne : ds ≠ []) (hhead : 1 ≤ ds.head!)
    (hin : InDecodedInterval d false (evalDigits 10 ds) (exp - ds.length)) :
    exp < (ds.length : Int) := by
  by_cases hlt : exp < (ds.length : Int)
  · exact hlt
  · exfalso
    have hge : exp - (ds.length : Int) ≥ 0 := by omega
    have hm_pos : 1 ≤ evalDigits 10 ds :=
      Nat.le_trans (Nat.one_le_pow _ _ (by omega)) (evalDigits_ge_pow ds hne hhead)
    let K : Nat := evalDigits 10 ds * 10 ^ (exp - (ds.length : Int)).toNat
    have hK_pos : 1 ≤ K := Nat.mul_pos hm_pos (Nat.pow_pos (by omega))
    simp only [InDecodedInterval, hge, ite_true, Nat.mul_one] at hin
    change (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) ≤
      K * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) ∧
      K * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) ≤
      (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) at hin
    unfold decodeF64 at hdec
    unfold isExactIntF64 at hnotint
    generalize hexpF : ((bits >>> 52) &&& 0x7ff#64).toNat = expField at hdec hnotint
    generalize hfracF : (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = frac at hdec hnotint
    have hfracLt : frac < 2 ^ 52 := by
      rw [← hfracF, BitVec.toNat_and]
      have h2 : (bits.toNat &&& (0x000f_ffff_ffff_ffff#64).toNat) ≤ (0x000f_ffff_ffff_ffff#64).toNat :=
        Nat.and_le_right
      have h3 : (0x000f_ffff_ffff_ffff#64).toNat = 2 ^ 52 - 1 := by decide
      omega
    by_cases h7ff : expField == 0x7ff
    · simp only [h7ff, ite_true] at hdec; split at hdec <;> cases hdec
    · simp only [h7ff, Bool.false_eq_true, ite_false] at hdec
      by_cases h0 : expField == 0
      · simp only [h0, ite_true] at hdec
        by_cases hf0 : frac == 0
        · simp [hf0] at hdec
        · simp only [hf0, Bool.false_eq_true, ite_false] at hdec; cases hdec
          have hneg : ¬((-1075 : Int) ≥ 0) := by decide
          have hto : (-(-1075 : Int)).toNat = 1075 := by decide
          simp only [hneg, ite_false, hto, Nat.mul_one] at hin
          have hle : 2 ^ 1075 ≤ K * 2 ^ 1075 := Nat.le_mul_of_pos_left _ hK_pos
          have h53 : frac * 2 + 1 < 2 ^ 1075 :=
            Nat.lt_trans (by omega : frac * 2 + 1 < 2 ^ 53) (Nat.pow_lt_pow_right (by omega) (by omega))
          have hcontra := Nat.le_trans hle hin.2
          exact Nat.not_lt_of_ge hcontra h53
      · simp only [h0, Bool.false_eq_true, ite_false] at hdec
        by_cases hlt1023 : expField < 1023
        · by_cases hf0 : frac == 0
          · simp only [hf0, ite_true] at hdec; cases hdec
            have hneg : ¬((expField : Int) - 1075 - 2 ≥ 0) := by omega
            simp only [hneg, ite_false, Nat.mul_one] at hin
            have hle : 2 ^ (-((expField : Int) - 1075 - 2)).toNat ≤ K * 2 ^ (-((expField : Int) - 1075 - 2)).toNat :=
              Nat.le_mul_of_pos_left _ hK_pos
            have h55 : 2 ^ 55 ≤ 2 ^ (-((expField : Int) - 1075 - 2)).toNat :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hfeq : frac = 0 := by simpa using hf0
            have hhi : (2 ^ 52 + frac) * 4 + 2 < 2 ^ 55 := by rw [hfeq]; decide
            exact Nat.not_lt_of_ge (Nat.le_trans h55 (Nat.le_trans hle hin.2)) hhi
          · simp only [hf0, Bool.false_eq_true, ite_false] at hdec; cases hdec
            have hneg : ¬((expField : Int) - 1075 - 1 ≥ 0) := by omega
            simp only [hneg, ite_false, Nat.mul_one] at hin
            have hle : 2 ^ (-((expField : Int) - 1075 - 1)).toNat ≤ K * 2 ^ (-((expField : Int) - 1075 - 1)).toNat :=
              Nat.le_mul_of_pos_left _ hK_pos
            have h54 : 2 ^ 54 ≤ 2 ^ (-((expField : Int) - 1075 - 1)).toNat :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hhi : (2 ^ 52 + frac) * 2 + 1 < 2 ^ 54 := by omega
            exact Nat.not_lt_of_ge (Nat.le_trans h54 (Nat.le_trans hle hin.2)) hhi
        · simp only [hlt1023, h7ff, decide_false, Bool.or_self, Bool.false_eq_true, ite_false] at hnotint
          by_cases hge1075 : expField ≥ 1075
          · simp [hge1075] at hnotint
          · simp only [hge1075, ite_false] at hnotint
            let s := 1075 - expField
            have hs_ge : 1 ≤ s := by omega
            have hs_le : s ≤ 52 := by omega
            have hrem_ne : frac % 2 ^ s ≠ 0 := by simpa [s] using hnotint
            have hfrac_ne : frac ≠ 0 := by
              intro hf0; subst hf0; simp at hrem_ne
            have hf0_f : (frac == 0) = false := by simpa using hfrac_ne
            simp only [hf0_f, Bool.false_eq_true, ite_false] at hdec; cases hdec
            have hneg : ¬((expField : Int) - 1075 - 1 ≥ 0) := by omega
            have hto : (-((expField : Int) - 1075 - 1)).toNat = s + 1 := by omega
            simp only [hneg, ite_false, hto, Nat.mul_one] at hin
            let M := 2 ^ 52 + frac
            let q := M / 2 ^ s
            let r := M % 2 ^ s
            have h52_split : 2 ^ 52 = 2 ^ (52 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
            have hr_eq : r = frac % 2 ^ s := by
              dsimp only [r, M]; rw [h52_split, Nat.mul_add_mod_self_right]
            have hr_pos : 1 ≤ r := by omega
            have hr_lt : r < 2 ^ s := Nat.mod_lt M (Nat.pow_pos (by omega))
            have hM_eq : M = q * 2 ^ s + r := by
              have := Nat.div_add_mod M (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
            have h2s1 : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
            have hlo_gt : q * 2 ^ (s + 1) < M * 2 - 1 := by
              rw [hM_eq, h2s1, Nat.add_mul, Nat.mul_assoc]; omega
            have hhi_lt : M * 2 + 1 < (q + 1) * 2 ^ (s + 1) := by
              rw [hM_eq, h2s1, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
            have hK_gt : q * 2 ^ (s + 1) < K * 2 ^ (s + 1) := Nat.lt_of_lt_of_le hlo_gt hin.1
            have hK_lt : K * 2 ^ (s + 1) < (q + 1) * 2 ^ (s + 1) := Nat.lt_of_le_of_lt hin.2 hhi_lt
            have hq_lt_K : q < K := Nat.lt_of_mul_lt_mul_right hK_gt
            have hK_lt_q1 : K < q + 1 := Nat.lt_of_mul_lt_mul_right hK_lt
            omega

/-- Scaling invariance of `F64RoundsTiesToEven`: multiplying `m` by `10^k` while subtracting
    `k` from `e10` preserves rounding. -/
theorem f64RoundsTiesToEven_scale10 {neg : Bool} {m : Nat} {e10 : Int} {bits : BitVec 64}
    (k : Nat) (h : F64RoundsTiesToEven neg m e10 bits) :
    F64RoundsTiesToEven neg (m * 10 ^ k) (e10 - k) bits := by
  let num1 := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
  let den1 := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  let num2 := if e10 - (k : Int) ≥ 0 then m * 10 ^ k * 10 ^ (e10 - (k : Int)).toNat else m * 10 ^ k
  let den2 := if e10 - (k : Int) ≥ 0 then 1 else 10 ^ (-(e10 - (k : Int))).toNat
  have hpair1 : (if e10 ≥ 0 then (m * 10 ^ e10.toNat, 1) else (m, 10 ^ (-e10).toNat)) = (num1, den1) := by
    dsimp only [num1, den1]; by_cases h0 : e10 ≥ 0 <;> simp only [h0, ite_true, ite_false]
  have hpair2 : (if e10 - (k : Int) ≥ 0 then (m * 10 ^ k * 10 ^ (e10 - (k : Int)).toNat, 1)
      else (m * 10 ^ k, 10 ^ (-(e10 - (k : Int))).toNat)) = (num2, den2) := by
    dsimp only [num2, den2]; by_cases h0 : e10 - (k : Int) ≥ 0 <;> simp only [h0, ite_true, ite_false]
  unfold F64RoundsTiesToEven at h ⊢
  rw [hpair1] at h
  rw [hpair2]
  dsimp only at h ⊢
  rcases h with ⟨hmsb, hbody⟩
  refine ⟨hmsb, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0; simpa using hbody
  · have hmk_ne : m * 10 ^ k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pow_pos (by omega)))
    simp only [hm0, hmk_ne, ite_false] at hbody ⊢
    have hratio : num2 * den1 = num1 * den2 := by
      dsimp only [num1, den1, num2, den2]
      by_cases h1 : e10 ≥ 0 <;> by_cases h2 : e10 - (k : Int) ≥ 0 <;>
        simp only [h1, h2, ite_true, ite_false, Nat.mul_one]
      · rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      · rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      · omega
      · rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have hden1_pos : 0 < den1 := by
      dsimp [den1]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hden2_pos : 0 < den2 := by
      dsimp [den2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hovf_iff : (num2 ≥ den2 * (2 ^ 54 - 1) * 2 ^ 970) ↔ (num1 ≥ den1 * (2 ^ 54 - 1) * 2 ^ 970) := by
      constructor
      · intro hge
        have h1 := Nat.mul_le_mul_right den1 hge
        rw [hratio] at h1
        have hR : den2 * (2 ^ 54 - 1) * 2 ^ 970 * den1 = (den1 * (2 ^ 54 - 1) * 2 ^ 970) * den2 := by ac_rfl
        rw [hR] at h1
        exact Nat.le_of_mul_le_mul_right h1 hden2_pos
      · intro hge
        have h1 := Nat.mul_le_mul_right den2 hge
        rw [← hratio] at h1
        have hR : den1 * (2 ^ 54 - 1) * 2 ^ 970 * den2 = (den2 * (2 ^ 54 - 1) * 2 ^ 970) * den1 := by ac_rfl
        rw [hR] at h1
        exact Nat.le_of_mul_le_mul_right h1 hden1_pos
    by_cases hovf : num1 ≥ den1 * (2 ^ 54 - 1) * 2 ^ 970
    · have hovf2 : num2 ≥ den2 * (2 ^ 54 - 1) * 2 ^ 970 := hovf_iff.mpr hovf
      simp only [hovf, hovf2, ite_true] at hbody ⊢; exact hbody
    · have hovf2 : ¬(num2 ≥ den2 * (2 ^ 54 - 1) * 2 ^ 970) := fun h => hovf (hovf_iff.mp h)
      simp only [hovf, hovf2, ite_false] at hbody ⊢
      rcases hbody with ⟨hmag_inf, hall⟩
      refine ⟨hmag_inf, fun alt halt_inf => ?_⟩
      have ⟨hle, htie⟩ := hall alt halt_inf
      have hdist_eq : ∀ c : BitVec 64,
          Int.natAbs (Int.ofNat (num2 * 2 ^ 1074) - Int.ofNat (f64SubnormalUnits c * den2)) * den1 =
          Int.natAbs (Int.ofNat (num1 * 2 ^ 1074) - Int.ofNat (f64SubnormalUnits c * den1)) * den2 := by
        intro c
        have hnat : ∀ (a b d : Nat), Int.natAbs (Int.ofNat a - Int.ofNat b) * d =
            Int.natAbs (Int.ofNat (a * d) - Int.ofNat (b * d)) := by
          intro a b d
          by_cases hab : a ≥ b
          · have h1 : a * d ≥ b * d := Nat.mul_le_mul_right d hab
            have h2 : Int.natAbs (Int.ofNat a - Int.ofNat b) = a - b := by simp only [Int.ofNat_eq_natCast]; omega
            have h3 : Int.natAbs (Int.ofNat (a * d) - Int.ofNat (b * d)) = a * d - b * d := by simp only [Int.ofNat_eq_natCast]; omega
            rw [h2, h3, Nat.sub_mul]
          · have h1 : a * d ≤ b * d := Nat.mul_le_mul_right d (by omega)
            have h2 : Int.natAbs (Int.ofNat a - Int.ofNat b) = b - a := by simp only [Int.ofNat_eq_natCast]; omega
            have h3 : Int.natAbs (Int.ofNat (a * d) - Int.ofNat (b * d)) = b * d - a * d := by simp only [Int.ofNat_eq_natCast]; omega
            rw [h2, h3, Nat.sub_mul]
        rw [hnat, hnat]
        have ha : num2 * 2 ^ 1074 * den1 = num1 * 2 ^ 1074 * den2 := by
          calc num2 * 2 ^ 1074 * den1 = num2 * den1 * 2 ^ 1074 := by ac_rfl
            _ = num1 * den2 * 2 ^ 1074 := by rw [hratio]
            _ = num1 * 2 ^ 1074 * den2 := by ac_rfl
        have hb : f64SubnormalUnits c * den2 * den1 = f64SubnormalUnits c * den1 * den2 := by ac_rfl
        rw [ha, hb]
      refine ⟨?_, ?_⟩
      · apply Nat.le_of_mul_le_mul_right _ hden1_pos
        rw [hdist_eq (f64Abs bits), hdist_eq alt]
        exact Nat.mul_le_mul_right den2 hle
      · intro heq hne
        apply htie _ hne
        apply Nat.eq_of_mul_eq_mul_right hden2_pos
        rw [← hdist_eq (f64Abs bits), ← hdist_eq alt, heq]

/-! ## 5. Digit/ASCII List Lemmas & `decodeF64` Classification -/

theorem evalDigits_append_zeros (ds : List Nat) (n : Nat) :
    evalDigits 10 (ds ++ List.replicate n 0) = evalDigits 10 ds * 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrep : List.replicate (n + 1) 0 = List.replicate n 0 ++ [0] := List.replicate_succ'
    rw [hrep, ← List.append_assoc, evalDigits_append_singleton, ih, Nat.add_zero,
        Nat.mul_assoc, ← Nat.pow_succ]

theorem evalDigits_prepend_zeros (n : Nat) (ds : List Nat) :
    evalDigits 10 (List.replicate n 0 ++ ds) = evalDigits 10 ds := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change evalDigits 10 (0 :: (List.replicate n 0 ++ ds)) = evalDigits 10 ds
    unfold evalDigits at ih ⊢
    simpa using ih

theorem digitsToAscii_append (a b : List Nat) :
    digitsToAscii (a ++ b) = digitsToAscii a ++ digitsToAscii b := by
  unfold digitsToAscii; exact List.map_append

theorem digitsToAscii_replicate_zero (n : Nat) :
    digitsToAscii (List.replicate n 0) = List.replicate n (BitVec.ofNat 8 48) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, digitsToAscii, List.map_cons, Nat.add_zero] at ih ⊢
    rw [ih]

theorem digitsToAscii_take (n : Nat) (ds : List Nat) :
    (digitsToAscii ds).take n = digitsToAscii (ds.take n) := by
  unfold digitsToAscii; exact (List.map_take).symm

theorem digitsToAscii_drop (n : Nat) (ds : List Nat) :
    (digitsToAscii ds).drop n = digitsToAscii (ds.drop n) := by
  unfold digitsToAscii; exact (List.map_drop).symm

theorem decodeF64_finite_of_not_special {bits : BitVec 64}
    (h1 : ¬isF64NaN bits = true) (h2 : ¬(f64Abs bits == 0#64) = true)
    (h3 : ¬isF64Inf bits = true) :
    ∃ d : Decoded, decodeF64 bits = (bits.msb, .finite d) := by
  unfold decodeF64
  unfold isF64NaN at h1
  unfold isF64Inf at h3
  generalize hexpF : ((bits >>> 52) &&& 0x7ff#64).toNat = expField at h1 h3 ⊢
  generalize hfracF : (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = frac at h1 h3 ⊢
  have h7ff : (expField == 0x7ff) = false := by
    by_cases he : expField = 0x7ff
    · exfalso
      have hbv1 : ((bits >>> 52) &&& 0x7ff#64) = 0x7ff#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hexpF, he]; decide
      by_cases hf : frac = 0
      · have hbv2 : (bits &&& 0x000f_ffff_ffff_ffff#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [hfracF, hf]; rfl
        simp [hbv1, hbv2] at h3
      · have hbv2 : ((bits &&& 0x000f_ffff_ffff_ffff#64) != 0#64) = true := by
          have hne : (bits &&& 0x000f_ffff_ffff_ffff#64) ≠ 0#64 := fun heq =>
            hf (by rw [← hfracF, heq]; rfl)
          simpa using hne
        simp [hbv1, hbv2] at h1
    · simpa using he
  simp only [h7ff, Bool.false_eq_true, ite_false]
  by_cases h0 : expField == 0
  · simp only [h0, ite_true]
    have hfne : (frac == 0) = false := by
      by_cases hf : frac = 0
      · exfalso
        have ⟨hexp_abs, hfrac_abs⟩ := bits_exp_frac_abs bits
        have hlt63 : (f64Abs bits).toNat < 2 ^ 63 := by rw [f64Abs_toNat]; exact Nat.mod_lt _ (by decide)
        have hdiv11 : (f64Abs bits).toNat / 2 ^ 52 < 2 ^ 11 := by
          have : 2 ^ 63 = 2 ^ 11 * 2 ^ 52 := by decide
          exact Nat.div_lt_of_lt_mul (by omega)
        have hdiv0 : (f64Abs bits).toNat / 2 ^ 52 = 0 := by
          have h1' : ((f64Abs bits >>> 52) &&& 0x7ff#64).toNat = 0 := by
            rw [← hexp_abs, hexpF]; simpa using h0
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1'
          have hm11 : (0x7ff#64).toNat = 2 ^ 11 - 1 := by decide
          rw [hm11, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdiv11] at h1'
          exact h1'
        have hmod0 : (f64Abs bits).toNat % 2 ^ 52 = 0 := by
          have h2' : (f64Abs bits &&& 0x000f_ffff_ffff_ffff#64).toNat = 0 := by
            rw [← hfrac_abs, hfracF, hf]
          rw [BitVec.toNat_and] at h2'
          have hm52 : (0x000f_ffff_ffff_ffff#64).toNat = 2 ^ 52 - 1 := by decide
          rw [hm52, Nat.and_two_pow_sub_one_eq_mod] at h2'
          exact h2'
        have habs0 : f64Abs bits = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          have hdm := Nat.div_add_mod (f64Abs bits).toNat (2 ^ 52)
          rw [hdiv0, hmod0] at hdm
          have h0nat : (0#64).toNat = 0 := rfl
          omega
        simp [habs0] at h2
      · simpa using hf
    simp only [hfne, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl⟩
  · simp only [h0, Bool.false_eq_true, ite_false]
    split <;> exact ⟨_, rfl⟩

/-! ## 6. Output Length Bounds -/

/-- Byte-length bound for `pureDigitsToDecStr` given standard `flt2dec` digit/exponent bounds. -/
theorem pureDigitsToDecStr_length (sign : Bool) {ds : List Nat} {exp : Int}
    (hlen : ds.length ≤ 17) (hexp : exp ≤ 309) (h324 : (ds.length : Int) - exp ≤ 324) :
    (pureDigitsToDecStr sign ds exp).length ≤ 327 := by
  unfold pureDigitsToDecStr
  have hsign : (if sign then ([0x2D#8] : List (BitVec 8)) else []).length ≤ 1 := by
    cases sign <;> decide
  have had : (digitsToAscii ds).length = ds.length := by simp [digitsToAscii]
  by_cases hle0 : exp ≤ 0
  · simp only [hle0, ↓reduceIte, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, had]
    omega
  · simp only [hle0, ↓reduceIte]
    by_cases hlt : exp.toNat < ds.length
    · simp only [hlt, ↓reduceIte, List.length_append, List.length_take, List.length_drop,
        List.length_cons, List.length_nil, had]
      omega
    · simp only [hlt, ↓reduceIte, List.length_append, List.length_replicate, had]
      omega

/-- Every `<f64 as Display>::fmt` output (`pureF64Display bits`) has length at most `327` bytes
    (tight at `-2^(-1074)` = `"-0." ++ 323 zeros ++ "5"`). -/
theorem pureF64Display_length (bits : BitVec 64) : (pureF64Display bits).length ≤ 327 := by
  unfold pureF64Display
  cases hdec : decodeF64 bits with
  | mk sign cat =>
    cases cat with
    | nan => dsimp only; decide
    | infinite => cases sign <;> (dsimp only; decide)
    | zero => cases sign <;> (dsimp only; decide)
    | finite d =>
      have hs := pureF64DecimalDigits_sound hdec
      rcases hdd : pureF64DecimalDigits bits with ⟨ds, exp⟩
      rw [hdd] at hs
      dsimp only at hs ⊢
      rcases hs with ⟨_, _, _, hlen, hexp, h324, _, _⟩
      exact pureDigitsToDecStr_length sign hlen hexp h324

end VerifiedLibraries.RustStd.Pure.Float

end
