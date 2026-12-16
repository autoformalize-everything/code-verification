/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Float64
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecGrisu

/-!
# Pure Rust `flt2dec` Dragon Shortest-Decimal Mirror (`Flt2DecDragon`)

Pure, machine-independent mathematical mirror and soundness proof for:
- `core::num::imp::flt2dec::estimator::estimate_scaling_factor` (`estimateScalingFactor`)
- `core::num::imp::flt2dec::round_up` (`roundUpRev`, `applyRoundUp`)
- `core::num::imp::flt2dec::strategy::dragon::format_shortest` (`dragonShortest`),
  using exact `Nat` arithmetic matching `Big32x40`.

Headline theorem `dragonShortest_sound`: for every decoded finite non-zero `f64`, Dragon
produces a non-empty digit list of base-10 digits `< 10` with leading digit `≥ 1`,
length `≤ 17`, exponent `exp ≤ 309`, `ds.length - exp ≤ 324`, landing in the `Decoded`
halfway rounding interval (strict when `!d.inclusive`, closed when `d.inclusive`), and
`ds.length ≤ exp` for exact integer `f64` values.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd.Pure.Float

/-! ## 1. `estimator`, `round_up`, & `dragon::format_shortest` Mirrors -/

/-- Pure mirror of `core::num::imp::flt2dec::estimator::estimate_scaling_factor`.
    Uses `Int.ediv` (floor division) to match Rust's arithmetic right shift `>> 32` on `i64`. -/
@[expose] def estimateScalingFactor (mant : Nat) (exp : Int) : Int :=
  let nbits : Int := 64 - (leadingZeros64 (mant - 1) : Int)
  Int.ediv ((nbits + exp) * 1292913986) (2 ^ 32 : Int)

/-- Pure mirror of `a.cmp(&b) < rounding` in `dragon::format_shortest`. -/
@[expose] def cmpLtRounding (inclusive : Bool) (a b : Nat) : Bool :=
  if inclusive then decide (a ≤ b) else decide (a < b)

/-- Pure mirror of `core::num::imp::flt2dec::round_up` operating on LSD-first reversed digits. -/
@[expose] def roundUpRev : List Nat → List Nat × Option Nat
  | [] => ([], some 1)
  | [9] => ([1], some 0)
  | 9 :: rest =>
    let (rest', carry) := roundUpRev rest
    (0 :: rest', carry)
  | d :: rest => ((d + 1) :: rest, none)

/-- Apply `round_up` and optional trailing digit + exponent increment in `dragon::format_shortest`. -/
@[expose] def applyRoundUp (rev : List Nat) (k : Int) : List Nat × Int :=
  match roundUpRev rev with
  | (rev', none) => (rev'.reverse, k)
  | (rev', some c) => ((c :: rev').reverse, k + 1)

/-- Digit-generation loop of `dragon::format_shortest`.
    Fuel `20` strictly exceeds the provable maximum of `17` digits. -/
@[expose] def dragonLoop (inclusive : Bool) (scale : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List Nat × Nat × Bool × Bool
  | 0, mant, _, _, rev => (rev, mant, false, false)
  | fuel + 1, mant, minus, plus, rev =>
    let digit := mant / scale
    let mant' := mant % scale
    let rev' := digit :: rev
    let down := cmpLtRounding inclusive mant' minus
    let up := cmpLtRounding inclusive scale (mant' + plus)
    if down || up then
      (rev', mant', down, up)
    else
      dragonLoop inclusive scale fuel (mant' * 10) (minus * 10) (plus * 10) rev'

/-- Pure mirror of `core::num::imp::flt2dec::strategy::dragon::format_shortest`. -/
@[expose] def dragonShortest (d : Decoded) : List Nat × Int :=
  let k0 := estimateScalingFactor (d.mant + d.plus) d.exp
  let mant0 := if d.exp ≥ 0 then d.mant * 2 ^ d.exp.toNat else d.mant
  let minus0 := if d.exp ≥ 0 then d.minus * 2 ^ d.exp.toNat else d.minus
  let plus0 := if d.exp ≥ 0 then d.plus * 2 ^ d.exp.toNat else d.plus
  let scale0 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  let mant1 := if k0 ≥ 0 then mant0 else mant0 * 10 ^ (-k0).toNat
  let minus1 := if k0 ≥ 0 then minus0 else minus0 * 10 ^ (-k0).toNat
  let plus1 := if k0 ≥ 0 then plus0 else plus0 * 10 ^ (-k0).toNat
  let scale1 := if k0 ≥ 0 then scale0 * 10 ^ k0.toNat else scale0
  let (k, mant2, minus2, plus2) :=
    if cmpLtRounding d.inclusive scale1 (mant1 + plus1) then
      (k0 + 1, mant1, minus1, plus1)
    else
      (k0, mant1 * 10, minus1 * 10, plus1 * 10)
  let (rev, mantFinal, down, up) := dragonLoop d.inclusive scale1 20 mant2 minus2 plus2 []
  if up && (!down || mantFinal * 2 ≥ scale1) then
    applyRoundUp rev k
  else
    (rev.reverse, k)

/-! ## 2. `estimateScalingFactor` Algebraic Bounds -/

private theorem pow10_205_lt_pow2_681 : 10 ^ 205 < 2 ^ 681 := by decide

private theorem pow2_le_pow10_of_linear {s p : Int}
    (hpos : s ≥ 0 → 146 * s ≤ 485 * p) (hneg : s < 0 → 205 * s ≤ 681 * p) :
    (if s ≥ 0 then 2 ^ s.toNat else 1) * (if p ≥ 0 then 1 else 10 ^ (-p).toNat) ≤
    (if p ≥ 0 then 10 ^ p.toNat else 1) * (if s ≥ 0 then 1 else 2 ^ (-s).toNat) := by
  have hbase1 : 2 ^ 485 ≤ 10 ^ 146 := Nat.le_of_lt pow2_485_lt_pow10_146
  have hbase2 : 10 ^ 205 ≤ 2 ^ 681 := Nat.le_of_lt pow10_205_lt_pow2_681
  by_cases hs : s ≥ 0 <;> by_cases hp : p ≥ 0
  · have hlin := hpos hs
    simp only [hs, hp, ite_true, Nat.mul_one]
    suffices hpow : (2 ^ s.toNat) ^ 485 ≤ (10 ^ p.toNat) ^ 485 by
      by_cases hle : 2 ^ s.toNat ≤ 10 ^ p.toNat
      · exact hle
      · exfalso
        exact Nat.not_lt_of_ge hpow (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hle) (by omega))
    calc (2 ^ s.toNat) ^ 485 = (2 ^ 485) ^ s.toNat := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (10 ^ 146) ^ s.toNat := Nat.pow_le_pow_left hbase1 _
      _ = 10 ^ (146 * s.toNat) := by rw [← Nat.pow_mul]
      _ ≤ 10 ^ (p.toNat * 485) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (10 ^ p.toNat) ^ 485 := by rw [← Nat.pow_mul]
  · exfalso; have := hpos hs; omega
  · simp only [hs, hp, ite_true, ite_false, Nat.mul_one]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  · have hlin := hneg (by omega)
    simp only [hs, hp, ite_false, Nat.one_mul]
    suffices hpow : (10 ^ (-p).toNat) ^ 681 ≤ (2 ^ (-s).toNat) ^ 681 by
      by_cases hle : 10 ^ (-p).toNat ≤ 2 ^ (-s).toNat
      · exact hle
      · exfalso
        exact Nat.not_lt_of_ge hpow (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hle) (by omega))
    calc (10 ^ (-p).toNat) ^ 681 = 10 ^ ((-p).toNat * 681) := by rw [← Nat.pow_mul]
      _ ≤ 10 ^ (205 * (-s).toNat) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (10 ^ 205) ^ (-s).toNat := by rw [← Nat.pow_mul]
      _ ≤ (2 ^ 681) ^ (-s).toNat := Nat.pow_le_pow_left hbase2 _
      _ = (2 ^ (-s).toNat) ^ 681 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

private theorem pow10_le_pow2_of_linear {p s : Int}
    (hpos : s ≥ 0 → 681 * p ≤ 205 * s) (hneg : s < 0 → 485 * p ≤ 146 * s) :
    (if p ≥ 0 then 10 ^ p.toNat else 1) * (if s ≥ 0 then 1 else 2 ^ (-s).toNat) ≤
    (if s ≥ 0 then 2 ^ s.toNat else 1) * (if p ≥ 0 then 1 else 10 ^ (-p).toNat) := by
  have hbase1 : 2 ^ 485 ≤ 10 ^ 146 := Nat.le_of_lt pow2_485_lt_pow10_146
  have hbase2 : 10 ^ 205 ≤ 2 ^ 681 := Nat.le_of_lt pow10_205_lt_pow2_681
  by_cases hp : p ≥ 0 <;> by_cases hs : s ≥ 0
  · have hlin := hpos hs
    simp only [hp, hs, ite_true, Nat.mul_one]
    suffices hpow : (10 ^ p.toNat) ^ 681 ≤ (2 ^ s.toNat) ^ 681 by
      by_cases hle : 10 ^ p.toNat ≤ 2 ^ s.toNat
      · exact hle
      · exfalso
        exact Nat.not_lt_of_ge hpow (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hle) (by omega))
    calc (10 ^ p.toNat) ^ 681 = 10 ^ (p.toNat * 681) := by rw [← Nat.pow_mul]
      _ ≤ 10 ^ (205 * s.toNat) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (10 ^ 205) ^ s.toNat := by rw [← Nat.pow_mul]
      _ ≤ (2 ^ 681) ^ s.toNat := Nat.pow_le_pow_left hbase2 _
      _ = (2 ^ s.toNat) ^ 681 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  · exfalso; have := hneg (by omega); omega
  · simp only [hp, hs, ite_true, ite_false, Nat.mul_one]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  · have hlin := hneg (by omega)
    simp only [hp, hs, ite_false, Nat.one_mul]
    suffices hpow : (2 ^ (-s).toNat) ^ 485 ≤ (10 ^ (-p).toNat) ^ 485 by
      by_cases hle : 2 ^ (-s).toNat ≤ 10 ^ (-p).toNat
      · exact hle
      · exfalso
        exact Nat.not_lt_of_ge hpow (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hle) (by omega))
    calc (2 ^ (-s).toNat) ^ 485 = (2 ^ 485) ^ (-s).toNat := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (10 ^ 146) ^ (-s).toNat := Nat.pow_le_pow_left hbase1 _
      _ = 10 ^ (146 * (-s).toNat) := by rw [← Nat.pow_mul]
      _ ≤ 10 ^ ((-p).toNat * 485) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (10 ^ (-p).toNat) ^ 485 := by rw [← Nat.pow_mul]

private theorem leadingZeros64_go_bounds (n : Nat) :
    ∀ (k acc : Nat), n < 2 ^ k → 0 < n →
      let lz := leadingZeros64.go n k acc
      acc ≤ lz ∧ lz < acc + k ∧
      2 ^ (acc + k - 1 - lz) ≤ n ∧ n < 2 ^ (acc + k - lz) := by
  intro k
  induction k with
  | zero => intro acc hlt hpos; simp at hlt; omega
  | succ k ih =>
    intro acc hlt hpos
    simp only [leadingZeros64.go]
    by_cases hge : n ≥ 2 ^ k
    · simp only [hge, ite_true]
      refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩
      · have : acc + (k + 1) - 1 - acc = k := by omega
        rw [this]; exact hge
      · have : acc + (k + 1) - acc = k + 1 := by omega
        rw [this]; exact hlt
    · simp only [hge, ite_false]
      have h := ih (acc + 1) (by omega) hpos
      have heq : acc + 1 + k = acc + (k + 1) := by omega
      rw [heq] at h
      exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

private def checkAllRange (fuel lo hi : Nat) (p : Nat → Bool) : Bool :=
  if hi ≤ lo then true
  else if lo + 1 == hi then p lo
  else match fuel with
  | 0 => false
  | f + 1 =>
    let mid := (lo + hi) / 2
    checkAllRange f lo mid p && checkAllRange f mid hi p

private theorem checkAllRange_spec (p : Nat → Bool) :
    ∀ (fuel lo hi : Nat), checkAllRange fuel lo hi p = true →
      ∀ i, lo ≤ i → i < hi → p i = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h i hlo hhi
    unfold checkAllRange at h
    have hnot : ¬(hi ≤ lo) := by omega
    simp only [hnot, ite_false] at h
    by_cases h1 : (lo + 1 == hi) = true
    · simp only [h1, ite_true] at h
      have hieq : i = lo := by
        have : lo + 1 = hi := by simpa using h1
        omega
      rw [hieq]; exact h
    · simp [h1] at h
  | succ f ih =>
    intro lo hi h i hlo hhi
    unfold checkAllRange at h
    have hnot : ¬(hi ≤ lo) := by omega
    simp only [hnot, ite_false] at h
    by_cases h1 : (lo + 1 == hi) = true
    · simp only [h1, ite_true] at h
      have hieq : i = lo := by
        have : lo + 1 = hi := by simpa using h1
        omega
      rw [hieq]; exact h
    · simp only [h1, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      by_cases hlt : i < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) h.1 i hlo hlt
      · exact ih ((lo + hi) / 2) hi h.2 i (by omega) hhi

private def estNatPred (n : Nat) : Bool :=
  let q := (n * 1292913986) / 4294967296
  decide (146 * n ≤ 485 * (q + 1)) &&
  decide (681 * q ≤ 205 * n) &&
  decide (n = 0 ∨ 4294967296 * q < n * 1292913986)

private theorem estNatPred_all : checkAllRange 11 0 1075 estNatPred = true := by decide

private theorem estLinear_bounds (s : Int) (hlo : -1074 ≤ s) (hhi : s ≤ 1025) :
    let k0 : Int := Int.ediv (s * 1292913986) (2 ^ 32 : Int);
    -324 ≤ k0 ∧ k0 ≤ 308 ∧
    (s ≥ 0 → 146 * s ≤ 485 * (k0 + 1)) ∧
    (s < 0 → 205 * s ≤ 681 * (k0 + 1)) ∧
    (s - 1 ≥ 0 → 681 * (k0 - 1) ≤ 205 * (s - 1)) ∧
    (s - 1 < 0 → 485 * (k0 - 1) ≤ 146 * (s - 1)) := by
  let k0 : Int := Int.ediv (s * 1292913986) (2 ^ 32 : Int)
  have hmod_lo : 0 ≤ Int.emod (s * 1292913986) (2 ^ 32 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hmod_hi : Int.emod (s * 1292913986) (2 ^ 32 : Int) < (2 ^ 32 : Int) :=
    Int.emod_lt_of_pos _ (by decide)
  have hdiv_eq : (2 ^ 32 : Int) * k0 + Int.emod (s * 1292913986) (2 ^ 32 : Int) = s * 1292913986 :=
    Int.mul_ediv_add_emod _ _
  refine ⟨by omega, by omega, ?_, ?_, fun _ => by omega, fun _ => by omega⟩
  · intro hs
    let n : Nat := s.toNat
    let q : Nat := (n * 1292913986) / 4294967296
    have hp := checkAllRange_spec estNatPred 11 0 1075 estNatPred_all n (by omega) (by omega)
    unfold estNatPred at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    change (146 * n ≤ 485 * (q + 1) ∧ 681 * q ≤ 205 * n) ∧ _ at hp
    have hq_def : 4294967296 * q + (n * 1292913986) % 4294967296 = n * 1292913986 :=
      Nat.div_add_mod _ _
    have hq_mod : (n * 1292913986) % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
    have hk0_eq : k0 = (q : Int) := by omega
    omega
  · intro hs
    let n : Nat := (-s).toNat
    let q : Nat := (n * 1292913986) / 4294967296
    have hn_pos : 1 ≤ n := by omega
    have hn_lt : n < 1075 := by omega
    have hp := checkAllRange_spec estNatPred 11 0 1075 estNatPred_all n (by omega) hn_lt
    unfold estNatPred at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    change (146 * n ≤ 485 * (q + 1) ∧ 681 * q ≤ 205 * n) ∧ (n = 0 ∨ 4294967296 * q < n * 1292913986) at hp
    rcases hp with ⟨⟨_, h681⟩, hstrict⟩
    have hstrict' : 4294967296 * q < n * 1292913986 := by
      rcases hstrict with h0 | hlt
      · omega
      · exact hlt
    have hq_def : 4294967296 * q + (n * 1292913986) % 4294967296 = n * 1292913986 :=
      Nat.div_add_mod _ _
    have hq_mod : (n * 1292913986) % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
    have hk0_eq : k0 = -((q : Int) + 1) := by omega
    omega

/-- `estimateScalingFactor` yields `k0` with `10^(k0 - 1) < high < 10^(k0 + 1)` whenever
    `high = d.mant + d.plus` is not a power of 2 (`3 ≤ high ≤ 2^54 + 2`, `-1076 ≤ exp ≤ 970`). -/
private theorem estimateScalingFactor_bounds {high : Nat} {exp : Int}
    (hge3 : 3 ≤ high) (hle : high ≤ 2 ^ 54 + 2)
    (hnotpow2 : ∀ m : Nat, high ≠ 2 ^ m)
    (hexp_lo : -1076 ≤ exp) (hexp_hi : exp ≤ 970) :
    let k0 := estimateScalingFactor high exp;
    let lhs2 := if exp ≥ 0 then 2 ^ exp.toNat else 1;
    let rhs2 := if exp ≥ 0 then 1 else 2 ^ (-exp).toNat;
    let P0 := if k0 ≥ 0 then 10 ^ k0.toNat else 1;
    let Q0 := if k0 ≥ 0 then 1 else 10 ^ (-k0).toNat;
    -324 ≤ k0 ∧ k0 ≤ 308 ∧
    rhs2 * P0 < high * lhs2 * Q0 * 10 ∧
    high * lhs2 * Q0 < rhs2 * P0 * 10 := by
  dsimp only [estimateScalingFactor, leadingZeros64]
  have hlz := leadingZeros64_go_bounds (high - 1) 64 0 (by omega) (by omega)
  dsimp only at hlz
  generalize hlz_eq : leadingZeros64.go (high - 1) 64 0 = lz at hlz ⊢
  have hlz_lt : lz < 64 := hlz.2.1
  let nbits : Nat := 64 - lz
  have hnbits_ge : 2 ≤ nbits := by
    by_cases hok : 2 ≤ nbits
    · exact hok
    · exfalso
      have h1 : 0 + 64 - lz ≤ 1 := by omega
      have h2 := hlz.2.2.2
      have h4 : 2 ^ (0 + 64 - lz) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) h1
      omega
  have hnbits_le : nbits ≤ 55 := by
    by_cases hok : nbits ≤ 55
    · exact hok
    · exfalso
      have h1 : 55 ≤ 0 + 64 - 1 - lz := by omega
      have h2 : 2 ^ 55 ≤ 2 ^ (0 + 64 - 1 - lz) := Nat.pow_le_pow_right (by omega) h1
      have h3 := hlz.2.2.1
      omega
  have hhi_gt : 2 ^ (nbits - 1) < high := by
    have h1 : 0 + 64 - 1 - lz = nbits - 1 := by omega
    have h2 : 2 ^ (0 + 64 - 1 - lz) ≤ high - 1 := hlz.2.2.1
    rw [h1] at h2; omega
  have hhi_lt : high < 2 ^ nbits := by
    have h1 : 0 + 64 - lz = nbits := by omega
    have h2 : high - 1 < 2 ^ (0 + 64 - lz) := hlz.2.2.2
    rw [h1] at h2
    have hle2 : high ≤ 2 ^ nbits := by omega
    have hne : high ≠ 2 ^ nbits := hnotpow2 nbits
    omega
  let s : Int := (nbits : Int) + exp
  have hs_lo : -1074 ≤ s := by omega
  have hs_hi : s ≤ 1025 := by omega
  have hnbits_int : (64 : Int) - (lz : Int) = (nbits : Int) := by omega
  rw [hnbits_int]
  let k0 : Int := Int.ediv (s * 1292913986) (2 ^ 32 : Int)
  change -324 ≤ k0 ∧ k0 ≤ 308 ∧ _ ∧ _
  have ⟨hk0_lo, hk0_hi, hhi_pos, hhi_neg, hlo_pos, hlo_neg⟩ := estLinear_bounds s hs_lo hs_hi
  have hpow_lo := pow10_le_pow2_of_linear (p := k0 - 1) (s := s - 1) hlo_pos hlo_neg
  have hpow_hi := pow2_le_pow10_of_linear (s := s) (p := k0 + 1) hhi_pos hhi_neg
  refine ⟨hk0_lo, hk0_hi, ?_, ?_⟩
  · let lhs2 := if exp ≥ 0 then 2 ^ exp.toNat else 1
    let rhs2 := if exp ≥ 0 then 1 else 2 ^ (-exp).toNat
    let P0 := if k0 ≥ 0 then 10 ^ k0.toNat else 1
    let Q0 := if k0 ≥ 0 then 1 else 10 ^ (-k0).toNat
    let Ls1 := if s - 1 ≥ 0 then 2 ^ (s - 1).toNat else 1
    let Rs1 := if s - 1 ≥ 0 then 1 else 2 ^ (-(s - 1)).toNat
    let Pk1 := if k0 - 1 ≥ 0 then 10 ^ (k0 - 1).toNat else 1
    let Qk1 := if k0 - 1 ≥ 0 then 1 else 10 ^ (-(k0 - 1)).toNat
    have h2eq : Ls1 * rhs2 = 2 ^ (nbits - 1) * lhs2 * Rs1 := by
      dsimp only [Ls1, Rs1, lhs2, rhs2]
      by_cases h1 : s - 1 ≥ 0 <;> by_cases h2 : exp ≥ 0 <;>
        simp only [h1, h2, ite_true, ite_false, Nat.mul_one, Nat.one_mul] <;>
        repeat rw [← Nat.pow_add]
      · congr 1; omega
      · congr 1; omega
      · omega
      · congr 1; omega
    have h10eq : P0 * Qk1 = Pk1 * Q0 * 10 := by
      dsimp only [P0, Q0, Pk1, Qk1]
      by_cases h1 : k0 ≥ 0 <;> by_cases h2 : k0 - 1 ≥ 0 <;>
        simp only [h1, h2, ite_true, ite_false, Nat.mul_one, Nat.one_mul]
      · rw [← Nat.pow_succ]; congr 1; omega
      · have hk00 : k0 = 0 := by omega
        rw [hk00]; decide
      · omega
      · rw [← Nat.pow_succ]; congr 1; omega
    have hRs1_pos : 0 < Rs1 := by dsimp [Rs1]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hQk1_pos : 0 < Qk1 := by dsimp [Qk1]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hQ0_pos : 0 < Q0 := by dsimp [Q0]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hlhs2_pos : 0 < lhs2 := by dsimp [lhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hrhs2_pos : 0 < rhs2 := by dsimp [rhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hlt_s : Ls1 * rhs2 < high * lhs2 * Rs1 := by
      rw [h2eq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hhi_gt hlhs2_pos) hRs1_pos
    have hstep1 : Pk1 * Rs1 * rhs2 ≤ Ls1 * Qk1 * rhs2 := Nat.mul_le_mul_right rhs2 hpow_lo
    have hstep2 : Ls1 * rhs2 * Qk1 < high * lhs2 * Rs1 * Qk1 := Nat.mul_lt_mul_of_pos_right hlt_s hQk1_pos
    have hcomb : Pk1 * rhs2 * Rs1 < high * lhs2 * Qk1 * Rs1 := by
      have ha : Pk1 * Rs1 * rhs2 = Pk1 * rhs2 * Rs1 := by ac_rfl
      have hb : Ls1 * Qk1 * rhs2 = Ls1 * rhs2 * Qk1 := by ac_rfl
      have hc : high * lhs2 * Rs1 * Qk1 = high * lhs2 * Qk1 * Rs1 := by ac_rfl
      rw [ha, hb] at hstep1; rw [hc] at hstep2
      exact Nat.lt_of_le_of_lt hstep1 hstep2
    have hcancel1 : Pk1 * rhs2 < high * lhs2 * Qk1 := Nat.lt_of_mul_lt_mul_right hcomb
    have hmul10 : Pk1 * rhs2 * (Q0 * 10) < high * lhs2 * Qk1 * (Q0 * 10) :=
      Nat.mul_lt_mul_of_pos_right hcancel1 (Nat.mul_pos hQ0_pos (by omega))
    have hL : Pk1 * rhs2 * (Q0 * 10) = rhs2 * P0 * Qk1 := by
      calc Pk1 * rhs2 * (Q0 * 10) = rhs2 * (Pk1 * Q0 * 10) := by ac_rfl
        _ = rhs2 * (P0 * Qk1) := by rw [← h10eq]
        _ = rhs2 * P0 * Qk1 := by ac_rfl
    have hR : high * lhs2 * Qk1 * (Q0 * 10) = high * lhs2 * Q0 * 10 * Qk1 := by ac_rfl
    rw [hL, hR] at hmul10
    exact Nat.lt_of_mul_lt_mul_right hmul10
  · let lhs2 := if exp ≥ 0 then 2 ^ exp.toNat else 1
    let rhs2 := if exp ≥ 0 then 1 else 2 ^ (-exp).toNat
    let P0 := if k0 ≥ 0 then 10 ^ k0.toNat else 1
    let Q0 := if k0 ≥ 0 then 1 else 10 ^ (-k0).toNat
    let Ls := if s ≥ 0 then 2 ^ s.toNat else 1
    let Rs := if s ≥ 0 then 1 else 2 ^ (-s).toNat
    let Pk1 := if k0 + 1 ≥ 0 then 10 ^ (k0 + 1).toNat else 1
    let Qk1 := if k0 + 1 ≥ 0 then 1 else 10 ^ (-(k0 + 1)).toNat
    have h2eq : Ls * rhs2 = 2 ^ nbits * lhs2 * Rs := by
      dsimp only [Ls, Rs, lhs2, rhs2]
      by_cases h1 : s ≥ 0 <;> by_cases h2 : exp ≥ 0 <;>
        simp only [h1, h2, ite_true, ite_false, Nat.mul_one, Nat.one_mul] <;>
        repeat rw [← Nat.pow_add]
      · congr 1; omega
      · congr 1; omega
      · omega
      · congr 1; omega
    have h10eq : P0 * 10 * Qk1 = Pk1 * Q0 := by
      dsimp only [P0, Q0, Pk1, Qk1]
      by_cases h1 : k0 ≥ 0 <;> by_cases h2 : k0 + 1 ≥ 0 <;>
        simp only [h1, h2, ite_true, ite_false, Nat.mul_one, Nat.one_mul]
      · rw [← Nat.pow_succ]; congr 1; omega
      · omega
      · have hk0m : k0 = -1 := by omega
        rw [hk0m]; decide
      · rw [← Nat.pow_succ']; congr 1; omega
    have hRs_pos : 0 < Rs := by dsimp [Rs]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hQk1_pos : 0 < Qk1 := by dsimp [Qk1]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hQ0_pos : 0 < Q0 := by dsimp [Q0]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hlhs2_pos : 0 < lhs2 := by dsimp [lhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hrhs2_pos : 0 < rhs2 := by dsimp [rhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have hlt_s : high * lhs2 * Rs < Ls * rhs2 := by
      rw [h2eq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hhi_lt hlhs2_pos) hRs_pos
    have hstep1 : high * lhs2 * Rs * Qk1 < Ls * rhs2 * Qk1 := Nat.mul_lt_mul_of_pos_right hlt_s hQk1_pos
    have hstep2 : Ls * Qk1 * rhs2 ≤ Pk1 * Rs * rhs2 := Nat.mul_le_mul_right rhs2 hpow_hi
    have hcomb : high * lhs2 * Qk1 * Rs < Pk1 * rhs2 * Rs := by
      have ha : high * lhs2 * Rs * Qk1 = high * lhs2 * Qk1 * Rs := by ac_rfl
      have hb : Ls * rhs2 * Qk1 = Ls * Qk1 * rhs2 := by ac_rfl
      have hc : Pk1 * Rs * rhs2 = Pk1 * rhs2 * Rs := by ac_rfl
      rw [ha, hb] at hstep1; rw [hc] at hstep2
      exact Nat.lt_of_lt_of_le hstep1 hstep2
    have hcancel1 : high * lhs2 * Qk1 < Pk1 * rhs2 := Nat.lt_of_mul_lt_mul_right hcomb
    have hmulQ0 : high * lhs2 * Qk1 * Q0 < Pk1 * rhs2 * Q0 := Nat.mul_lt_mul_of_pos_right hcancel1 hQ0_pos
    have hL : high * lhs2 * Qk1 * Q0 = high * lhs2 * Q0 * Qk1 := by ac_rfl
    have hR : Pk1 * rhs2 * Q0 = rhs2 * P0 * 10 * Qk1 := by
      calc Pk1 * rhs2 * Q0 = rhs2 * (Pk1 * Q0) := by ac_rfl
        _ = rhs2 * (P0 * 10 * Qk1) := by rw [← h10eq]
        _ = rhs2 * P0 * 10 * Qk1 := by ac_rfl
    rw [hL, hR] at hmulQ0
    exact Nat.lt_of_mul_lt_mul_right hmulQ0

/-! ## 3. `roundUpRev` & `dragonLoop` Invariants -/

private theorem roundUpRev_spec :
    ∀ (rev : List Nat), rev ≠ [] → (∀ c ∈ rev, c < 10) →
      let (rev', carry) := roundUpRev rev
      rev'.length = rev.length ∧
      (∀ c ∈ rev', c < 10) ∧
      match carry with
      | none =>
        evalDigits 10 rev'.reverse = evalDigits 10 rev.reverse + 1 ∧
        (rev.length = 1 ∨ 1 ≤ rev.getLast! → 1 ≤ rev'.getLast!)
      | some c =>
        c = 0 ∧
        evalDigits 10 rev.reverse + 1 = 10 ^ rev.length ∧
        evalDigits 10 (c :: rev').reverse = 10 ^ rev.length ∧
        1 ≤ rev'.getLast! := by
  intro rev
  induction rev with
  | nil => intro hne; exact absurd rfl hne
  | cons d rest ih =>
    intro _ hdigs
    have hd_lt : d < 10 := hdigs d (by simp)
    have hrest_digs : ∀ c ∈ rest, c < 10 := fun c hc => hdigs c (by simp [hc])
    cases rest with
    | nil =>
      match d, hd_lt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
        simp [roundUpRev, evalDigits]
    | cons r rs =>
      have hne_rest : r :: rs ≠ [] := by simp
      have hrec := ih hne_rest hrest_digs
      by_cases hd9 : d = 9
      · subst hd9
        simp only [roundUpRev]
        generalize hcall : roundUpRev (r :: rs) = p at hrec ⊢
        rcases p with ⟨rest', carry⟩
        dsimp only at hrec ⊢
        rcases hrec with ⟨hlen, hdig', hmatch⟩
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hm
          · omega
          · exact hdig' c hm
        · cases carry with
          | none =>
            rcases hmatch with ⟨hev, hhd⟩
            refine ⟨?_, ?_⟩
            · rw [List.reverse_cons, evalDigits_append_singleton,
                  List.reverse_cons, evalDigits_append_singleton, hev]
              omega
            · intro hcond
              have hrest_ne : rest' ≠ [] := by
                cases rest' with
                | nil => simp at hlen
                | cons _ _ => simp
              have hgl_eq : (0 :: rest').getLast! = rest'.getLast! := by
                cases rest' with
                | nil => exact absurd rfl hrest_ne
                | cons _ _ => rfl
              rw [hgl_eq]
              apply hhd
              right
              rcases hcond with h1 | h2
              · simp at h1
              · exact h2
          | some c =>
            rcases hmatch with ⟨rfl, h9s, hpow, hgl⟩
            refine ⟨rfl, ?_, ?_, ?_⟩
            · rw [List.reverse_cons, evalDigits_append_singleton, List.length_cons, Nat.pow_succ]
              omega
            · rw [List.reverse_cons, evalDigits_append_singleton,
                  List.reverse_cons, evalDigits_append_singleton, List.length_cons, Nat.pow_succ]
              have hpow' : evalDigits 10 (0 :: rest').reverse = 10 ^ (r :: rs).length := hpow
              rw [List.reverse_cons, evalDigits_append_singleton] at hpow'
              omega
            · cases rest' with
              | nil => simp at hlen
              | cons _ _ => exact hgl
      · have hmatch_def : roundUpRev (d :: r :: rs) = ((d + 1) :: r :: rs, none) := by
          match d, hd_lt, hd9 with
          | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _
          | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => rfl
          | 9, _, h => exact absurd rfl h
        rw [hmatch_def]
        dsimp only
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hm
          · omega
          · exact hrest_digs c (List.mem_cons.mpr hm)
        · rw [List.reverse_cons (a := d + 1), evalDigits_append_singleton,
              List.reverse_cons (a := d), evalDigits_append_singleton]
          omega
        · intro hcond
          rcases hcond with h1 | h2
          · simp at h1
          · exact h2

private theorem cmpLtRounding_true_iff (inc : Bool) (a b : Nat) :
    cmpLtRounding inc a b = true ↔ (if inc then a ≤ b else a < b) := by
  cases inc <;> simp [cmpLtRounding]

private theorem cmpLtRounding_false_iff (inc : Bool) (a b : Nat) :
    cmpLtRounding inc a b = false ↔ (if inc then b < a else b ≤ a) := by
  cases inc <;> simp [cmpLtRounding] <;> omega

private theorem cmpLtRounding_mul_right {inc : Bool} {a b c : Nat} (hc : 0 < c) :
    cmpLtRounding inc (a * c) (b * c) = cmpLtRounding inc a b := by
  cases inc <;> simp only [cmpLtRounding]
  · by_cases h : a < b
    · have h2 : a * c < b * c := Nat.mul_lt_mul_of_pos_right h hc
      simp [h, h2]
    · have h2 : ¬(a * c < b * c) := fun hm => h (Nat.lt_of_mul_lt_mul_right hm)
      simp [h, h2]
  · by_cases h : a ≤ b
    · have h2 : a * c ≤ b * c := Nat.mul_le_mul_right c h
      simp [h, h2]
    · have h2 : ¬(a * c ≤ b * c) := fun hm => h (Nat.le_of_mul_le_mul_right hm hc)
      simp [h, h2]

private theorem dragonLoop_spec (inclusive : Bool) (scale : Nat) (hscale_pos : 0 < scale) :
    ∀ (fuel mant minus plus : Nat) (rev : List Nat),
      1 ≤ fuel →
      mant < 10 * scale →
      0 < minus →
      0 < plus →
      (∀ c ∈ rev, c < 10) →
      (rev ≠ [] → 1 ≤ rev.getLast!) →
      (rev = [] → cmpLtRounding inclusive scale (mant + plus) = true ∧ minus < mant) →
      (minus + plus) * 10 ^ (fuel - 1) > scale →
      let (revOut, mantFinal, down, up) := dragonLoop inclusive scale fuel mant minus plus rev
      let t := revOut.length - rev.length
      1 ≤ t ∧
      revOut.length = rev.length + t ∧
      revOut ≠ [] ∧
      (∀ c ∈ revOut, c < 10) ∧
      (revOut.length = 1 ∨ 1 ≤ revOut.getLast!) ∧
      (revOut.length = 1 → revOut.getLast! = 0 → down = false ∧ up = true) ∧
      mantFinal < scale ∧
      (down = true ∨ up = true) ∧
      down = cmpLtRounding inclusive mantFinal (minus * 10 ^ (t - 1)) ∧
      up = cmpLtRounding inclusive scale (mantFinal + plus * 10 ^ (t - 1)) ∧
      evalDigits 10 revOut.reverse * scale + mantFinal =
        (evalDigits 10 rev.reverse * 10 * scale + mant) * 10 ^ (t - 1) ∧
      (2 ≤ t → (minus + plus) * 10 ^ (t - 2) ≤ scale) ∧
      (∀ j : Nat, (∃ Q : Nat, (evalDigits 10 rev.reverse * 10 * scale + mant) * 10 ^ j = Q * scale) →
        t ≤ j + 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h1; omega
  | succ fuel ih =>
    intro mant minus plus rev _ hmant_lt hminus_pos hplus_pos hdigs hlast hempty hfuel
    let digit := mant / scale
    let mant' := mant % scale
    let rev' := digit :: rev
    let down := cmpLtRounding inclusive mant' minus
    let up := cmpLtRounding inclusive scale (mant' + plus)
    have hdigit_lt : digit < 10 := Nat.div_lt_of_lt_mul (by omega)
    have hmant'_lt : mant' < scale := Nat.mod_lt mant hscale_pos
    have hdivmod : digit * scale + mant' = mant := by
      have := Nat.div_add_mod mant scale
      rw [Nat.mul_comm] at this
      exact this
    have hdigs' : ∀ c ∈ rev', c < 10 := by
      intro c hc
      simp only [rev', List.mem_cons] at hc
      rcases hc with rfl | hm
      · exact hdigit_lt
      · exact hdigs c hm
    have heval' : evalDigits 10 rev'.reverse * scale + mant' =
        evalDigits 10 rev.reverse * 10 * scale + mant := by
      change evalDigits 10 (digit :: rev).reverse * scale + mant' = _
      rw [List.reverse_cons, evalDigits_append_singleton, Nat.add_mul, Nat.mul_assoc,
          Nat.add_assoc, hdivmod]
    by_cases hstop : (down || up) = true
    · have hstop_eq : dragonLoop inclusive scale (fuel + 1) mant minus plus rev = (rev', mant', down, up) := by
        dsimp only [dragonLoop]
        exact ite_eq_left_iff.mpr fun h => absurd hstop h
      rw [hstop_eq]
      dsimp only
      have hlen_eq : rev'.length = rev.length + 1 := by simp [rev']
      have ht_eq : rev'.length - rev.length = 1 := by omega
      have hdu : down = true ∨ up = true := by
        cases h1 : down <;> cases h2 : up <;> simp [h1, h2] at hstop ⊢
      refine ⟨by omega, by omega, by simp [rev'], hdigs', ?_, ?_, hmant'_lt, hdu, ?_, ?_, ?_, ?_, ?_⟩
      · cases rev with
        | nil => left; simp [rev']
        | cons r rs =>
          right
          have hgl : (digit :: r :: rs).getLast! = (r :: rs).getLast! := rfl
          change 1 ≤ (digit :: r :: rs).getLast!
          rw [hgl]
          exact hlast (by simp)
      · intro hlen1 hgl0
        cases rev with
        | cons _ _ => simp [rev'] at hlen1
        | nil =>
          have hdig0 : digit = 0 := by
            have : rev'.getLast! = digit := rfl
            omega
          have hmant_eq : mant' = mant := by rw [← hdivmod, hdig0]; omega
          have ⟨_, hmlt⟩ := hempty rfl
          have hdown_f : down = false := by
            dsimp only [down]
            rw [hmant_eq, cmpLtRounding_false_iff]
            cases inclusive <;> simp <;> omega
          have hup_t : up = true := by
            rcases hdu with hd | hu
            · rw [hdown_f] at hd; cases hd
            · exact hu
          exact ⟨hdown_f, hup_t⟩
      · rw [ht_eq]; simp [down]
      · rw [ht_eq]; simp [up]
      · rw [ht_eq]; simpa using heval'
      · intro h2; omega
      · intro j _; omega
    · have hstop_eq : dragonLoop inclusive scale (fuel + 1) mant minus plus rev =
          dragonLoop inclusive scale fuel (mant' * 10) (minus * 10) (plus * 10) rev' := by
        dsimp only [dragonLoop]
        exact ite_eq_right_iff.mpr fun h => absurd h hstop
      rw [hstop_eq]
      have hdown_f : down = false := by
        cases h1 : down
        · rfl
        · simp [h1] at hstop
      have hup_f : up = false := by
        cases h1 : up
        · rfl
        · simp [h1] at hstop
      have hmin_le : minus ≤ mant' := by
        have := (cmpLtRounding_false_iff inclusive mant' minus).mp hdown_f
        cases inclusive <;> simp at this <;> omega
      have hplus_le : mant' + plus ≤ scale := by
        have := (cmpLtRounding_false_iff inclusive scale (mant' + plus)).mp hup_f
        cases inclusive <;> simp at this <;> omega
      have hsum_le : minus + plus ≤ scale := by omega
      have hfuel_ge1 : 1 ≤ fuel := by
        cases fuel with
        | zero => simp at hfuel; omega
        | succ _ => omega
      have hlast' : rev' ≠ [] → 1 ≤ rev'.getLast! := by
        intro _
        cases rev with
        | cons r rs =>
          have hgl : (digit :: r :: rs).getLast! = (r :: rs).getLast! := rfl
          change 1 ≤ (digit :: r :: rs).getLast!
          rw [hgl]
          exact hlast (by simp)
        | nil =>
          change 1 ≤ digit
          by_cases hd0 : digit = 0
          · exfalso
            have hmant_eq : mant' = mant := by rw [← hdivmod, hd0]; omega
            have ⟨hup_t, _⟩ := hempty rfl
            have : up = true := by dsimp [up]; rw [hmant_eq]; exact hup_t
            rw [hup_f] at this; cases this
          · exact Nat.pos_of_ne_zero hd0
      have hfuel' : (minus * 10 + plus * 10) * 10 ^ (fuel - 1) > scale := by
        have heq : (minus * 10 + plus * 10) * 10 ^ (fuel - 1) = (minus + plus) * 10 ^ fuel := by
          rw [← Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ']
          congr 2; omega
        rw [heq]; simpa using hfuel
      have hrec := ih (mant' * 10) (minus * 10) (plus * 10) rev' hfuel_ge1
        (by omega) (by omega) (by omega) hdigs' hlast' (by intro h; simp [rev'] at h) hfuel'
      generalize hcall : dragonLoop inclusive scale fuel (mant' * 10) (minus * 10) (plus * 10) rev' = res at hrec ⊢
      rcases res with ⟨revOut, mantFinal, downOut, upOut⟩
      dsimp only at hrec ⊢
      rcases hrec with ⟨ht'_ge1, hlen_rec, hne_rec, hdigs_rec, hlast_rec, _, hmf_lt, hdu_rec,
        hdown_rec, hup_rec, heval_rec, hnonstop_rec, hint_rec⟩
      have hlen_rev' : rev'.length = rev.length + 1 := by simp [rev']
      have ht_eq : revOut.length - rev.length = (revOut.length - rev'.length) + 1 := by omega
      have hpow_shift : ∀ a : Nat, a * 10 * 10 ^ (revOut.length - rev'.length - 1) =
          a * 10 ^ (revOut.length - rev.length - 1) := by
        intro a
        rw [Nat.mul_assoc, ← Nat.pow_succ']
        congr 2; omega
      refine ⟨by omega, by omega, hne_rec, hdigs_rec, hlast_rec, ?_, hmf_lt, hdu_rec, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlen1; omega
      · rw [hdown_rec, hpow_shift]
      · rw [hup_rec, hpow_shift]
      · rw [heval_rec]
        have hstep : (evalDigits 10 rev'.reverse * 10 * scale + mant' * 10) =
            (evalDigits 10 rev.reverse * 10 * scale + mant) * 10 := by
          rw [← heval', Nat.add_mul]
          have : evalDigits 10 rev'.reverse * 10 * scale = evalDigits 10 rev'.reverse * scale * 10 := by ac_rfl
          rw [this]
        rw [hstep, Nat.mul_assoc, ← Nat.pow_succ']
        congr 2; omega
      · intro _
        by_cases ht'1 : revOut.length - rev'.length = 1
        · have heq0 : revOut.length - rev.length - 2 = 0 := by omega
          rw [heq0]; simpa using hsum_le
        · have hns := hnonstop_rec (by omega)
          have heq : (minus * 10 + plus * 10) * 10 ^ (revOut.length - rev'.length - 2) =
              (minus + plus) * 10 ^ (revOut.length - rev.length - 2) := by
            rw [← Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ']
            congr 2; omega
          rw [← heq]; exact hns
      · intro j ⟨Q, hQ⟩
        cases j with
        | zero =>
          exfalso
          simp only [Nat.pow_zero, Nat.mul_one] at hQ
          have hmod0 : mant % scale = 0 := by
            have h1 : (evalDigits 10 rev.reverse * 10 * scale + mant) % scale = 0 := by
              rw [hQ, Nat.mul_mod_left]
            have h2 : (evalDigits 10 rev.reverse * 10 * scale + mant) % scale = mant % scale := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right]
            omega
          have hdown_t : down = true := by
            dsimp [down, mant']
            rw [hmod0, cmpLtRounding_true_iff]
            cases inclusive <;> simp <;> omega
          rw [hdown_f] at hdown_t; cases hdown_t
        | succ j' =>
          have hQ' : (evalDigits 10 rev'.reverse * 10 * scale + mant' * 10) * 10 ^ j' = Q * scale := by
            have hstep : (evalDigits 10 rev'.reverse * 10 * scale + mant' * 10) =
                (evalDigits 10 rev.reverse * 10 * scale + mant) * 10 := by
              rw [← heval', Nat.add_mul]
              have : evalDigits 10 rev'.reverse * 10 * scale = evalDigits 10 rev'.reverse * scale * 10 := by ac_rfl
              rw [this]
            rw [hstep, Nat.mul_assoc, ← Nat.pow_succ']
            exact hQ
          have hle := hint_rec j' ⟨Q, hQ'⟩
          omega

/-! ## 4. Main Soundness Theorem for `dragonShortest` -/

private theorem decoded_high_not_pow2 {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d)) :
    ∀ m : Nat, d.mant + d.plus ≠ 2 ^ m := by
  unfold decodeF64 at hdec
  generalize hexpF : ((bits >>> 52) &&& 0x7ff#64).toNat = expField at hdec
  generalize hfracF : (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = frac at hdec
  have hodd_ne_pow2 : ∀ (n m : Nat), n % 2 = 1 → 3 ≤ n → n ≠ 2 ^ m := by
    intro n m hmod hge heq
    cases m with
    | zero => simp at heq; omega
    | succ m' =>
      have h2 : (2 ^ (m' + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
      omega
  by_cases h7ff : expField == 0x7ff
  · simp only [h7ff, ite_true] at hdec; split at hdec <;> cases hdec
  · simp only [h7ff, Bool.false_eq_true, ite_false] at hdec
    by_cases h0 : expField == 0
    · simp only [h0, ite_true] at hdec
      by_cases hf0 : frac == 0
      · simp [hf0] at hdec
      · simp only [hf0, Bool.false_eq_true, ite_false] at hdec; cases hdec
        have hfp : 1 ≤ frac := by have hne : frac ≠ 0 := (by simpa using hf0); omega
        intro m
        exact hodd_ne_pow2 (frac * 2 + 1) m (by omega) (by omega)
    · simp only [h0, Bool.false_eq_true, ite_false] at hdec
      by_cases hf0 : frac == 0
      · simp only [hf0, ite_true] at hdec; cases hdec
        have hfeq : frac = 0 := by simpa using hf0
        intro m
        dsimp only; rw [hfeq, Nat.add_zero]
        have hval : 2 ^ 52 * 4 + 2 = 2 ^ 54 + 2 := by decide
        rw [hval]
        intro heq
        by_cases hm : m ≤ 54
        · have hle : 2 ^ m ≤ 2 ^ 54 := Nat.pow_le_pow_right (by omega) hm
          omega
        · have hge : 2 ^ 55 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          have h55 : 2 ^ 55 = 2 * 2 ^ 54 := by decide
          omega
      · simp only [hf0, Bool.false_eq_true, ite_false] at hdec; cases hdec
        intro m
        exact hodd_ne_pow2 ((2 ^ 52 + frac) * 2 + 1) m (by omega) (by omega)

private theorem head_reverse_eq_getLast (xs : List Nat) (hne : xs ≠ []) :
    xs.reverse.head! = xs.getLast! := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    induction rest generalizing x with
    | nil => rfl
    | cons y ys ih =>
      have h1 : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := by simp
      rw [h1]
      have hne2 : (y :: ys).reverse ≠ [] := by simp
      have hhd : ((y :: ys).reverse ++ [x]).head! = (y :: ys).reverse.head! := by
        cases hrev : (y :: ys).reverse with
        | nil => rw [hrev] at hne2; exact absurd rfl hne2
        | cons _ _ => rfl
      rw [hhd, ih y (by simp)]
      rfl

/-- Headline soundness theorem for Dragon (`dragonShortest`). -/
theorem dragonShortest_sound {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d)) :
    let (ds, exp) := dragonShortest d
    ds ≠ [] ∧
    (∀ c ∈ ds, c < 10) ∧
    1 ≤ ds.head! ∧
    ds.length ≤ 17 ∧
    exp ≤ 309 ∧
    (ds.length : Int) - exp ≤ 324 ∧
    InDecodedInterval d (!d.inclusive) (evalDigits 10 ds) (exp - ds.length) ∧
    (isExactIntF64 bits = true → (ds.length : Int) ≤ exp) := by
  have hv := decodeF64_valid hdec
  have hnotpow2 := decoded_high_not_pow2 hdec
  let k0 := estimateScalingFactor (d.mant + d.plus) d.exp
  let lhs2 := if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1
  let rhs2 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  let P0 := if k0 ≥ 0 then 10 ^ k0.toNat else 1
  let Q0 := if k0 ≥ 0 then 1 else 10 ^ (-k0).toNat
  let scale1 := rhs2 * P0
  have hmant1_eq : (if k0 ≥ 0 then (if d.exp ≥ 0 then d.mant * 2 ^ d.exp.toNat else d.mant)
      else (if d.exp ≥ 0 then d.mant * 2 ^ d.exp.toNat else d.mant) * 10 ^ (-k0).toNat) =
      d.mant * lhs2 * Q0 := by
    dsimp only [lhs2, Q0]
    by_cases he : d.exp ≥ 0 <;> by_cases hk : k0 ≥ 0 <;> simp [he, hk]
  have hminus1_eq : (if k0 ≥ 0 then (if d.exp ≥ 0 then d.minus * 2 ^ d.exp.toNat else d.minus)
      else (if d.exp ≥ 0 then d.minus * 2 ^ d.exp.toNat else d.minus) * 10 ^ (-k0).toNat) =
      d.minus * lhs2 * Q0 := by
    dsimp only [lhs2, Q0]
    by_cases he : d.exp ≥ 0 <;> by_cases hk : k0 ≥ 0 <;> simp [he, hk]
  have hplus1_eq : (if k0 ≥ 0 then (if d.exp ≥ 0 then d.plus * 2 ^ d.exp.toNat else d.plus)
      else (if d.exp ≥ 0 then d.plus * 2 ^ d.exp.toNat else d.plus) * 10 ^ (-k0).toNat) =
      d.plus * lhs2 * Q0 := by
    dsimp only [lhs2, Q0]
    by_cases he : d.exp ≥ 0 <;> by_cases hk : k0 ≥ 0 <;> simp [he, hk]
  have hscale1_eq : (if k0 ≥ 0 then (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) * 10 ^ k0.toNat
      else (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat)) = scale1 := by
    dsimp only [scale1, rhs2, P0]; by_cases hk : k0 ≥ 0 <;> simp [hk]
  have hlhs2_pos : 0 < lhs2 := by
    dsimp [lhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hrhs2_pos : 0 < rhs2 := by
    dsimp [rhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hP0_pos : 0 < P0 := by
    dsimp [P0]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hQ0_pos : 0 < Q0 := by
    dsimp [Q0]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hscale1_pos : 0 < scale1 := Nat.mul_pos hrhs2_pos hP0_pos
  have hest := estimateScalingFactor_bounds (high := d.mant + d.plus) (exp := d.exp)
    (by have := hv.hmant_ge; have := hv.hplus_bounds; omega) hv.hhi_lt hnotpow2 hv.hexp_lo hv.hexp_hi
  dsimp only at hest
  change -324 ≤ k0 ∧ k0 ≤ 308 ∧
    scale1 < (d.mant + d.plus) * lhs2 * Q0 * 10 ∧
    (d.mant + d.plus) * lhs2 * Q0 < scale1 * 10 at hest
  rcases hest with ⟨hk0_lo, hk0_hi, hest_lo, hest_hi⟩
  let m1 := d.mant * lhs2 * Q0
  let mn1 := d.minus * lhs2 * Q0
  let pl1 := d.plus * lhs2 * Q0
  have hhi1_eq : m1 + pl1 = (d.mant + d.plus) * lhs2 * Q0 := by
    dsimp [m1, pl1]; rw [← Nat.add_mul, ← Nat.add_mul]
  let fixup :=
    if cmpLtRounding d.inclusive scale1 (m1 + pl1) then
      (k0 + 1, m1, mn1, pl1)
    else
      (k0, m1 * 10, mn1 * 10, pl1 * 10)
  have hdef : dragonShortest d =
      (let (k, mant2, minus2, plus2) := fixup
       let (rev, mantFinal, down, up) := dragonLoop d.inclusive scale1 20 mant2 minus2 plus2 []
       if up && (!down || mantFinal * 2 ≥ scale1) then applyRoundUp rev k else (rev.reverse, k)) := by
    dsimp only [dragonShortest]
    rw [hmant1_eq, hminus1_eq, hplus1_eq, hscale1_eq]
  rw [hdef]
  generalize hfix : fixup = quad
  rcases quad with ⟨k, mant2, minus2, plus2⟩
  dsimp only
  let Pk1 := if k - 1 ≥ 0 then 10 ^ (k - 1).toNat else 1
  let Qk1 := if k - 1 ≥ 0 then 1 else 10 ^ (-(k - 1)).toNat
  have hPk1_pos : 0 < Pk1 := by
    dsimp [Pk1]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hQk1_pos : 0 < Qk1 := by
    dsimp [Qk1]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hquad :
      -323 ≤ k ∧
      cmpLtRounding d.inclusive scale1 (mant2 + plus2) = true ∧
      cmpLtRounding d.inclusive (scale1 * 10) (mant2 + plus2) = false ∧
      mant2 < 10 * scale1 ∧
      0 < minus2 ∧ 0 < plus2 ∧ minus2 < mant2 ∧
      (minus2 + plus2) * 10 ^ 16 > scale1 ∧
      mant2 * (rhs2 * Pk1) = d.mant * lhs2 * Qk1 * scale1 ∧
      minus2 * (rhs2 * Pk1) = d.minus * lhs2 * Qk1 * scale1 ∧
      plus2 * (rhs2 * Pk1) = d.plus * lhs2 * Qk1 * scale1 := by
    have hgap_gt_10 : (d.plus + d.minus) * lhs2 * 10 ^ 324 > rhs2 := by
      have h1 : (d.plus + d.minus) * lhs2 * 2 ^ 1076 ≥ 3 * rhs2 := hv.hgap_lo
      have h2 : (d.plus + d.minus) * lhs2 * 2 ^ 1076 < (d.plus + d.minus) * lhs2 * 10 ^ 324 :=
        Nat.mul_lt_mul_of_pos_left pow2_1076_lt_pow10_324
          (Nat.mul_pos (by have := hv.hminus_eq; have := hv.hplus_bounds; omega) hlhs2_pos)
      have h3 : rhs2 ≤ 3 * rhs2 := by omega
      exact Nat.lt_of_le_of_lt (Nat.le_trans h3 h1) h2
    have hhi_gt_324 : (d.mant + d.plus) * lhs2 * 10 ^ 324 > rhs2 := by
      have hle : d.plus + d.minus ≤ d.mant + d.plus := by have := hv.hmant_ge; have := hv.hminus_eq; omega
      have h1 : (d.plus + d.minus) * lhs2 * 10 ^ 324 ≤ (d.mant + d.plus) * lhs2 * 10 ^ 324 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
      exact Nat.lt_of_lt_of_le hgap_gt_10 h1
    have hscale_ratio : ∀ (c : Nat), 0 < c →
        scale1 ≤ (m1 + pl1) * c → ((mn1 + pl1) * c) * 10 ^ 16 > scale1 := by
      intro c hc hsc
      have h2_53 : 2 ^ 53 < 10 ^ 16 := by decide
      have hr : (d.mant + d.plus + 1) * (lhs2 * Q0 * c) ≤
          ((d.plus + d.minus) * 2 ^ 53) * (lhs2 * Q0 * c) :=
        Nat.mul_le_mul_right _ hv.hratio
      have hL : (m1 + pl1) * c < (d.mant + d.plus + 1) * (lhs2 * Q0 * c) := by
        rw [hhi1_eq, Nat.mul_assoc (d.mant + d.plus), Nat.mul_assoc (d.mant + d.plus)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.mul_pos hlhs2_pos hQ0_pos) hc)
      have hR : ((d.plus + d.minus) * 2 ^ 53) * (lhs2 * Q0 * c) =
          ((mn1 + pl1) * c) * 2 ^ 53 := by
        dsimp [mn1, pl1]
        have : d.minus * lhs2 * Q0 + d.plus * lhs2 * Q0 = (d.plus + d.minus) * lhs2 * Q0 := by
          rw [Nat.add_comm (d.minus * lhs2 * Q0), ← Nat.add_mul, ← Nat.add_mul]
        rw [this]; ac_rfl
      have hlt2 : scale1 < ((mn1 + pl1) * c) * 2 ^ 53 :=
        Nat.lt_of_le_of_lt hsc (Nat.lt_of_lt_of_le hL (by rw [← hR]; exact hr))
      have hlt10 : ((mn1 + pl1) * c) * 2 ^ 53 < ((mn1 + pl1) * c) * 10 ^ 16 :=
        Nat.mul_lt_mul_of_pos_left h2_53
          (Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by have := hv.hminus_eq; omega) hlhs2_pos) hQ0_pos) _) hc)
      exact Nat.lt_trans hlt2 hlt10
    by_cases hcmp : cmpLtRounding d.inclusive scale1 (m1 + pl1) = true
    · simp only [fixup, hcmp, ite_true] at hfix
      cases hfix
      have hPk1_eq : Pk1 = P0 := by
        dsimp only [Pk1, P0]; have heq : k0 + 1 - 1 = k0 := by omega
        rw [heq]
      have hQk1_eq : Qk1 = Q0 := by
        dsimp only [Qk1, Q0]; have heq : k0 + 1 - 1 = k0 := by omega
        rw [heq]
      have hhi_lt10 : m1 + pl1 < scale1 * 10 := by rw [hhi1_eq]; exact hest_hi
      have hnot10 : cmpLtRounding d.inclusive (scale1 * 10) (m1 + pl1) = false := by
        rw [cmpLtRounding_false_iff]
        cases d.inclusive <;> simp <;> omega
      have hsc_le : scale1 ≤ m1 + pl1 := by
        have := (cmpLtRounding_true_iff d.inclusive scale1 (m1 + pl1)).mp hcmp
        cases hinc : d.inclusive <;> simp [hinc] at this <;> omega
      have h16 := hscale_ratio 1 (by omega) (by simpa using hsc_le)
      simp only [Nat.mul_one] at h16
      have hpl_pos : 0 < pl1 := Nat.mul_pos (Nat.mul_pos (by have := hv.hplus_bounds; omega) hlhs2_pos) hQ0_pos
      have hmn_pos : 0 < mn1 := Nat.mul_pos (Nat.mul_pos (by have := hv.hminus_eq; omega) hlhs2_pos) hQ0_pos
      have hmn_lt : mn1 < m1 := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (by have := hv.hmant_ge; have := hv.hminus_eq; omega) hlhs2_pos) hQ0_pos
      refine ⟨by omega, hcmp, hnot10, by omega, hmn_pos, hpl_pos, hmn_lt, h16, ?_, ?_, ?_⟩
      · rw [hPk1_eq, hQk1_eq]
      · rw [hPk1_eq, hQk1_eq]
      · rw [hPk1_eq, hQk1_eq]
    · have hcmp_f : cmpLtRounding d.inclusive scale1 (m1 + pl1) = false := by
        cases h1 : cmpLtRounding d.inclusive scale1 (m1 + pl1)
        · rfl
        · exact absurd h1 hcmp
      simp only [fixup, hcmp_f, Bool.false_eq_true, ite_false] at hfix
      cases hfix
      have hk0_ge : -323 ≤ k0 := by
        by_cases hok : -323 ≤ k0
        · exact hok
        · exfalso
          have hk0_eq : k0 = -324 := by omega
          have hP0_1 : P0 = 1 := by dsimp [P0]; rw [hk0_eq]; decide
          have hQ0_324 : Q0 = 10 ^ 324 := by dsimp [Q0]; rw [hk0_eq]; decide
          have hgt : scale1 < m1 + pl1 := by
            rw [hhi1_eq]; dsimp [scale1]; rw [hP0_1, hQ0_324, Nat.mul_one]; exact hhi_gt_324
          have ht : cmpLtRounding d.inclusive scale1 (m1 + pl1) = true := by
            rw [cmpLtRounding_true_iff]; cases d.inclusive <;> simp <;> omega
          rw [hcmp_f] at ht; cases ht
      have h10eq : P0 * Qk1 = Pk1 * Q0 * 10 := by
        dsimp only [P0, Q0, Pk1, Qk1]
        by_cases h1 : k0 ≥ 0 <;> by_cases h2 : k0 - 1 ≥ 0 <;>
          simp only [h1, h2, ite_true, ite_false, Nat.mul_one, Nat.one_mul]
        · rw [← Nat.pow_succ]; congr 1; omega
        · have hk00 : k0 = 0 := by omega
          rw [hk00]; decide
        · omega
        · rw [← Nat.pow_succ]; congr 1; omega
      have hcmp10_t : cmpLtRounding d.inclusive scale1 (m1 * 10 + pl1 * 10) = true := by
        rw [← Nat.add_mul, hhi1_eq, cmpLtRounding_true_iff]
        cases d.inclusive <;> simp <;> omega
      have hcmp10_f : cmpLtRounding d.inclusive (scale1 * 10) (m1 * 10 + pl1 * 10) = false := by
        rw [← Nat.add_mul, cmpLtRounding_mul_right (by omega)]
        exact hcmp_f
      have hle10 : m1 + pl1 ≤ scale1 := by
        have := (cmpLtRounding_false_iff d.inclusive scale1 (m1 + pl1)).mp hcmp_f
        cases hinc : d.inclusive <;> simp [hinc] at this <;> omega
      have hpl_pos : 0 < pl1 * 10 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hv.hplus_bounds; omega) hlhs2_pos) hQ0_pos) (by omega)
      have hmn_pos : 0 < mn1 * 10 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hv.hminus_eq; omega) hlhs2_pos) hQ0_pos) (by omega)
      have hmn_lt : mn1 * 10 < m1 * 10 := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by have := hv.hmant_ge; have := hv.hminus_eq; omega) hlhs2_pos) hQ0_pos) (by omega)
      have h16 : (mn1 * 10 + pl1 * 10) * 10 ^ 16 > scale1 := by
        rw [← Nat.add_mul]
        exact hscale_ratio 10 (by omega) (by rw [hhi1_eq]; exact Nat.le_of_lt hest_lo)
      refine ⟨hk0_ge, hcmp10_t, hcmp10_f, by omega, hmn_pos, hpl_pos, hmn_lt, h16, ?_, ?_, ?_⟩
      · dsimp [m1, scale1]
        calc d.mant * lhs2 * Q0 * 10 * (rhs2 * Pk1)
            = d.mant * lhs2 * rhs2 * (Pk1 * Q0 * 10) := by ac_rfl
          _ = d.mant * lhs2 * rhs2 * (P0 * Qk1) := by rw [← h10eq]
          _ = d.mant * lhs2 * Qk1 * (rhs2 * P0) := by ac_rfl
      · dsimp [mn1, scale1]
        calc d.minus * lhs2 * Q0 * 10 * (rhs2 * Pk1)
            = d.minus * lhs2 * rhs2 * (Pk1 * Q0 * 10) := by ac_rfl
          _ = d.minus * lhs2 * rhs2 * (P0 * Qk1) := by rw [← h10eq]
          _ = d.minus * lhs2 * Qk1 * (rhs2 * P0) := by ac_rfl
      · dsimp [pl1, scale1]
        calc d.plus * lhs2 * Q0 * 10 * (rhs2 * Pk1)
            = d.plus * lhs2 * rhs2 * (Pk1 * Q0 * 10) := by ac_rfl
          _ = d.plus * lhs2 * rhs2 * (P0 * Qk1) := by rw [← h10eq]
          _ = d.plus * lhs2 * Qk1 * (rhs2 * P0) := by ac_rfl
  rcases hquad with ⟨hk_lo, hcmp_lo, hcmp_hi, hmant2_lt, hmn2_pos, hpl2_pos, hmn2_lt, h16,
    hm2_eq, hmn2_eq, hpl2_eq⟩
  have hfuel20 : (minus2 + plus2) * 10 ^ (20 - 1) > scale1 := by
    have hle : 10 ^ 16 ≤ 10 ^ 19 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul := Nat.mul_le_mul_left (minus2 + plus2) hle
    exact Nat.lt_of_lt_of_le h16 hmul
  have hloop := dragonLoop_spec d.inclusive scale1 hscale1_pos 20 mant2 minus2 plus2 []
    (by omega) hmant2_lt hmn2_pos hpl2_pos (by simp) (by simp) (fun _ => ⟨hcmp_lo, hmn2_lt⟩) hfuel20
  generalize hloopCall : dragonLoop d.inclusive scale1 20 mant2 minus2 plus2 [] = loopRes at hloop ⊢
  rcases loopRes with ⟨rev, mantFinal, down, up⟩
  dsimp only at hloop ⊢
  rcases hloop with ⟨ht_ge1, hlen_rev, hne_rev, hdigs_rev, hlast_rev, hzero_rev, hmf_lt, hdu,
    hdown_eq, hup_eq, heval_eq, hnonstop, hint_stop⟩
  have heval_nil : evalDigits 10 ([] : List Nat).reverse = 0 := rfl
  simp only [List.length_nil, Nat.sub_zero, Nat.zero_add, heval_nil,
    Nat.zero_mul, Nat.zero_add] at ht_ge1 hlen_rev heval_eq hnonstop hint_stop hdown_eq hup_eq
  let t := rev.length
  change 1 ≤ t at ht_ge1
  change down = cmpLtRounding d.inclusive mantFinal (minus2 * 10 ^ (t - 1)) at hdown_eq
  change up = cmpLtRounding d.inclusive scale1 (mantFinal + plus2 * 10 ^ (t - 1)) at hup_eq
  change evalDigits 10 rev.reverse * scale1 + mantFinal = mant2 * 10 ^ (t - 1) at heval_eq
  change 2 ≤ t → (minus2 + plus2) * 10 ^ (t - 2) ≤ scale1 at hnonstop
  change ∀ j : Nat, (∃ Q : Nat, mant2 * 10 ^ j = Q * scale1) → t ≤ j + 1 at hint_stop
  have ht_le17 : t ≤ 17 := by
    by_cases hle : t ≤ 17
    · exact hle
    · exfalso
      have hns := hnonstop (by omega)
      have hpow : 10 ^ 16 ≤ 10 ^ (t - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul := Nat.mul_le_mul_left (minus2 + plus2) hpow
      omega
  have ht_324 : (t : Int) - k ≤ 324 := by
    by_cases ht1 : t = 1
    · omega
    · by_cases hok : (t : Int) - k ≤ 324
      · exact hok
      · exfalso
        have hns := hnonstop (by omega)
        have hns' : (minus2 + plus2) * 10 ^ (t - 2) * (rhs2 * Pk1) ≤ scale1 * (rhs2 * Pk1) :=
          Nat.mul_le_mul_right _ hns
        have hL : (minus2 + plus2) * 10 ^ (t - 2) * (rhs2 * Pk1) =
            (d.plus + d.minus) * lhs2 * Qk1 * 10 ^ (t - 2) * scale1 := by
          calc (minus2 + plus2) * 10 ^ (t - 2) * (rhs2 * Pk1)
              = (minus2 * (rhs2 * Pk1) + plus2 * (rhs2 * Pk1)) * 10 ^ (t - 2) := by
                  rw [Nat.mul_right_comm, Nat.add_mul]
            _ = (d.minus * lhs2 * Qk1 * scale1 + d.plus * lhs2 * Qk1 * scale1) * 10 ^ (t - 2) := by
                  rw [hmn2_eq, hpl2_eq]
            _ = (d.plus + d.minus) * lhs2 * Qk1 * 10 ^ (t - 2) * scale1 := by
                  rw [Nat.add_comm (d.minus * lhs2 * Qk1 * scale1), ← Nat.add_mul, ← Nat.add_mul,
                      ← Nat.add_mul]
                  ac_rfl
        rw [hL] at hns'
        have hcancel : (d.plus + d.minus) * lhs2 * Qk1 * 10 ^ (t - 2) ≤ rhs2 * Pk1 :=
          Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm scale1] at hns'; exact hns') hscale1_pos
        have hpow324 : 10 ^ 324 * Pk1 ≤ Qk1 * 10 ^ (t - 2) := by
          dsimp only [Pk1, Qk1]
          by_cases hk1 : k - 1 ≥ 0
          · simp only [hk1, ite_true, Nat.one_mul]
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          · simp only [hk1, ite_false, Nat.mul_one]
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right (by omega) (by omega)
        have hmul1 : (d.plus + d.minus) * lhs2 * (10 ^ 324 * Pk1) ≤ rhs2 * Pk1 :=
          Nat.le_trans (by
            have := Nat.mul_le_mul_left ((d.plus + d.minus) * lhs2) hpow324
            simpa [Nat.mul_assoc] using this) (by simpa [Nat.mul_assoc] using hcancel)
        have hmul2 : (d.plus + d.minus) * lhs2 * 10 ^ 324 ≤ rhs2 := by
          apply Nat.le_of_mul_le_mul_right _ hPk1_pos
          simpa [Nat.mul_assoc] using hmul1
        have hgap : 3 * rhs2 ≤ (d.plus + d.minus) * lhs2 * 2 ^ 1076 := hv.hgap_lo
        have hlt : (d.plus + d.minus) * lhs2 * 2 ^ 1076 < (d.plus + d.minus) * lhs2 * 10 ^ 324 :=
          Nat.mul_lt_mul_of_pos_left pow2_1076_lt_pow10_324
            (Nat.mul_pos (by have := hv.hminus_eq; have := hv.hplus_bounds; omega) hlhs2_pos)
        have h3rhs : rhs2 ≤ 3 * rhs2 := by
          calc rhs2 = 1 * rhs2 := (Nat.one_mul _).symm
            _ ≤ 3 * rhs2 := Nat.mul_le_mul_right rhs2 (by decide)
        have hgt : rhs2 < (d.plus + d.minus) * lhs2 * 10 ^ 324 :=
          Nat.lt_of_le_of_lt (Nat.le_trans h3rhs hgap) hlt
        exact Nat.not_lt_of_ge hmul2 hgt
  have hto_interval : ∀ (W : Nat),
      (if d.inclusive then (mant2 - minus2) * 10 ^ (t - 1) ≤ W * scale1
       else (mant2 - minus2) * 10 ^ (t - 1) < W * scale1) →
      (if d.inclusive then W * scale1 ≤ (mant2 + plus2) * 10 ^ (t - 1)
       else W * scale1 < (mant2 + plus2) * 10 ^ (t - 1)) →
      InDecodedInterval d (!d.inclusive) W (k - t) := by
    intro W hlo hhi
    simp only [InDecodedInterval]
    let e10 : Int := k - (t : Int)
    let num10 := if e10 ≥ 0 then W * 10 ^ e10.toNat else W
    let den10 := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
    have hden_pos : 0 < den10 := by
      dsimp [den10]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
    have h10rel : Pk1 * den10 = Qk1 * 10 ^ (t - 1) * (if e10 ≥ 0 then 10 ^ e10.toNat else 1) := by
      dsimp only [Pk1, Qk1, den10, e10]
      by_cases hk1 : k - 1 ≥ 0 <;> by_cases he10 : k - (t : Int) ≥ 0 <;>
        simp only [hk1, he10, ite_true, ite_false, Nat.mul_one, Nat.one_mul]
      · rw [← Nat.pow_add]; congr 1; omega
      · rw [← Nat.pow_add]; congr 1; omega
      · omega
      · rw [← Nat.pow_add]; congr 1; omega
    have hcommon_pos : 0 < Qk1 * 10 ^ (t - 1) * scale1 :=
      Nat.mul_pos (Nat.mul_pos hQk1_pos (Nat.pow_pos (by omega))) hscale1_pos
    have hfactor_pos : 0 < rhs2 * Pk1 * den10 := Nat.mul_pos (Nat.mul_pos hrhs2_pos hPk1_pos) hden_pos
    have hlo_eq : (mant2 - minus2) * 10 ^ (t - 1) * (rhs2 * Pk1 * den10) =
        (d.mant - d.minus) * lhs2 * den10 * (Qk1 * 10 ^ (t - 1) * scale1) := by
      have hsub : (mant2 - minus2) * (rhs2 * Pk1) = (d.mant - d.minus) * lhs2 * Qk1 * scale1 := by
        rw [Nat.sub_mul, hm2_eq, hmn2_eq, ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.sub_mul]
      calc (mant2 - minus2) * 10 ^ (t - 1) * (rhs2 * Pk1 * den10)
          = (mant2 - minus2) * (rhs2 * Pk1) * (10 ^ (t - 1) * den10) := by ac_rfl
        _ = (d.mant - d.minus) * lhs2 * Qk1 * scale1 * (10 ^ (t - 1) * den10) := by rw [hsub]
        _ = (d.mant - d.minus) * lhs2 * den10 * (Qk1 * 10 ^ (t - 1) * scale1) := by ac_rfl
    have hhi_eq : (mant2 + plus2) * 10 ^ (t - 1) * (rhs2 * Pk1 * den10) =
        (d.mant + d.plus) * lhs2 * den10 * (Qk1 * 10 ^ (t - 1) * scale1) := by
      have hadd : (mant2 + plus2) * (rhs2 * Pk1) = (d.mant + d.plus) * lhs2 * Qk1 * scale1 := by
        rw [Nat.add_mul, hm2_eq, hpl2_eq, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      calc (mant2 + plus2) * 10 ^ (t - 1) * (rhs2 * Pk1 * den10)
          = (mant2 + plus2) * (rhs2 * Pk1) * (10 ^ (t - 1) * den10) := by ac_rfl
        _ = (d.mant + d.plus) * lhs2 * Qk1 * scale1 * (10 ^ (t - 1) * den10) := by rw [hadd]
        _ = (d.mant + d.plus) * lhs2 * den10 * (Qk1 * 10 ^ (t - 1) * scale1) := by ac_rfl
    have hmid_eq : W * scale1 * (rhs2 * Pk1 * den10) =
        num10 * rhs2 * (Qk1 * 10 ^ (t - 1) * scale1) := by
      have hnum : W * (if e10 ≥ 0 then 10 ^ e10.toNat else 1) = num10 := by
        dsimp [num10]; by_cases h : e10 ≥ 0 <;> simp [h]
      calc W * scale1 * (rhs2 * Pk1 * den10)
          = W * (Pk1 * den10) * rhs2 * scale1 := by ac_rfl
        _ = W * (Qk1 * 10 ^ (t - 1) * (if e10 ≥ 0 then 10 ^ e10.toNat else 1)) * rhs2 * scale1 := by
              rw [h10rel]
        _ = (W * (if e10 ≥ 0 then 10 ^ e10.toNat else 1)) * rhs2 * (Qk1 * 10 ^ (t - 1) * scale1) := by
              ac_rfl
        _ = num10 * rhs2 * (Qk1 * 10 ^ (t - 1) * scale1) := by rw [hnum]
    cases hinc : d.inclusive
    · simp only [hinc, Bool.not_false, ite_true] at hlo hhi ⊢
      constructor
      · have h1 := Nat.mul_lt_mul_of_pos_right hlo hfactor_pos
        rw [hlo_eq, hmid_eq] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      · have h1 := Nat.mul_lt_mul_of_pos_right hhi hfactor_pos
        rw [hmid_eq, hhi_eq] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
    · simp only [hinc, Bool.not_true, ite_true] at hlo hhi ⊢
      constructor
      · have h1 := Nat.mul_le_mul_right (rhs2 * Pk1 * den10) hlo
        rw [hlo_eq, hmid_eq] at h1
        exact Nat.le_of_mul_le_mul_right h1 hcommon_pos
      · have h1 := Nat.mul_le_mul_right (rhs2 * Pk1 * den10) hhi
        rw [hmid_eq, hhi_eq] at h1
        exact Nat.le_of_mul_le_mul_right h1 hcommon_pos
  have hint_t_le : isExactIntF64 bits = true → (t : Int) ≤ k := by
    intro hint
    rcases isExactIntF64_spec hdec hint with ⟨N, hN_pos, hN_eq⟩
    have hmant2_rel : mant2 * Pk1 = N * Qk1 * scale1 := by
      have h1 : mant2 * (rhs2 * Pk1) = N * rhs2 * Qk1 * scale1 := by
        rw [hm2_eq, hN_eq]
      apply Nat.eq_of_mul_eq_mul_right hrhs2_pos
      calc mant2 * Pk1 * rhs2 = mant2 * (rhs2 * Pk1) := by ac_rfl
        _ = N * rhs2 * Qk1 * scale1 := h1
        _ = N * Qk1 * scale1 * rhs2 := by ac_rfl
    have hk_pos : 1 ≤ k := by
      by_cases hok : 1 ≤ k
      · exact hok
      · exfalso
        have hk0 : k ≤ 0 := by omega
        have hPk1_1 : Pk1 = 1 := by
          dsimp only [Pk1]; exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
        have hQk1_ge : 10 ≤ Qk1 := by
          dsimp only [Qk1]
          have hneg : ¬(k - 1 ≥ 0) := by omega
          simp only [hneg, ite_false]
          exact Nat.le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have hge10 : 10 * scale1 ≤ mant2 := by
          rw [hPk1_1, Nat.mul_one] at hmant2_rel
          rw [hmant2_rel]
          have h1 : 10 * 1 ≤ Qk1 * N := Nat.mul_le_mul hQk1_ge hN_pos
          have h2 : 10 * scale1 ≤ (Qk1 * N) * scale1 := Nat.mul_le_mul_right scale1 (by omega)
          have h3 : (Qk1 * N) * scale1 = N * Qk1 * scale1 := by ac_rfl
          omega
        omega
    have hPk1_pow : Pk1 = 10 ^ (k - 1).toNat := by
      dsimp only [Pk1]; exact ite_eq_left_iff.mpr fun h => absurd (by omega) h
    have hQk1_1 : Qk1 = 1 := by
      dsimp only [Qk1]; exact ite_eq_left_iff.mpr fun h => absurd (by omega) h
    rw [hPk1_pow, hQk1_1, Nat.mul_one] at hmant2_rel
    have htle := hint_stop (k - 1).toNat ⟨N, hmant2_rel⟩
    omega
  by_cases hru : (up && (!down || decide (mantFinal * 2 ≥ scale1))) = true
  · simp only [hru, ite_true]
    have hup_t : up = true := by
      cases h1 : up
      · simp [h1] at hru
      · rfl
    have hup_ineq : if d.inclusive then scale1 ≤ mantFinal + plus2 * 10 ^ (t - 1)
        else scale1 < mantFinal + plus2 * 10 ^ (t - 1) := by
      rw [← cmpLtRounding_true_iff, ← hup_eq]; exact hup_t
    have hrup := roundUpRev_spec rev hne_rev hdigs_rev
    unfold applyRoundUp
    generalize hcall : roundUpRev rev = rup at hrup ⊢
    rcases rup with ⟨rev', carry⟩
    dsimp only at hrup ⊢
    rcases hrup with ⟨hlen', hdigs', hmatch⟩
    cases carry with
    | some c =>
      exfalso
      rcases hmatch with ⟨_, h9s, _, _⟩
      change evalDigits 10 rev.reverse + 1 = 10 ^ t at h9s
      have hpow_ge : 1 ≤ 10 ^ t := Nat.one_le_pow _ _ (by omega)
      have hV_eq : evalDigits 10 rev.reverse = 10 ^ t - 1 := by omega
      have hsum : (10 ^ t - 1) * scale1 + mantFinal = mant2 * 10 ^ (t - 1) := by
        rw [← hV_eq]; exact heval_eq
      have h10t : (10 ^ t - 1) * scale1 + scale1 = (scale1 * 10) * 10 ^ (t - 1) := by
        have h1 : (10 ^ t - 1) * scale1 + scale1 = 10 ^ t * scale1 := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hpow_ge]
        have h2 : 10 ^ t = 10 * 10 ^ (t - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [h1, h2]; ac_rfl
      have hadd_pl : (10 ^ t - 1) * scale1 + (mantFinal + plus2 * 10 ^ (t - 1)) =
          (mant2 + plus2) * 10 ^ (t - 1) := by
        rw [← Nat.add_assoc, hsum, ← Nat.add_mul]
      have hhi_ineq := (cmpLtRounding_false_iff d.inclusive (scale1 * 10) (mant2 + plus2)).mp hcmp_hi
      cases hinc : d.inclusive
      · simp only [hinc, Bool.false_eq_true, ite_false] at hup_ineq hhi_ineq
        have h1 : (scale1 * 10) * 10 ^ (t - 1) < (mant2 + plus2) * 10 ^ (t - 1) := by
          rw [← h10t, ← hadd_pl]; exact Nat.add_lt_add_left hup_ineq _
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        omega
      · simp only [hinc, ite_true] at hup_ineq hhi_ineq
        have h1 : (scale1 * 10) * 10 ^ (t - 1) ≤ (mant2 + plus2) * 10 ^ (t - 1) := by
          rw [← h10t, ← hadd_pl]; exact Nat.add_le_add_left hup_ineq _
        have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
        omega
    | none =>
      rcases hmatch with ⟨hev', hlast'⟩
      have hne' : rev' ≠ [] := by
        cases rev' with | nil => simp at hlen'; exact absurd hlen'.symm (by omega) | cons _ _ => simp
      have hne_out : rev'.reverse ≠ [] := by simp [hne']
      have hdigs_out : ∀ c ∈ rev'.reverse, c < 10 := fun c hc => hdigs' c (List.mem_reverse.mp hc)
      have hhead_out : 1 ≤ rev'.reverse.head! := by
        rw [head_reverse_eq_getLast rev' hne']
        exact hlast' hlast_rev
      have hlen_out : rev'.reverse.length = t := by simp [hlen', t]
      have hin : InDecodedInterval d (!d.inclusive) (evalDigits 10 rev'.reverse) (k - rev'.reverse.length) := by
        rw [hlen_out, hev']
        apply hto_interval
        · have hlt : (mant2 - minus2) * 10 ^ (t - 1) < (evalDigits 10 rev.reverse + 1) * scale1 := by
            have h1 : (mant2 - minus2) * 10 ^ (t - 1) < mant2 * 10 ^ (t - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
            rw [Nat.add_one_mul]; omega
          cases d.inclusive <;> simp <;> omega
        · rw [Nat.add_one_mul]
          cases hinc : d.inclusive
          · simp only [hinc, Bool.false_eq_true, ite_false] at hup_ineq ⊢
            have h1 : evalDigits 10 rev.reverse * scale1 + scale1 <
                evalDigits 10 rev.reverse * scale1 + (mantFinal + plus2 * 10 ^ (t - 1)) :=
              Nat.add_lt_add_left hup_ineq _
            rw [← Nat.add_assoc, heval_eq, ← Nat.add_mul] at h1
            exact h1
          · simp only [hinc, ite_true] at hup_ineq ⊢
            have h1 : evalDigits 10 rev.reverse * scale1 + scale1 ≤
                evalDigits 10 rev.reverse * scale1 + (mantFinal + plus2 * 10 ^ (t - 1)) :=
              Nat.add_le_add_left hup_ineq _
            rw [← Nat.add_assoc, heval_eq, ← Nat.add_mul] at h1
            exact h1
      have hin_weak : InDecodedInterval d false (evalDigits 10 rev'.reverse) (k - rev'.reverse.length) := by
        cases hinc : d.inclusive
        · rw [hinc] at hin; exact inDecodedInterval_weaken hin
        · rw [hinc] at hin; exact hin
      have hexp_le : k ≤ 309 :=
        exp_le_309_of_inDecodedInterval hv.hhi_max hne_out hhead_out hin_weak
      exact ⟨hne_out, hdigs_out, hhead_out, by rw [hlen_out]; exact ht_le17, hexp_le,
        by rw [hlen_out]; exact ht_324, hin, fun hint => by rw [hlen_out]; exact hint_t_le hint⟩
  · simp only [hru, Bool.false_eq_true, ite_false]
    have hdown_t : down = true := by
      rcases hdu with hd | hu
      · exact hd
      · cases hd : down
        · simp [hu, hd] at hru
        · rfl
    have hdown_ineq : if d.inclusive then mantFinal ≤ minus2 * 10 ^ (t - 1)
        else mantFinal < minus2 * 10 ^ (t - 1) := by
      rw [← cmpLtRounding_true_iff, ← hdown_eq]; exact hdown_t
    have hne_out : rev.reverse ≠ [] := by simp [hne_rev]
    have hdigs_out : ∀ c ∈ rev.reverse, c < 10 := fun c hc => hdigs_rev c (List.mem_reverse.mp hc)
    have hhead_out : 1 ≤ rev.reverse.head! := by
      rw [head_reverse_eq_getLast rev hne_rev]
      rcases hlast_rev with hlen1 | hge1
      · by_cases hgl0 : rev.getLast! = 0
        · exfalso
          have ⟨hdf, _⟩ := hzero_rev hlen1 hgl0
          rw [hdf] at hdown_t; cases hdown_t
        · omega
      · exact hge1
    have hlen_out : rev.reverse.length = t := by simp [t]
    have hin : InDecodedInterval d (!d.inclusive) (evalDigits 10 rev.reverse) (k - rev.reverse.length) := by
      rw [hlen_out]
      apply hto_interval
      · have hsub_add : (mant2 - minus2) * 10 ^ (t - 1) + minus2 * 10 ^ (t - 1) =
            mant2 * 10 ^ (t - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        cases hinc : d.inclusive
        · simp only [hinc, Bool.false_eq_true, ite_false] at hdown_ineq ⊢
          omega
        · simp only [hinc, ite_true] at hdown_ineq ⊢
          omega
      · have hlt : evalDigits 10 rev.reverse * scale1 < (mant2 + plus2) * 10 ^ (t - 1) := by
          have h1 : mant2 * 10 ^ (t - 1) < (mant2 + plus2) * 10 ^ (t - 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          omega
        cases d.inclusive <;> simp <;> omega
    have hin_weak : InDecodedInterval d false (evalDigits 10 rev.reverse) (k - rev.reverse.length) := by
      cases hinc : d.inclusive
      · rw [hinc] at hin; exact inDecodedInterval_weaken hin
      · rw [hinc] at hin; exact hin
    have hexp_le : k ≤ 309 :=
      exp_le_309_of_inDecodedInterval hv.hhi_max hne_out hhead_out hin_weak
    exact ⟨hne_out, hdigs_out, hhead_out, by rw [hlen_out]; exact ht_le17, hexp_le,
      by rw [hlen_out]; exact ht_324, hin, fun hint => by rw [hlen_out]; exact hint_t_le hint⟩

end VerifiedLibraries.RustStd.Pure.Float

end
