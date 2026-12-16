/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTables
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps

/-!
# Core Rational-to-Binary64 Semantics (`Dec2FltCore`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. `DecFloatLit`: structured representation of valid decimal float strings
     (`[+-]? (intDs ('.' fracDs)? | '.' fracDs) ([eE] [+-]? expDs)?`, length `≤ 2 ^ 28`).
  2. `ratToF64`: exact scale-invariant positive rational-to-binary64 RNE conversion (`ratLog2`,
     `scaleByPow2`, `rneQuot`, `packF64FromRounded`).
  3. Uniqueness & scale-invariance lemmas (`isRatLog2_*`, `isRneQuot_*`, `ratToF64_scale`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Valid Decimal Float Literals (`DecFloatLit`) -/

inductive SignChar where
  | none
  | plus
  | minus
  deriving DecidableEq, Repr

@[expose] def SignChar.bytes : SignChar → List (BitVec 8)
  | .none  => []
  | .plus  => [0x2b#8]
  | .minus => [0x2d#8]

structure DecFloatExp where
  upper  : Bool
  sign   : SignChar
  digits : List Nat
  deriving DecidableEq, Repr

@[expose] def DecFloatExp.bytes (e : DecFloatExp) : List (BitVec 8) :=
  [if e.upper then 0x45#8 else 0x65#8] ++ e.sign.bytes ++
    e.digits.map (fun d => BitVec.ofNat 8 (0x30 + d))

/-- Structured decimal float string `[+-]? (intDs ('.' fracDs)? | '.' fracDs) ([eE] [+-]? expDs)?`
    with length `bytes.length ≤ 2 ^ 28`. -/
structure DecFloatLit where
  sign   : SignChar
  intDs  : List Nat
  hasDot : Bool
  fracDs : List Nat
  exp    : Option DecFloatExp
  deriving DecidableEq, Repr

@[expose] def DecFloatLit.bytes (lit : DecFloatLit) : List (BitVec 8) :=
  lit.sign.bytes ++
  lit.intDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++
  (if lit.hasDot then [0x2e#8] ++ lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) else []) ++
  (match lit.exp with | none => [] | some e => e.bytes)

@[expose] def DecFloatLit.isNeg (lit : DecFloatLit) : Bool := lit.sign == .minus

@[expose] def DecFloatLit.sig (lit : DecFloatLit) : Nat := decDigitsVal (lit.intDs ++ lit.fracDs)

@[expose] def DecFloatLit.fracLen (lit : DecFloatLit) : Nat := lit.fracDs.length

@[expose] def DecFloatLit.expVal (lit : DecFloatLit) : Int :=
  match lit.exp with
  | none => 0
  | some e =>
    let em : Int := (decDigitsVal e.digits : Int)
    if e.sign == .minus then -em else em

@[expose] def DecFloatLit.decExp (lit : DecFloatLit) : Int :=
  lit.expVal - (lit.fracLen : Int)

structure DecFloatLit.Valid (lit : DecFloatLit) : Prop where
  digits_ne  : lit.intDs ≠ [] ∨ lit.fracDs ≠ []
  int_lt10   : ∀ d ∈ lit.intDs, d < 10
  frac_lt10  : ∀ d ∈ lit.fracDs, d < 10
  frac_nodot : lit.hasDot = false → lit.fracDs = []
  /-- Any scientific exponent has non-empty base-10 digits; if its magnitude reaches
      `core::num::dec2flt`'s `0x10000` saturation threshold, the mantissa digit count
      is capped at `60000` so the saturated exponent cannot be cancelled by digit count. -/
  exp_valid  : ∀ e, lit.exp = some e →
    e.digits ≠ [] ∧ (∀ d ∈ e.digits, d < 10) ∧
    (0x10000 ≤ decDigitsVal e.digits → lit.intDs.length + lit.fracDs.length ≤ 60000)
  len_le     : lit.bytes.length ≤ 2 ^ 28

/-! ## 2. Exact Positive Rational-to-Binary64 RNE (`ratToF64`) -/

/-- Exact floor binary logarithm `⌊log₂(num / den)⌋` for `num > 0, den > 0`. -/
@[expose] def ratLog2 (num den : Nat) : Int :=
  let k : Int := (Nat.log2 num : Int) - (Nat.log2 den : Int)
  let gePow2 : Bool :=
    if k ≥ 0 then num ≥ den <<< k.toNat
    else (num <<< (-k).toNat) ≥ den
  if gePow2 then k else k - 1

/-- Scale `(num, den)` by `2^(-shift)` to obtain `(p, rDen)` with `p / rDen = (num / den) / 2^shift`. -/
@[expose] def scaleByPow2 (num den : Nat) (shift : Int) : Nat × Nat :=
  if shift ≥ 0 then (num, den <<< shift.toNat)
  else (num <<< (-shift).toNat, den)

/-- IEEE-754 RNE quotient of `p / rDen`. -/
@[expose] def rneQuot (p rDen : Nat) : Nat :=
  let q0 := p / rDen
  let rem := p % rDen
  if (2 * rem > rDen) || (2 * rem == rDen && q0 % 2 == 1) then q0 + 1 else q0

/-- Pack `(neg, e2, q)` into a binary64 `BitVec 64` (matching `decToF64`). -/
@[expose] def packF64FromRounded (neg : Bool) (e2 : Int) (q : Nat) : BitVec 64 :=
  let sign : BitVec 64 := if neg then 0x8000000000000000#64 else 0#64
  if e2 < -1022 then
    if q == (1 <<< 52) then sign ||| (1#64 <<< 52)
    else sign ||| BitVec.ofNat 64 q
  else
    let (expBiased, sig) :=
      if q == (1 <<< 53) then ((e2 + 1024).toNat, 0)
      else ((e2 + 1023).toNat, q - (1 <<< 52))
    if expBiased ≥ 2047 then sign ||| f64PosInf
    else sign ||| (BitVec.ofNat 64 expBiased <<< 52) ||| BitVec.ofNat 64 sig

/-- Pure positive rational-to-binary64 RNE conversion (`num > 0, den > 0`). -/
@[expose] def ratToF64 (neg : Bool) (num den : Nat) : BitVec 64 :=
  let e2 := ratLog2 num den
  let shift := max (-1074) (e2 - 52)
  let (p, rDen) := scaleByPow2 num den shift
  packF64FromRounded neg e2 (rneQuot p rDen)

/-! ## 3. Uniqueness & Scale Invariance -/

/-- Specification predicate `IsRatLog2 num den e2`: `2^e2 ≤ num / den < 2^(e2 + 1)`. -/
@[expose] def IsRatLog2 (num den : Nat) (e2 : Int) : Prop :=
  if e2 ≥ 0 then den * 2 ^ e2.toNat ≤ num ∧ num < den * 2 ^ (e2.toNat + 1)
  else den ≤ num * 2 ^ (-e2).toNat ∧ num * 2 ^ ((-e2).toNat - 1) < den

theorem isRatLog2_ratLog2 {num den : Nat} (hn : 0 < num) (hd : 0 < den) :
    IsRatLog2 num den (ratLog2 num den) := by
  have hn_ne : num ≠ 0 := Nat.ne_of_gt hn
  have hd_ne : den ≠ 0 := Nat.ne_of_gt hd
  have h1 := two_pow_log2_le hn_ne
  have h2 := lt_two_pow_log2_succ hn_ne
  have h3 := two_pow_log2_le hd_ne
  have h4 := lt_two_pow_log2_succ hd_ne
  let k : Int := (Nat.log2 num : Int) - (Nat.log2 den : Int)
  by_cases hk : k ≥ 0
  · by_cases hge : den * 2 ^ k.toNat ≤ num
    · have hrat : ratLog2 num den = k := by
        unfold ratLog2
        have hge' : decide (num ≥ den * 2 ^ k.toNat) = true := decide_eq_true (by omega)
        simp only [k, hk, ↓reduceIte, Nat.shiftLeft_eq] at hge' ⊢
        simp only [hge', ↓reduceIte]
      rw [hrat]; unfold IsRatLog2; simp only [hk, ↓reduceIte]
      refine ⟨hge, ?_⟩
      calc num < 2 ^ (Nat.log2 num + 1) := h2
        _ = 2 ^ Nat.log2 den * 2 ^ (k.toNat + 1) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ den * 2 ^ (k.toNat + 1) := Nat.mul_le_mul_right _ h3
    · have hrat : ratLog2 num den = k - 1 := by
        unfold ratLog2
        have hge' : decide (num ≥ den * 2 ^ k.toNat) = false := decide_eq_false (by omega)
        simp only [k, hk, ↓reduceIte, Nat.shiftLeft_eq] at hge' ⊢
        simp only [hge', Bool.false_eq_true, ↓reduceIte]
      rw [hrat]; unfold IsRatLog2
      by_cases hk1 : k - 1 ≥ 0
      · simp only [hk1, ↓reduceIte]
        have heq : (k - 1).toNat + 1 = k.toNat := by omega
        rw [heq]
        refine ⟨?_, by omega⟩
        have hlt : den * 2 ^ (k - 1).toNat < 2 ^ (Nat.log2 den + 1) * 2 ^ (k - 1).toNat :=
          Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (by decide))
        have hpow : 2 ^ (Nat.log2 den + 1) * 2 ^ (k - 1).toNat = 2 ^ Nat.log2 num := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      · simp only [hk1, ↓reduceIte]
        have hk0 : k = 0 := by omega
        have h1eq : (-(k - 1)).toNat = 1 := by omega
        rw [h1eq]
        have hlt : den < 2 ^ (Nat.log2 den + 1) := h4
        have hln : Nat.log2 num = Nat.log2 den := by omega
        rw [← hln] at hlt
        simp only [Nat.pow_one] at hge ⊢
        have h2n : 2 ^ (Nat.log2 num + 1) = 2 ^ Nat.log2 num * 2 := Nat.pow_succ _ _
        have hge0 : ¬(den ≤ num) := by simpa [hk0] using hge
        omega
  · by_cases hge : den ≤ num * 2 ^ (-k).toNat
    · have hrat : ratLog2 num den = k := by
        unfold ratLog2
        have hge' : decide (num * 2 ^ (-k).toNat ≥ den) = true := decide_eq_true (by omega)
        simp only [k, hk, ↓reduceIte, Nat.shiftLeft_eq] at hge' ⊢
        simp only [hge', ↓reduceIte]
      rw [hrat]; unfold IsRatLog2; simp only [hk, ↓reduceIte]
      refine ⟨hge, ?_⟩
      have hlt : num * 2 ^ ((-k).toNat - 1) < 2 ^ (Nat.log2 num + 1) * 2 ^ ((-k).toNat - 1) :=
        Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
      have hpow : 2 ^ (Nat.log2 num + 1) * 2 ^ ((-k).toNat - 1) = 2 ^ Nat.log2 den := by
        rw [← Nat.pow_add]; congr 1; omega
      omega
    · have hrat : ratLog2 num den = k - 1 := by
        unfold ratLog2
        have hge' : decide (num * 2 ^ (-k).toNat ≥ den) = false := decide_eq_false (by omega)
        simp only [k, hk, ↓reduceIte, Nat.shiftLeft_eq] at hge' ⊢
        simp only [hge', Bool.false_eq_true, ↓reduceIte]
      rw [hrat]; unfold IsRatLog2
      have hk1 : ¬(k - 1 ≥ 0) := by omega
      simp only [hk1, ↓reduceIte]
      have hsub : (-(k - 1)).toNat - 1 = (-k).toNat := by omega
      rw [hsub]
      refine ⟨?_, by omega⟩
      have hpow : 2 ^ (Nat.log2 den + 1) = 2 ^ Nat.log2 num * 2 ^ (-(k - 1)).toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      have hmul : 2 ^ Nat.log2 num * 2 ^ (-(k - 1)).toNat ≤ num * 2 ^ (-(k - 1)).toNat :=
        Nat.mul_le_mul_right _ h1
      omega

theorem isRatLog2_unique {num den : Nat} {e1 e2 : Int}
    (h1 : IsRatLog2 num den e1) (h2 : IsRatLog2 num den e2) : e1 = e2 := by
  have aux : ∀ a b : Int, IsRatLog2 num den a → IsRatLog2 num den b → a < b → False := by
    intro a b ha hb hab
    unfold IsRatLog2 at ha hb
    by_cases ha0 : a ≥ 0
    · have hb0 : b ≥ 0 := by omega
      simp only [ha0, ↓reduceIte] at ha; simp only [hb0, ↓reduceIte] at hb
      have hpow : 2 ^ (a.toNat + 1) ≤ 2 ^ b.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul_left den hpow
      omega
    · by_cases hb0 : b ≥ 0
      · simp only [ha0, ↓reduceIte] at ha; simp only [hb0, ↓reduceIte] at hb
        have h1 : num ≤ num * 2 ^ ((-a).toNat - 1) :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        have h2 : den ≤ den * 2 ^ b.toNat :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        omega
      · simp only [ha0, ↓reduceIte] at ha; simp only [hb0, ↓reduceIte] at hb
        have hpow : 2 ^ (-b).toNat ≤ 2 ^ ((-a).toNat - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul := Nat.mul_le_mul_left num hpow
        omega
  by_cases hlt : e1 < e2
  · exact False.elim (aux e1 e2 h1 h2 hlt)
  · by_cases hgt : e2 < e1
    · exact False.elim (aux e2 e1 h2 h1 hgt)
    · omega

theorem ratLog2_eq_of_isRatLog2 {num den : Nat} {e2 : Int} (hn : 0 < num) (hd : 0 < den)
    (h : IsRatLog2 num den e2) : ratLog2 num den = e2 :=
  isRatLog2_unique (isRatLog2_ratLog2 hn hd) h

theorem ratLog2_scale {num den c : Nat} (hn : 0 < num) (hd : 0 < den) (hc : 0 < c) :
    ratLog2 (num * c) (den * c) = ratLog2 num den := by
  apply ratLog2_eq_of_isRatLog2 (Nat.mul_pos hn hc) (Nat.mul_pos hd hc)
  have h := isRatLog2_ratLog2 hn hd
  unfold IsRatLog2 at h ⊢
  by_cases he : ratLog2 num den ≥ 0
  · simp only [he, ↓reduceIte] at h ⊢
    exact ⟨by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right c h.1,
           by rw [Nat.mul_right_comm]; exact Nat.mul_lt_mul_of_pos_right h.2 hc⟩
  · simp only [he, ↓reduceIte] at h ⊢
    exact ⟨by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right c h.1,
           by rw [Nat.mul_right_comm]; exact Nat.mul_lt_mul_of_pos_right h.2 hc⟩

/-- Characterization of `rneQuot p rDen`: `IsRneQuot p rDen q`. -/
@[expose] def IsRneQuot (p rDen q : Nat) : Prop :=
  if q = 0 then 2 * p ≤ rDen
  else if q % 2 = 0 then (2 * q - 1) * rDen ≤ 2 * p ∧ 2 * p ≤ (2 * q + 1) * rDen
  else (2 * q - 1) * rDen < 2 * p ∧ 2 * p < (2 * q + 1) * rDen

theorem isRneQuot_rneQuot {p rDen : Nat} (hr : 0 < rDen) :
    IsRneQuot p rDen (rneQuot p rDen) := by
  unfold rneQuot IsRneQuot
  have hdm := Nat.div_add_mod p rDen
  have hml := Nat.mod_lt p hr
  have hcomm : p / rDen * rDen = rDen * (p / rDen) := Nat.mul_comm _ _
  by_cases hru : (2 * (p % rDen) > rDen) || (2 * (p % rDen) == rDen && p / rDen % 2 == 1)
  · simp only [hru, ↓reduceIte]
    have hne0 : ¬(p / rDen + 1 = 0) := Nat.succ_ne_zero _
    simp only [hne0, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hru
    have h1 : (2 * (p / rDen + 1) - 1) * rDen = 2 * (rDen * (p / rDen)) + rDen := by
      rw [show 2 * (p / rDen + 1) - 1 = 2 * (p / rDen) + 1 by omega, Nat.add_mul, Nat.one_mul,
          Nat.mul_assoc, hcomm]
    have h2 : (2 * (p / rDen + 1) + 1) * rDen = 2 * (rDen * (p / rDen)) + 3 * rDen := by
      rw [show 2 * (p / rDen + 1) + 1 = 2 * (p / rDen) + 3 by omega, Nat.add_mul,
          Nat.mul_assoc, hcomm]
    by_cases hev : (p / rDen + 1) % 2 = 0
    · simp only [hev, ↓reduceIte]
      rcases hru with hgt | ⟨heq, _⟩ <;> omega
    · simp only [hev, ↓reduceIte]
      have hgt : 2 * (p % rDen) > rDen := by
        rcases hru with h | ⟨_, hodd⟩
        · exact h
        · omega
      omega
  · simp only [hru, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_and] at hru
    by_cases h0 : p / rDen = 0
    · simp only [h0, ↓reduceIte]; rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; omega
    · simp only [h0, ↓reduceIte]
      have h1 : (2 * (p / rDen) - 1) * rDen + rDen = 2 * (rDen * (p / rDen)) := by
        have : 2 * (p / rDen) - 1 + 1 = 2 * (p / rDen) := by omega
        calc (2 * (p / rDen) - 1) * rDen + rDen = (2 * (p / rDen) - 1 + 1) * rDen := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = 2 * (rDen * (p / rDen)) := by rw [this, Nat.mul_assoc, hcomm]
      have h2 : (2 * (p / rDen) + 1) * rDen = 2 * (rDen * (p / rDen)) + rDen := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, hcomm]
      by_cases hev : (p / rDen) % 2 = 0
      · simp only [hev, ↓reduceIte]; omega
      · simp only [hev, ↓reduceIte]
        have hlt : 2 * (p % rDen) < rDen := by
          have hle : 2 * (p % rDen) ≤ rDen := by omega
          have hne : 2 * (p % rDen) ≠ rDen := fun heq => (hru.2 heq) (by omega)
          omega
        omega

theorem isRneQuot_unique {p rDen q1 q2 : Nat} (hr : 0 < rDen)
    (h1 : IsRneQuot p rDen q1) (h2 : IsRneQuot p rDen q2) : q1 = q2 := by
  have aux : ∀ a b, IsRneQuot p rDen a → IsRneQuot p rDen b → a < b → False := by
    intro a b ha hb hab
    unfold IsRneQuot at ha hb
    have hb0 : b ≠ 0 := by omega
    simp only [hb0, ↓reduceIte] at hb
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte] at ha
      have hge1 : 1 ≤ 2 * b - 1 := by omega
      have hmul : rDen ≤ (2 * b - 1) * rDen := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right rDen hge1
      by_cases hbev : b % 2 = 0
      · simp only [hbev, ↓reduceIte] at hb
        have hmul3 : 3 * rDen ≤ (2 * b - 1) * rDen := Nat.mul_le_mul_right rDen (by omega)
        omega
      · simp only [hbev, ↓reduceIte] at hb; omega
    · simp only [ha0, ↓reduceIte] at ha
      by_cases hdiff : a + 1 = b
      · subst hdiff
        rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega] at hb
        by_cases haev : a % 2 = 0
        · have hbev : ¬((a + 1) % 2 = 0) := by omega
          simp only [haev, ↓reduceIte] at ha; simp only [hbev, ↓reduceIte] at hb; omega
        · have hbev : (a + 1) % 2 = 0 := by omega
          simp only [haev, ↓reduceIte] at ha; simp only [hbev, ↓reduceIte] at hb; omega
      · have hmul : (2 * a + 1) * rDen < (2 * b - 1) * rDen :=
          Nat.mul_lt_mul_of_pos_right (by omega) hr
        by_cases haev : a % 2 = 0 <;> by_cases hbev : b % 2 = 0 <;>
          simp only [haev, hbev, ↓reduceIte] at ha hb <;> omega
  by_cases hlt : q1 < q2
  · exact False.elim (aux q1 q2 h1 h2 hlt)
  · by_cases hgt : q2 < q1
    · exact False.elim (aux q2 q1 h2 h1 hgt)
    · omega

theorem rneQuot_eq_of_isRneQuot {p rDen q : Nat} (hr : 0 < rDen) (h : IsRneQuot p rDen q) :
    rneQuot p rDen = q :=
  isRneQuot_unique hr (isRneQuot_rneQuot hr) h

theorem rneQuot_scale {p rDen c : Nat} (hr : 0 < rDen) (hc : 0 < c) :
    rneQuot (p * c) (rDen * c) = rneQuot p rDen := by
  apply rneQuot_eq_of_isRneQuot (Nat.mul_pos hr hc)
  have h := isRneQuot_rneQuot (p := p) hr
  unfold IsRneQuot at h ⊢
  by_cases h0 : rneQuot p rDen = 0
  · simp only [h0, ↓reduceIte] at h ⊢
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right c h
  · simp only [h0, ↓reduceIte] at h ⊢
    by_cases hev : rneQuot p rDen % 2 = 0
    · simp only [hev, ↓reduceIte] at h ⊢
      exact ⟨by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right c h.1,
             by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right c h.2⟩
    · simp only [hev, ↓reduceIte] at h ⊢
      exact ⟨by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h.1 hc,
             by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h.2 hc⟩

theorem ratToF64_scale (neg : Bool) {num den c : Nat} (hn : 0 < num) (hd : 0 < den) (hc : 0 < c) :
    ratToF64 neg (num * c) (den * c) = ratToF64 neg num den := by
  unfold ratToF64
  rw [ratLog2_scale hn hd hc]
  unfold scaleByPow2
  by_cases hs : max (-1074) (ratLog2 num den - 52) ≥ 0
  · simp only [hs, ↓reduceIte, Nat.shiftLeft_eq]
    rw [Nat.mul_right_comm den c]
    exact congrArg (packF64FromRounded neg _) (rneQuot_scale (Nat.mul_pos hd (Nat.pow_pos (by decide))) hc)
  · simp only [hs, ↓reduceIte, Nat.shiftLeft_eq]
    rw [Nat.mul_right_comm num c]
    exact congrArg (packF64FromRounded neg _) (rneQuot_scale hd hc)

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
