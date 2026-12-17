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
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltMono

/-!
# Eisel-Lemire Algorithm Soundness (`Dec2FltLemire`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. `pureComputeFloat`: bit-exact model of `core::num::dec2flt::lemire::compute_float::<f64>`.
  2. `pureComputeFloat_sound`: whenever `pureComputeFloat q w` succeeds (`bexp.msb = false`),
     `packLemireResult (pureComputeFloat q w) = decToF64 false w q`.
  3. `pureComputeFloat_sandwich`: `many_digits` interval-sandwich soundness via `decToF64_mono`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-- Pure model of Rust `core::num::dec2flt::lemire::compute_float::<f64>`.
    Returns `(mantissa, biasedExp)` where `biasedExp = 0xffffffff#32` (`msb = true`) signals
    bailout to the `DecimalSeq` fallback. -/
@[expose] def pureComputeFloat (q : Int) (w : Nat) : BitVec 64 × BitVec 32 :=
  if q < -342 ∨ w == 0 then
    (0#64, 0#32)
  else if q > 308 then
    (0#64, 0x7ff#32)
  else
    let lz : Nat := 63 - Nat.log2 w
    let wNorm : Nat := w * 2 ^ lz
    let entry := powerOfFive128 (q + 342).toNat
    let vHi : Nat := entry.1.toNat
    let vLo : Nat := entry.2.toNat
    let prod0 : Nat := vHi * wNorm
    let upper0 : Nat := prod0 / 2 ^ 64
    let lower0 : Nat := prod0 % 2 ^ 64
    let (upper, lower) :=
      if upper0 % 512 == 511 then
        let prod1 : Nat := (vLo * wNorm) / 2 ^ 64
        let s : Nat := lower0 + prod1
        (upper0 + s / 2 ^ 64, s % 2 ^ 64)
      else
        (upper0, lower0)
    if (q < -27 ∨ q > 55) ∧ lower == 2 ^ 64 - 1 then
      (0#64, 0xffffffff#32)
    else
      let upperbit : Nat := upper / 2 ^ 63
      let e2 : Int := (upperbit : Int) - (lz : Int) + Int.ediv (217706 * q) 65536 + 63
      let shift : Nat := upperbit + 9
      let m0 : Nat := upper / 2 ^ shift
      if e2 < -1022 then
        if e2 < -1085 then
          (0#64, 0#32)
        else
          let sh : Nat := (-1022 - e2).toNat
          let m1 : Nat := m0 / 2 ^ sh
          let m2 : Nat := m1 + m1 % 2
          let mant : Nat := m2 / 2
          let bexp : BitVec 32 := if m2 ≥ 2 ^ 53 then 1#32 else 0#32
          (BitVec.ofNat 64 mant, bexp)
      else
        let m1 : Nat :=
          if m0 * 2 ^ shift == upper ∧ m0 % 4 == 1 ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23 then
            m0 - 1
          else
            m0
        let m2 : Nat := m1 + m1 % 2
        let carry : Bool := decide (m2 ≥ 2 ^ 54)
        let bexpNat : Nat := (e2 + if carry then 1024 else 1023).toNat
        if bexpNat > 2046 then
          (0#64, 0x7ff#32)
        else
          let mant : BitVec 64 := if carry then 0#64 else BitVec.ofNat 64 (m2 / 2 - 2 ^ 52)
          (mant, BitVec.ofNat 32 bexpNat)

/-- Pack `(mant, bexp)` matching `<f64 as FromStr>::from_str`. -/
@[expose] def packLemireResult (res : BitVec 64 × BitVec 32) : BitVec 64 :=
  (BitVec.zeroExtend 64 res.2 <<< 52) ||| res.1

/-! ## 1. Early-Exit Bounds (`q < -342` and `q > 308`) -/

private theorem decToF64_tiny_neg_exp {w : Nat} {q : Int} (hw1 : 0 < w) (hw2 : w < 2 ^ 64)
    (hq : q < -342) : decToF64 false w q = 0#64 := by
  rw [decToF64_eq_ratToF64 false hw1 q]
  have hneg : ¬(q ≥ 0) := by omega
  simp only [hneg, ↓reduceIte]
  let n := (-q).toNat
  have hn : 343 ≤ n := by omega
  have h10pos : 0 < 10 ^ n := @Nat.pow_pos 10 n (by decide)
  have h10_ge : 10 ^ 343 ≤ 10 ^ n := @Nat.pow_le_pow_right 10 (by decide) 343 n hn
  have h2_1139 : 2 * (2 ^ 64 * 2 ^ 1074) < 10 ^ 343 := by decide +kernel
  have hmul_lt : 2 * (w * 2 ^ 1074) < 10 ^ n := by
    have h1 := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right hw2 (@Nat.pow_pos 2 1074 (by decide))) (by decide : 0 < 2)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_of_lt h2_1139) h10_ge)
  have hlog_lt : ratLog2 w (10 ^ n) < -1022 := by
    have hle := isRatLog2_ratLog2 hw1 h10pos
    by_cases hge : ratLog2 w (10 ^ n) ≥ -1022
    · exfalso
      unfold IsRatLog2 at hle
      by_cases h0 : ratLog2 w (10 ^ n) ≥ 0
      · simp only [h0, ↓reduceIte] at hle
        have h1 : 10 ^ n ≤ w := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hle.1
        have h2 : w < 2 * (w * 2 ^ 1074) := by
          have h2p : 1 < 2 ^ 1074 := by decide +kernel
          have := Nat.mul_lt_mul_of_pos_left h2p hw1
          rw [Nat.mul_one] at this
          exact Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ (by decide))
        exact absurd (Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 hmul_lt)) (Nat.lt_irrefl _)
      · simp only [h0, ↓reduceIte] at hle
        have hpow : 2 ^ (-ratLog2 w (10 ^ n)).toNat ≤ 2 ^ 1074 :=
          @Nat.pow_le_pow_right 2 (by decide) _ 1074 (by omega)
        have h1 : 10 ^ n ≤ w * 2 ^ 1074 := Nat.le_trans hle.1 (Nat.mul_le_mul_left w hpow)
        exact absurd (Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hmul_lt))
          (Nat.lt_irrefl _)
    · omega
  unfold ratToF64
  dsimp only
  rw [show max (-1074) (ratLog2 w (10 ^ n) - 52) = -1074 by omega]
  unfold scaleByPow2
  have hneg1074 : ¬((-1074 : Int) ≥ 0) := by decide
  simp only [hneg1074, ↓reduceIte]
  rw [Nat.shiftLeft_eq]
  have h1074_eq : (-(-1074 : Int)).toNat = 1074 := by decide
  rw [h1074_eq]
  have hrne0 : rneQuot (w * 2 ^ 1074) (10 ^ n) = 0 := by
    apply rneQuot_eq_of_isRneQuot h10pos
    unfold IsRneQuot; simp only [↓reduceIte]
    exact Nat.le_of_lt hmul_lt
  rw [hrne0]
  unfold packF64FromRounded
  have hlog_lt' : ratLog2 w (10 ^ (-q).toNat) < -1022 := hlog_lt
  simp only [Bool.false_eq_true, ↓reduceIte, hlog_lt', BitVec.zero_or]
  decide

private theorem decToF64_huge_pos_exp {w : Nat} {q : Int} (hw1 : 0 < w) (hq : q > 308) :
    decToF64 false w q = f64PosInf := by
  rw [decToF64_eq_ratToF64 false hw1 q]
  have hpos : q ≥ 0 := by omega
  simp only [hpos, ↓reduceIte]
  have hq309 : 309 ≤ q.toNat := by omega
  have h10_ge : 10 ^ 309 ≤ 10 ^ q.toNat := @Nat.pow_le_pow_right 10 (by decide) 309 q.toNat hq309
  have h2_1024 : 2 ^ 1024 < 10 ^ 309 := by decide +kernel
  have hge_1024 : 2 ^ 1024 ≤ w * 10 ^ q.toNat :=
    Nat.le_trans (Nat.le_of_lt h2_1024) (Nat.le_trans h10_ge (Nat.le_mul_of_pos_left _ hw1))
  have hlog_ge : 1024 ≤ ratLog2 (w * 10 ^ q.toNat) 1 := by
    have h1 := isRatLog2_ratLog2 (Nat.mul_pos hw1 (@Nat.pow_pos 10 q.toNat (by decide))) (by decide : 0 < 1)
    by_cases hlt : ratLog2 (w * 10 ^ q.toNat) 1 < 1024
    · exfalso
      unfold IsRatLog2 at h1
      by_cases h0 : ratLog2 (w * 10 ^ q.toNat) 1 ≥ 0
      · simp only [h0, ↓reduceIte, Nat.one_mul] at h1
        have hpow : 2 ^ ((ratLog2 (w * 10 ^ q.toNat) 1).toNat + 1) ≤ 2 ^ 1024 :=
          @Nat.pow_le_pow_right 2 (by decide) _ 1024 (by omega)
        exact absurd (Nat.lt_of_lt_of_le h1.2 hpow) (Nat.not_lt_of_ge hge_1024)
      · simp only [h0, ↓reduceIte] at h1
        have h2p : 0 < 2 ^ ((-ratLog2 (w * 10 ^ q.toNat) 1).toNat - 1) := Nat.pow_pos (by decide)
        have hlt1 : w * 10 ^ q.toNat < 1 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h2p) h1.2
        have hpos1024 : 1 ≤ 2 ^ 1024 := @Nat.pow_pos 2 1024 (by decide)
        exact absurd (Nat.le_trans hpos1024 hge_1024) (Nat.not_le_of_gt hlt1)
    · omega
  unfold ratToF64 packF64FromRounded
  have hnot_sub : ¬(ratLog2 (w * 10 ^ q.toNat) 1 < -1022) := by omega
  have hovf1 : (ratLog2 (w * 10 ^ q.toNat) 1 + 1024).toNat ≥ 2047 := by omega
  have hovf2 : (ratLog2 (w * 10 ^ q.toNat) 1 + 1023).toNat ≥ 2047 := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, hnot_sub]
  split
  · simp only []
  · simp only []

/-! ## 2. Scaled Rational Interval & Exact-Tie Helpers -/

private def InScaledInterval (num den : Nat) (s : Int) (lo hi : Nat) : Prop :=
  if s ≥ 0 then
    lo * den ≤ num * 2 ^ s.toNat ∧ num * 2 ^ s.toNat < hi * den
  else
    lo * (den * 2 ^ (-s).toNat) ≤ num ∧ num < hi * (den * 2 ^ (-s).toNat)

private def EqScaled (num den : Nat) (s : Int) (val : Nat) : Prop :=
  if s ≥ 0 then
    num * 2 ^ s.toNat = val * den
  else
    num = val * (den * 2 ^ (-s).toNat)

private theorem inScaledInterval_mono {num den lo1 hi1 lo2 hi2 : Nat} {s : Int}
    (h : InScaledInterval num den s lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    InScaledInterval num den s lo2 hi2 := by
  unfold InScaledInterval at h ⊢
  by_cases hs : s ≥ 0 <;> simp only [hs, ↓reduceIte] at h ⊢
  · exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hlo) h.1,
           Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_right _ hhi)⟩
  · exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hlo) h.1,
           Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_right _ hhi)⟩

private theorem ratLog2_of_scaled {num den m0 shift : Nat} {s : Int}
    (hnum : 0 < num) (hden : 0 < den)
    (hm_lo : 2 ^ 53 ≤ m0) (hm_hi : m0 < 2 ^ 54)
    (hI : InScaledInterval num den s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift))) :
    ratLog2 num den = (117 + shift : Int) - s := by
  have hlo : 2 ^ (117 + shift) ≤ m0 * 2 ^ (64 + shift) := by
    rw [show 117 + shift = 53 + (64 + shift) by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hm_lo
  have hhi : (m0 + 1) * 2 ^ (64 + shift) ≤ 2 ^ (118 + shift) := by
    rw [show 118 + shift = 54 + (64 + shift) by omega, Nat.pow_add 2 54]
    exact Nat.mul_le_mul_right _ (show m0 + 1 ≤ 2 ^ 54 by omega)
  have hI' := inScaledInterval_mono hI hlo hhi
  apply ratLog2_eq_of_isRatLog2 hnum hden
  unfold IsRatLog2
  unfold InScaledInterval at hI'
  by_cases hs : s ≥ 0 <;> simp only [hs, ↓reduceIte] at hI'
  · by_cases he : (117 + shift : Int) - s ≥ 0
    · simp only [he, ↓reduceIte]
      have hp1 : 117 + shift = ((117 + shift : Int) - s).toNat + s.toNat := by omega
      have hp2 : 118 + shift = (((117 + shift : Int) - s).toNat + 1) + s.toNat := by omega
      have hpos : 0 < 2 ^ s.toNat := Nat.pow_pos (by decide)
      constructor
      · have h1 := hI'.1
        rw [hp1, Nat.pow_add, Nat.mul_right_comm, Nat.mul_comm (2 ^ _)] at h1
        exact Nat.le_of_mul_le_mul_right h1 hpos
      · have h2 := hI'.2
        rw [hp2, Nat.pow_add, Nat.mul_right_comm, Nat.mul_comm (2 ^ _)] at h2
        exact Nat.lt_of_mul_lt_mul_right h2
    · simp only [he, ↓reduceIte]
      have hp1 : s.toNat = (117 + shift) + (-((117 + shift : Int) - s)).toNat := by omega
      have hp2 : s.toNat = (118 + shift) + ((-((117 + shift : Int) - s)).toNat - 1) := by omega
      constructor
      · have h1 := hI'.1
        rw [hp1, Nat.pow_add 2 (117 + shift), ← Nat.mul_assoc, Nat.mul_right_comm num, Nat.mul_comm (2 ^ (117 + shift))] at h1
        exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide))
      · have h2 := hI'.2
        rw [hp2, Nat.pow_add 2 (118 + shift), ← Nat.mul_assoc, Nat.mul_right_comm num, Nat.mul_comm (2 ^ (118 + shift))] at h2
        exact Nat.lt_of_mul_lt_mul_right h2
  · have he : (117 + shift : Int) - s ≥ 0 := by omega
    simp only [he, ↓reduceIte]
    have hp1 : ((117 + shift : Int) - s).toNat = (117 + shift) + (-s).toNat := by omega
    have hp2 : ((117 + shift : Int) - s).toNat + 1 = (118 + shift) + (-s).toNat := by omega
    rw [hp2, hp1, Nat.pow_add 2 (117 + shift), Nat.pow_add 2 (118 + shift)]
    have hc1 : den * (2 ^ (117 + shift) * 2 ^ (-s).toNat) = 2 ^ (117 + shift) * (den * 2 ^ (-s).toNat) := by
      rw [← Nat.mul_assoc, Nat.mul_comm den, Nat.mul_assoc]
    have hc2 : den * (2 ^ (118 + shift) * 2 ^ (-s).toNat) = 2 ^ (118 + shift) * (den * 2 ^ (-s).toNat) := by
      rw [← Nat.mul_assoc, Nat.mul_comm den, Nat.mul_assoc]
    rw [hc1, hc2]; exact hI'

private theorem rneQuot_of_scaled_half {num den m a : Nat} {s : Int}
    (hI : InScaledInterval num den s (m * 2 ^ (a + 1)) ((m + 1) * 2 ^ (a + 1))) :
    let e : Int := (a + 2 : Int) - s
    let p := (scaleByPow2 num den e).1
    let d := (scaleByPow2 num den e).2
    m * d ≤ 2 * p ∧ 2 * p < (m + 1) * d ∧
    (2 * p = m * d ↔ EqScaled num den s (m * 2 ^ (a + 1))) := by
  dsimp only
  unfold scaleByPow2
  unfold InScaledInterval at hI
  unfold EqScaled
  by_cases hs : s ≥ 0 <;> simp only [hs, ↓reduceIte] at hI ⊢
  · by_cases he : (a + 2 : Int) - s ≥ 0
    · simp only [he, ↓reduceIte, Nat.shiftLeft_eq]
      have hpos : 0 < 2 ^ s.toNat := Nat.pow_pos (by decide)
      have hpow : 2 * 2 ^ (a + 1) = 2 ^ ((a + 2 : Int) - s).toNat * 2 ^ s.toNat := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have h1 : m * (den * 2 ^ ((a + 2 : Int) - s).toNat) * 2 ^ s.toNat ≤ 2 * num * 2 ^ s.toNat := by
        have := Nat.mul_le_mul_left 2 hI.1
        calc m * (den * 2 ^ ((a + 2 : Int) - s).toNat) * 2 ^ s.toNat
            = m * (2 ^ ((a + 2 : Int) - s).toNat * 2 ^ s.toNat) * den := by ac_rfl
          _ = 2 * (m * 2 ^ (a + 1) * den) := by rw [← hpow]; ac_rfl
          _ ≤ 2 * (num * 2 ^ s.toNat) := this
          _ = 2 * num * 2 ^ s.toNat := by ac_rfl
      have h2 : 2 * num * 2 ^ s.toNat < (m + 1) * (den * 2 ^ ((a + 2 : Int) - s).toNat) * 2 ^ s.toNat := by
        have := Nat.mul_lt_mul_of_pos_left hI.2 (by decide : 0 < 2)
        calc 2 * num * 2 ^ s.toNat = 2 * (num * 2 ^ s.toNat) := by ac_rfl
          _ < 2 * ((m + 1) * 2 ^ (a + 1) * den) := this
          _ = (m + 1) * (2 * 2 ^ (a + 1)) * den := by ac_rfl
          _ = (m + 1) * (den * 2 ^ ((a + 2 : Int) - s).toNat) * 2 ^ s.toNat := by rw [hpow]; ac_rfl
      refine ⟨Nat.le_of_mul_le_mul_right h1 hpos, Nat.lt_of_mul_lt_mul_right h2, ?_⟩
      constructor
      · intro heq
        have hmul : 2 * (num * 2 ^ s.toNat) = 2 * (m * 2 ^ (a + 1) * den) := by
          calc 2 * (num * 2 ^ s.toNat) = (2 * num) * 2 ^ s.toNat := by ac_rfl
            _ = (m * (den * 2 ^ ((a + 2 : Int) - s).toNat)) * 2 ^ s.toNat := by rw [heq]
            _ = m * (2 ^ ((a + 2 : Int) - s).toNat * 2 ^ s.toNat) * den := by ac_rfl
            _ = 2 * (m * 2 ^ (a + 1) * den) := by rw [← hpow]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
      · intro heq
        have hmul : 2 * num * 2 ^ s.toNat = m * (den * 2 ^ ((a + 2 : Int) - s).toNat) * 2 ^ s.toNat := by
          calc 2 * num * 2 ^ s.toNat = 2 * (num * 2 ^ s.toNat) := by ac_rfl
            _ = 2 * (m * 2 ^ (a + 1) * den) := by rw [heq]
            _ = m * (2 * 2 ^ (a + 1)) * den := by ac_rfl
            _ = m * (den * 2 ^ ((a + 2 : Int) - s).toNat) * 2 ^ s.toNat := by rw [hpow]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
    · simp only [he, ↓reduceIte, Nat.shiftLeft_eq]
      have hpow : 2 ^ s.toNat = 2 * 2 ^ (a + 1) * 2 ^ (-((a + 2 : Int) - s)).toNat := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ (a + 1) := Nat.pow_pos (by decide)
      have h1 : m * den * 2 ^ (a + 1) ≤ 2 * (num * 2 ^ (-((a + 2 : Int) - s)).toNat) * 2 ^ (a + 1) := by
        calc m * den * 2 ^ (a + 1) = m * 2 ^ (a + 1) * den := by ac_rfl
          _ ≤ num * 2 ^ s.toNat := hI.1
          _ = 2 * (num * 2 ^ (-((a + 2 : Int) - s)).toNat) * 2 ^ (a + 1) := by rw [hpow]; ac_rfl
      have h2 : 2 * (num * 2 ^ (-((a + 2 : Int) - s)).toNat) * 2 ^ (a + 1) < (m + 1) * den * 2 ^ (a + 1) := by
        calc 2 * (num * 2 ^ (-((a + 2 : Int) - s)).toNat) * 2 ^ (a + 1)
            = num * 2 ^ s.toNat := by rw [hpow]; ac_rfl
          _ < (m + 1) * 2 ^ (a + 1) * den := hI.2
          _ = (m + 1) * den * 2 ^ (a + 1) := by ac_rfl
      refine ⟨Nat.le_of_mul_le_mul_right h1 hpos, Nat.lt_of_mul_lt_mul_right h2, ?_⟩
      constructor
      · intro heq
        calc num * 2 ^ s.toNat = 2 * (num * 2 ^ (-((a + 2 : Int) - s)).toNat) * 2 ^ (a + 1) := by rw [hpow]; ac_rfl
          _ = m * den * 2 ^ (a + 1) := by rw [heq]
          _ = m * 2 ^ (a + 1) * den := by ac_rfl
      · intro heq
        have hmul : 2 * (num * 2 ^ (-((a + 2 : Int) - s)).toNat) * 2 ^ (a + 1) = m * den * 2 ^ (a + 1) := by
          calc 2 * (num * 2 ^ (-((a + 2 : Int) - s)).toNat) * 2 ^ (a + 1)
              = num * 2 ^ s.toNat := by rw [hpow]; ac_rfl
            _ = m * 2 ^ (a + 1) * den := heq
            _ = m * den * 2 ^ (a + 1) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · have he : (a + 2 : Int) - s ≥ 0 := by omega
    simp only [he, ↓reduceIte, Nat.shiftLeft_eq]
    have hpow : 2 ^ ((a + 2 : Int) - s).toNat = 2 * 2 ^ (a + 1) * 2 ^ (-s).toNat := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have h1 : m * (den * 2 ^ ((a + 2 : Int) - s).toNat) = 2 * (m * 2 ^ (a + 1) * (den * 2 ^ (-s).toNat)) := by
      rw [hpow]; ac_rfl
    have h2 : (m + 1) * (den * 2 ^ ((a + 2 : Int) - s).toNat) = 2 * ((m + 1) * 2 ^ (a + 1) * (den * 2 ^ (-s).toNat)) := by
      rw [hpow]; ac_rfl
    rw [h1, h2]
    refine ⟨Nat.mul_le_mul_left 2 hI.1, Nat.mul_lt_mul_of_pos_left hI.2 (by decide), ?_⟩
    constructor
    · intro heq; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq
    · intro heq; rw [heq]

private theorem rneQuot_from_half_bits {p d m : Nat} (hd : 0 < d)
    (hlo : m * d ≤ 2 * p) (hhi : 2 * p < (m + 1) * d) :
    rneQuot p d =
      if m % 2 = 0 then m / 2
      else if m % 4 = 1 ∧ 2 * p = m * d then m / 2
      else m / 2 + 1 := by
  have hmod2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod2 with hev | hodd
  · simp only [hev, ↓reduceIte]
    apply rneQuot_eq_of_isRneQuot hd
    unfold IsRneQuot
    have hm : m = 2 * (m / 2) := by omega
    by_cases h0 : m / 2 = 0
    · simp only [h0, ↓reduceIte]
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.zero_add, Nat.one_mul] at hhi; omega
    · simp only [h0, ↓reduceIte]
      have h1 : (2 * (m / 2) - 1) * d < 2 * (m / 2) * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
      have h2 : 2 * p < (2 * (m / 2) + 1) * d := by rwa [← hm]
      have h1' : 2 * (m / 2) * d ≤ 2 * p := by rwa [← hm]
      by_cases h4 : (m / 2) % 2 = 0 <;> simp only [h4, ↓reduceIte] <;> omega
  · have hne0 : ¬(m % 2 = 0) := by omega
    simp only [hne0, ↓reduceIte]
    have hm : m = 2 * (m / 2) + 1 := by omega
    by_cases htie : m % 4 = 1 ∧ 2 * p = m * d
    · simp only [htie, and_self, ↓reduceIte]
      apply rneQuot_eq_of_isRneQuot hd
      unfold IsRneQuot
      have hev_q : (m / 2) % 2 = 0 := by omega
      by_cases h0 : m / 2 = 0
      · simp only [h0, ↓reduceIte]
        have hm1' : m = 1 := by omega
        rw [hm1', Nat.one_mul] at htie; omega
      · simp only [h0, hev_q, ↓reduceIte]
        have hlt : (2 * (m / 2) - 1) * d ≤ (2 * (m / 2) + 1) * d := Nat.mul_le_mul_right d (by omega)
        rw [hm] at htie; omega
    · simp only [htie, ↓reduceIte]
      apply rneQuot_eq_of_isRneQuot hd
      unfold IsRneQuot
      have hne_q : ¬(m / 2 + 1 = 0) := by omega
      simp only [hne_q, ↓reduceIte]
      have h2eq : 2 * (m / 2 + 1) - 1 = m := by omega
      have h2hi : (m + 1) * d < (2 * (m / 2 + 1) + 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
      rw [h2eq]
      by_cases hev_q : (m / 2 + 1) % 2 = 0
      · simp only [hev_q, ↓reduceIte]; omega
      · simp only [hev_q, ↓reduceIte]
        have hm4 : m % 4 = 1 := by omega
        have hstrict : m * d < 2 * p := by
          have : 2 * p ≠ m * d := fun h => htie ⟨hm4, h⟩
          omega
        omega

private theorem upper_gap_of_not_all_ones {upper0 shift : Nat} (hsh : shift = 9 ∨ shift = 10)
    (hne : upper0 % 512 ≠ 511) :
    upper0 + 2 ≤ (upper0 / 2 ^ shift + 1) * 2 ^ shift := by
  rcases hsh with rfl | rfl <;> omega

private theorem odd_mul_two_pow_not_dvd_five_pow {m k a b : Nat}
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ 54) (hk : 24 ≤ k) :
    m * 2 ^ a ≠ 5 ^ k * b := by
  intro heq
  have h5_coprime : Nat.Coprime (5 ^ k) (2 ^ a) :=
    (Nat.Coprime.pow_left k (Nat.Coprime.pow_right a (by decide : Nat.Coprime 5 2)))
  have hdvd : 5 ^ k ∣ m := h5_coprime.dvd_of_dvd_mul_right ⟨b, heq⟩
  have h5_le : 5 ^ k ≤ m := Nat.le_of_dvd hm_pos hdvd
  have h24 : 5 ^ 24 ≤ 5 ^ k := @Nat.pow_le_pow_right 5 (by decide) 24 k hk
  have hgt : 2 ^ 54 < 5 ^ 24 := by decide
  omega

private theorem five_pow_mod_two (t : Nat) : 5 ^ t % 2 = 1 := by
  induction t with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem odd_neg_tie_forces_le4 {m n w a b : Nat}
    (hm_ge : 2 ^ 53 ≤ m) (hm_odd : m % 2 = 1) (hw_lt : w < 2 ^ 64)
    (heq : w * 2 ^ a = m * 5 ^ n * 2 ^ b) : n ≤ 4 := by
  by_cases hn5 : 5 ≤ n
  · exfalso
    by_cases hab : a ≤ b
    · have hp : b = a + (b - a) := by omega
      rw [hp, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm (m * 5 ^ n)] at heq
      have hcancel : w = m * 5 ^ n * 2 ^ (b - a) :=
        Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) heq
      have h5 : 5 ^ 5 ≤ 5 ^ n := @Nat.pow_le_pow_right 5 (by decide) 5 n hn5
      have h1 : 2 ^ 53 * 5 ^ 5 ≤ m * 5 ^ n := Nat.mul_le_mul hm_ge h5
      have h2 : m * 5 ^ n ≤ w := by
        rw [hcancel]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have h3 : 2 ^ 64 < 2 ^ 53 * 5 ^ 5 := by decide
      omega
    · have hp : a = b + (a - b) := by omega
      rw [hp, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm w] at heq
      have hcancel : w * 2 ^ (a - b) = m * 5 ^ n :=
        Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) heq
      have h2dvd : 2 ∣ w * 2 ^ (a - b) := by
        have : a - b = (a - b - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact ⟨w * 2 ^ (a - b - 1), by ac_rfl⟩
      rw [hcancel] at h2dvd
      have hm5odd : (m * 5 ^ n) % 2 = 1 := by rw [Nat.mul_mod, hm_odd, five_pow_mod_two n]
      rcases h2dvd with ⟨t, ht⟩; omega
  · omega

/-! ## 3. Core Eisel-Lemire Product-Interval & Tie Equivalence -/

private theorem lemire_case_pos_exact {w lz qn vHi vLo V prod0 upper lower m0 shift P_exact P_hi : Nat}
    {s : Int}
    (hq55 : qn ≤ 55)
    (hvLo_lt : vLo < 2 ^ 64)
    (hV_eq : V = powerOfFive128Val (qn : Int))
    (hV_rec : vHi * 2 ^ 64 + vLo = V)
    (hP_exact_def : P_exact = w * 2 ^ lz * V)
    (hP_exact_eq : P_exact = prod0 * 2 ^ 64 + vLo * (w * 2 ^ lz))
    (hP_hi_def : P_hi = P_exact / 2 ^ 64)
    (hP_hi_eq : P_hi = prod0 + (vLo * (w * 2 ^ lz)) / 2 ^ 64)
    (hM_cases : upper * 2 ^ 64 + lower = P_hi ∨ upper * 2 ^ 64 + lower = prod0)
    (hlo_lt : lower < 2 ^ 64)
    (hprod0_def : prod0 = vHi * (w * 2 ^ lz))
    (hm0_hi : m0 < 2 ^ 54)
    (hPhi_in_B : m0 * 2 ^ (64 + shift) ≤ P_hi ∧ P_hi < (m0 + 1) * 2 ^ (64 + shift))
    (hs_eq : s = 63 + (lz : Int) - ((Nat.log2 (5 ^ qn) + qn : Nat) : Int)) :
    InScaledInterval (w * 10 ^ qn) 1 s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift)) ∧
    ((qn : Int) ≤ -28 → ¬EqScaled (w * 10 ^ qn) 1 s (m0 * 2 ^ (64 + shift))) ∧
    (m0 % 2 = 1 → (EqScaled (w * 10 ^ qn) 1 s (m0 * 2 ^ (64 + shift)) ↔
      m0 * 2 ^ shift = upper ∧ lower < 2 ∧ (-4 : Int) ≤ (qn : Int) ∧ (qn : Int) ≤ 23)) := by
  let B := 2 ^ (64 + shift)
  change m0 * B ≤ P_hi ∧ P_hi < (m0 + 1) * B at hPhi_in_B
  have hB_eq : B = 2 ^ shift * 2 ^ 64 := by dsimp only [B]; rw [Nat.pow_add, Nat.mul_comm]
  have h10 : 10 ^ qn = 2 ^ qn * 5 ^ qn := by rw [← Nat.mul_pow]
  have ⟨hV_exact, hlog5_le⟩ := powerOfFive128Val_nonneg_exact hq55
  rw [← hV_eq] at hV_exact
  have hP_dm : P_hi * 2 ^ 64 + P_exact % 2 ^ 64 = P_exact := by
    rw [hP_hi_def, Nat.mul_comm]; exact Nat.div_add_mod P_exact (2 ^ 64)
  have hP_ml : P_exact % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt P_exact (by decide : 0 < 2 ^ 64)
  have hP_exact_val : P_exact = w * 5 ^ qn * 2 ^ (lz + (127 - Nat.log2 (5 ^ qn))) := by
    rw [hP_exact_def, hV_exact, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (2 ^ lz) (5 ^ qn), ← Nat.mul_assoc]
  have hI : InScaledInterval (w * 10 ^ qn) 1 s (m0 * B) ((m0 + 1) * B) ∧
      (EqScaled (w * 10 ^ qn) 1 s (m0 * B) ↔ P_exact = m0 * B * 2 ^ 64) := by
    unfold InScaledInterval EqScaled
    by_cases hs : s ≥ 0
    · simp only [hs, ↓reduceIte, Nat.mul_one]
      have hpow : qn + s.toNat + 64 = lz + (127 - Nat.log2 (5 ^ qn)) := by omega
      have heq_P : w * 10 ^ qn * 2 ^ s.toNat * 2 ^ 64 = P_exact := by
        rw [h10, hP_exact_val, ← hpow, Nat.pow_add, Nat.pow_add]; ac_rfl
      have hlo : m0 * B * 2 ^ 64 ≤ w * 10 ^ qn * 2 ^ s.toNat * 2 ^ 64 := by
        rw [heq_P]; have := Nat.mul_le_mul_right (2 ^ 64) hPhi_in_B.1; omega
      have hhi : w * 10 ^ qn * 2 ^ s.toNat * 2 ^ 64 < (m0 + 1) * B * 2 ^ 64 := by
        rw [heq_P]
        have h2 := Nat.mul_le_mul_right (2 ^ 64) (show P_hi + 1 ≤ (m0 + 1) * B from hPhi_in_B.2)
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      refine ⟨⟨Nat.le_of_mul_le_mul_right hlo (by decide), Nat.lt_of_mul_lt_mul_right hhi⟩, ?_⟩
      constructor
      · intro h; rw [← heq_P, h]
      · intro h; exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2 ^ 64) (heq_P.trans h)
    · simp only [hs, ↓reduceIte, Nat.one_mul]
      have hpow : qn + 64 = lz + (127 - Nat.log2 (5 ^ qn)) + (-s).toNat := by omega
      have heq_P : w * 10 ^ qn * 2 ^ 64 = P_exact * 2 ^ (-s).toNat := by
        rw [h10, hP_exact_val, Nat.mul_assoc (w * 5 ^ qn), ← Nat.pow_add, ← hpow, Nat.pow_add]; ac_rfl
      have hpos_s : 0 < 2 ^ (-s).toNat := Nat.pow_pos (by decide)
      have hlo : m0 * B * 2 ^ (-s).toNat * 2 ^ 64 ≤ w * 10 ^ qn * 2 ^ 64 := by
        rw [heq_P, Nat.mul_right_comm]
        have h1 : m0 * B * 2 ^ 64 ≤ P_exact := by
          have := Nat.mul_le_mul_right (2 ^ 64) hPhi_in_B.1; omega
        exact Nat.mul_le_mul_right _ h1
      have hhi : w * 10 ^ qn * 2 ^ 64 < (m0 + 1) * B * 2 ^ (-s).toNat * 2 ^ 64 := by
        rw [heq_P, Nat.mul_right_comm]
        have h1 : P_exact < (m0 + 1) * B * 2 ^ 64 := by
          have h2 := Nat.mul_le_mul_right (2 ^ 64) (show P_hi + 1 ≤ (m0 + 1) * B from hPhi_in_B.2)
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        exact Nat.mul_lt_mul_of_pos_right h1 hpos_s
      refine ⟨⟨Nat.le_of_mul_le_mul_right hlo (by decide), Nat.lt_of_mul_lt_mul_right hhi⟩, ?_⟩
      constructor
      · intro h
        have h1 : P_exact * 2 ^ (-s).toNat = m0 * B * 2 ^ 64 * 2 ^ (-s).toNat := by
          rw [← heq_P, h, Nat.mul_right_comm]
        exact Nat.eq_of_mul_eq_mul_right hpos_s h1
      · intro h
        have h1 : w * 10 ^ qn * 2 ^ 64 = m0 * B * 2 ^ (-s).toNat * 2 ^ 64 := by
          rw [heq_P, h, Nat.mul_right_comm]
        exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2 ^ 64) h1
  refine ⟨hI.1, fun h => by omega, ?_⟩
  intro hm0_odd
  rw [hI.2]
  have hlog5_of_le23 : qn ≤ 23 → Nat.log2 (5 ^ qn) ≤ 53 := by
    intro hq23
    have h1 : 5 ^ qn ≤ 5 ^ 23 := @Nat.pow_le_pow_right 5 (by decide) qn 23 hq23
    have h2 : 5 ^ 23 < 2 ^ 54 := by decide
    by_cases h : 54 ≤ Nat.log2 (5 ^ qn)
    · have := two_pow_log2_le (Nat.ne_of_gt (@Nat.pow_pos 5 qn (by decide)))
      have := @Nat.pow_le_pow_right 2 (by decide) 54 _ h; omega
    · omega
  have hvLo0_of_le23 : qn ≤ 23 → vLo = 0 := by
    intro hq23
    have h53 := hlog5_of_le23 hq23
    have hdvd : 2 ^ 64 ∣ V := by
      rw [hV_exact]
      have hp : 127 - Nat.log2 (5 ^ qn) = 64 + (63 - Nat.log2 (5 ^ qn)) := by omega
      rw [hp, Nat.pow_add]
      exact ⟨5 ^ qn * 2 ^ (63 - Nat.log2 (5 ^ qn)), by ac_rfl⟩
    rcases hdvd with ⟨t, ht⟩
    have : (vHi * 2 ^ 64 + vLo) % 2 ^ 64 = 0 := by rw [hV_rec, ht, Nat.mul_mod_right]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvLo_lt] at this; exact this
  constructor
  · intro hPeq
    have hq23 : qn ≤ 23 := by
      by_cases h24 : 24 ≤ qn
      · exfalso
        have hmul : m0 * 2 ^ (64 + shift + 64) = 5 ^ qn * (w * 2 ^ (lz + (127 - Nat.log2 (5 ^ qn)))) := by
          rw [Nat.pow_add, ← Nat.mul_assoc]; change m0 * B * 2 ^ 64 = _
          rw [← hPeq, hP_exact_val, Nat.mul_comm w (5 ^ qn), Nat.mul_assoc]
        exact odd_mul_two_pow_not_dvd_five_pow (by omega) hm0_hi h24 hmul
      · omega
    have hvLo0 := hvLo0_of_le23 hq23
    have hPhi_eq : P_hi = m0 * B := by
      rw [hP_hi_def, hPeq, Nat.mul_div_cancel _ (by decide)]
    have hM_eq_Phi : upper * 2 ^ 64 + lower = P_hi := by
      rcases hM_cases with h | h
      · exact h
      · rw [h, hP_hi_eq, hvLo0, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
    have hMeq : upper * 2 ^ 64 + lower = m0 * 2 ^ shift * 2 ^ 64 := by
      rw [hM_eq_Phi, hPhi_eq, hB_eq, ← Nat.mul_assoc]
    have hup_eq : upper = m0 * 2 ^ shift := by
      have h1 := congrArg (· / 2 ^ 64) hMeq
      rw [Nat.mul_comm upper, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo_lt, Nat.add_zero,
          Nat.mul_div_cancel _ (by decide)] at h1
      exact h1
    have hlo_eq : lower = 0 := by
      have h1 := congrArg (· % 2 ^ 64) hMeq
      rw [Nat.mul_comm upper, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo_lt, Nat.mul_mod_left] at h1
      exact h1
    exact ⟨hup_eq.symm, by omega, by omega, by omega⟩
  · rintro ⟨hup_eq, hlo_lt2, _, hq23⟩
    have hqn23 : qn ≤ 23 := by omega
    have h53 := hlog5_of_le23 hqn23
    have hvLo0 := hvLo0_of_le23 hqn23
    have hvHi_even : 2 ∣ vHi := by
      have hV_div : V = 5 ^ qn * 2 ^ (63 - Nat.log2 (5 ^ qn)) * 2 ^ 64 := by
        rw [hV_exact, Nat.mul_assoc (5 ^ qn), ← Nat.pow_add]
        congr 2; omega
      have hvHi_eq : vHi = 5 ^ qn * 2 ^ (63 - Nat.log2 (5 ^ qn)) := by
        have : vHi * 2 ^ 64 = 5 ^ qn * 2 ^ (63 - Nat.log2 (5 ^ qn)) * 2 ^ 64 := by
          rw [← hV_div, ← hV_rec, hvLo0, Nat.add_zero]
        exact Nat.eq_of_mul_eq_mul_right (by decide) this
      rw [hvHi_eq]
      have hp : 63 - Nat.log2 (5 ^ qn) = (62 - Nat.log2 (5 ^ qn)) + 1 := by omega
      rw [hp, Nat.pow_succ]
      exact ⟨5 ^ qn * 2 ^ (62 - Nat.log2 (5 ^ qn)), by ac_rfl⟩
    have hM_eq_prod0 : upper * 2 ^ 64 + lower = prod0 := by
      rcases hM_cases with h | h
      · rw [h, hP_hi_eq, hvLo0, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
      · exact h
    have hlo_even : lower % 2 = 0 := by
      rcases hvHi_even with ⟨t, ht⟩
      have hprod_even : prod0 % 2 = 0 := by
        rw [hprod0_def, ht, Nat.mul_assoc, Nat.mul_mod_right]
      have h264 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
      have hmod : (upper * 2 ^ 64 + lower) % 2 ^ 64 = lower := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo_lt]
      rw [← hmod, hM_eq_prod0, h264, Nat.mod_mul_right_mod, hprod_even]
    have hlo0 : lower = 0 := by omega
    rw [hP_exact_eq, hvLo0, Nat.zero_mul, Nat.add_zero, ← hM_eq_prod0, ← hup_eq, hlo0, Nat.add_zero, hB_eq,
        Nat.mul_assoc m0]

private theorem lemire_case_pos_large {w lz qn V m0 shift P_exact P_hi : Nat} {s : Int}
    (hq56 : 56 ≤ qn) (hlz : lz ≤ 63) (hwNorm_lo : 2 ^ 63 ≤ w * 2 ^ lz) (hwNorm_hi : w * 2 ^ lz < 2 ^ 64)
    (hV_eq : V = powerOfFive128Val (qn : Int))
    (hP_exact_def : P_exact = w * 2 ^ lz * V)
    (hP_hi_def : P_hi = P_exact / 2 ^ 64)
    (hm0_hi : m0 < 2 ^ 54)
    (hPhi_in_B : m0 * 2 ^ (64 + shift) ≤ P_hi ∧ P_hi < (m0 + 1) * 2 ^ (64 + shift))
    (hPhi2 : P_hi + 2 ≤ (m0 + 1) * 2 ^ (64 + shift))
    (hs_eq : s = 63 + (lz : Int) - ((Nat.log2 (5 ^ qn) + qn : Nat) : Int)) :
    InScaledInterval (w * 10 ^ qn) 1 s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift)) ∧
    ((qn : Int) ≤ -28 → ¬EqScaled (w * 10 ^ qn) 1 s (m0 * 2 ^ (64 + shift))) ∧
    (m0 % 2 = 1 → ¬EqScaled (w * 10 ^ qn) 1 s (m0 * 2 ^ (64 + shift))) := by
  let B := 2 ^ (64 + shift)
  change m0 * B ≤ P_hi ∧ P_hi < (m0 + 1) * B at hPhi_in_B
  change P_hi + 2 ≤ (m0 + 1) * B at hPhi2
  have h10 : 10 ^ qn = 2 ^ qn * 5 ^ qn := by rw [← Nat.mul_pow]
  have ⟨hVf_lo, hVf_hi, hlog5_gt⟩ := powerOfFive128Val_pos_floor hq56
  rw [← hV_eq] at hVf_lo hVf_hi
  let sh5 := Nat.log2 (5 ^ qn) - 127
  have hs_neg : ¬(s ≥ 0) := by omega
  have hpow_s : (-s).toNat + lz = qn + (64 + sh5) := by omega
  have hP_dm : P_hi * 2 ^ 64 + P_exact % 2 ^ 64 = P_exact := by
    rw [hP_hi_def, Nat.mul_comm]; exact Nat.div_add_mod P_exact (2 ^ 64)
  have hP_ml : P_exact % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt P_exact (by decide : 0 < 2 ^ 64)
  have hnum_eq : w * 10 ^ qn * 2 ^ (64 + sh5) = w * 2 ^ lz * 5 ^ qn * 2 ^ (-s).toNat := by
    calc w * 10 ^ qn * 2 ^ (64 + sh5) = w * 5 ^ qn * (2 ^ qn * 2 ^ (64 + sh5)) := by
          rw [h10, Nat.mul_comm (2 ^ qn) (5 ^ qn), ← Nat.mul_assoc w, Nat.mul_assoc (w * 5 ^ qn)]
      _ = w * 5 ^ qn * (2 ^ lz * 2 ^ (-s).toNat) := by rw [← Nat.pow_add, ← Nat.pow_add, ← hpow_s, Nat.add_comm]
      _ = w * 2 ^ lz * 5 ^ qn * 2 ^ (-s).toNat := by
          rw [← Nat.mul_assoc, Nat.mul_right_comm w (5 ^ qn) (2 ^ lz)]
  have hwNorm_pos : 0 < w * 2 ^ lz := Nat.lt_of_lt_of_le (by decide) hwNorm_lo
  have hsh5_pos : 0 < 2 ^ sh5 := Nat.pow_pos (by decide)
  have hs_pos : 0 < 2 ^ (-s).toNat := Nat.pow_pos (by decide)
  have hlo_bound : P_hi * 2 ^ (-s).toNat ≤ w * 10 ^ qn := by
    have h1 : P_hi * 2 ^ 64 ≤ P_exact := by omega
    have h2 : P_exact * 2 ^ sh5 ≤ w * 2 ^ lz * 5 ^ qn := by
      rw [hP_exact_def, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hVf_lo
    have h3 : P_hi * 2 ^ (-s).toNat * 2 ^ (64 + sh5) ≤ w * 10 ^ qn * 2 ^ (64 + sh5) := by
      rw [hnum_eq, Nat.pow_add]
      calc P_hi * 2 ^ (-s).toNat * (2 ^ 64 * 2 ^ sh5)
          = P_hi * 2 ^ 64 * 2 ^ sh5 * 2 ^ (-s).toNat := by
            rw [Nat.mul_right_comm P_hi, ← Nat.mul_assoc P_hi]
        _ ≤ P_exact * 2 ^ sh5 * 2 ^ (-s).toNat := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ ≤ w * 2 ^ lz * 5 ^ qn * 2 ^ (-s).toNat := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by decide))
  have hhi_bound : w * 10 ^ qn < (P_hi + 2) * 2 ^ (-s).toNat := by
    have h1 : P_exact + w * 2 ^ lz < (P_hi + 2) * 2 ^ 64 := by
      rw [Nat.add_mul, show 2 * 2 ^ 64 = 2 ^ 64 + 2 ^ 64 by decide]; omega
    have h2 : w * 2 ^ lz * 5 ^ qn < (P_exact + w * 2 ^ lz) * 2 ^ sh5 := by
      calc w * 2 ^ lz * 5 ^ qn < w * 2 ^ lz * ((V + 1) * 2 ^ sh5) :=
            Nat.mul_lt_mul_of_pos_left hVf_hi hwNorm_pos
        _ = (P_exact + w * 2 ^ lz) * 2 ^ sh5 := by
            rw [hP_exact_def, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc (w * 2 ^ lz)]
    have h3 : w * 10 ^ qn * 2 ^ (64 + sh5) < (P_hi + 2) * 2 ^ (-s).toNat * 2 ^ (64 + sh5) := by
      rw [hnum_eq, Nat.pow_add]
      calc w * 2 ^ lz * 5 ^ qn * 2 ^ (-s).toNat
          < (P_exact + w * 2 ^ lz) * 2 ^ sh5 * 2 ^ (-s).toNat := Nat.mul_lt_mul_of_pos_right h2 hs_pos
        _ < (P_hi + 2) * 2 ^ 64 * 2 ^ sh5 * 2 ^ (-s).toNat :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 hsh5_pos) hs_pos
        _ = (P_hi + 2) * 2 ^ (-s).toNat * (2 ^ 64 * 2 ^ sh5) := by
            rw [Nat.mul_assoc (P_hi + 2) (2 ^ 64) (2 ^ sh5), Nat.mul_right_comm (P_hi + 2)]
    exact Nat.lt_of_mul_lt_mul_right h3
  have hI : InScaledInterval (w * 10 ^ qn) 1 s (m0 * B) ((m0 + 1) * B) := by
    unfold InScaledInterval; simp only [hs_neg, ↓reduceIte, Nat.one_mul]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hPhi_in_B.1) hlo_bound,
           Nat.lt_of_lt_of_le hhi_bound (Nat.mul_le_mul_right _ hPhi2)⟩
  refine ⟨hI, fun h => by omega, ?_⟩
  intro hm0_odd heq
  unfold EqScaled at heq; simp only [hs_neg, ↓reduceIte, Nat.one_mul] at heq
  have hmul : m0 * 2 ^ (64 + shift + (-s).toNat) = 5 ^ qn * (w * 2 ^ qn) := by
    rw [Nat.pow_add, ← Nat.mul_assoc]; change m0 * B * 2 ^ (-s).toNat = _
    rw [← heq, h10]; ac_rfl
  exact odd_mul_two_pow_not_dvd_five_pow (by omega) hm0_hi (by omega) hmul

private theorem lemire_case_neg_small
    {w lz n vHi vLo V prod0 upper0 lower0 upper lower m0 shift P_exact P_hi : Nat} {s : Int}
    (hn1 : 1 ≤ n) (hn27 : n ≤ 27) (hw2 : w < 2 ^ 64)
    (hwNorm_lo : 2 ^ 63 ≤ w * 2 ^ lz) (hwNorm_hi : w * 2 ^ lz < 2 ^ 64)
    (hvLo_lt : vLo < 2 ^ 64)
    (hV_eq : V = powerOfFive128Val (-(n : Int)))
    (hV_rec : vHi * 2 ^ 64 + vLo = V)
    (hP_exact_def : P_exact = w * 2 ^ lz * V)
    (hP_hi_def : P_hi = P_exact / 2 ^ 64)
    (hP_hi_eq : P_hi = prod0 + (vLo * (w * 2 ^ lz)) / 2 ^ 64)
    (hprod0_def : prod0 = vHi * (w * 2 ^ lz))
    (hprod1_lt : (vLo * (w * 2 ^ lz)) / 2 ^ 64 < 2 ^ 64)
    (hupper0_def : upper0 = prod0 / 2 ^ 64)
    (hlower0_def : lower0 = prod0 % 2 ^ 64)
    (hM_eq_branch : (upper0 % 512 == 511) = true → upper * 2 ^ 64 + lower = P_hi)
    (hM_eq_nobranch : (upper0 % 512 == 511) = false →
      upper * 2 ^ 64 + lower = prod0 ∧ upper = upper0 ∧ lower = lower0)
    (hlo_lt : lower < 2 ^ 64)
    (hsh_eq : shift = upper / 2 ^ 63 + 9)
    (hsh_cases : shift = 9 ∨ shift = 10)
    (hm0_lo : 2 ^ 53 ≤ m0)
    (hPhi_in_B : m0 * 2 ^ (64 + shift) ≤ P_hi ∧ P_hi < (m0 + 1) * 2 ^ (64 + shift))
    (hs_eq : s = ((64 + lz + n + Nat.log2 (5 ^ n) : Nat) : Int)) :
    InScaledInterval w (10 ^ n) s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift)) ∧
    (-(n : Int) ≤ -28 → ¬EqScaled w (10 ^ n) s (m0 * 2 ^ (64 + shift))) ∧
    (m0 % 2 = 1 → (EqScaled w (10 ^ n) s (m0 * 2 ^ (64 + shift)) ↔
      m0 * 2 ^ shift = upper ∧ lower < 2 ∧ (-4 : Int) ≤ -(n : Int) ∧ -(n : Int) ≤ 23)) := by
  let B := 2 ^ (64 + shift)
  change m0 * B ≤ P_hi ∧ P_hi < (m0 + 1) * B at hPhi_in_B
  have hB_eq : B = 2 ^ shift * 2 ^ 64 := by dsimp only [B]; rw [Nat.pow_add, Nat.mul_comm]
  have h10 : 10 ^ n = 2 ^ n * 5 ^ n := by rw [← Nat.mul_pow]
  have hs_pos_int : s ≥ 0 := by omega
  have hs_val : s.toNat = 64 + lz + n + Nat.log2 (5 ^ n) := by omega
  have hP_dm : P_hi * 2 ^ 64 + P_exact % 2 ^ 64 = P_exact := by
    rw [hP_hi_def, Nat.mul_comm]; exact Nat.div_add_mod P_exact (2 ^ 64)
  have hP_ml : P_exact % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt P_exact (by decide : 0 < 2 ^ 64)
  have hX_lhs : w * 2 ^ s.toNat * 2 ^ 64 = w * 2 ^ lz * 2 ^ n * 2 ^ (Nat.log2 (5 ^ n) + 128) := by
    have hp : s.toNat + 64 = lz + n + (Nat.log2 (5 ^ n) + 128) := by omega
    calc w * 2 ^ s.toNat * 2 ^ 64 = w * 2 ^ (s.toNat + 64) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = w * 2 ^ (lz + n + (Nat.log2 (5 ^ n) + 128)) := by rw [hp]
      _ = w * 2 ^ lz * 2 ^ n * 2 ^ (Nat.log2 (5 ^ n) + 128) := by
          rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hX_rhs : 10 ^ n * P_exact = w * 2 ^ lz * 2 ^ n * (V * 5 ^ n) := by
    rw [hP_exact_def, h10]; ac_rfl
  have hw2n_pos : 0 < w * 2 ^ lz * 2 ^ n :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hwNorm_lo) (Nat.pow_pos (by decide))
  have ⟨hVc_lo, hVc_hi⟩ := powerOfFive128Val_neg_ceil hn1 hn27
  rw [← hV_eq] at hVc_lo hVc_hi
  have hlt_exact : w * 2 ^ s.toNat * 2 ^ 64 < 10 ^ n * P_exact := by
    rw [hX_lhs, hX_rhs]; exact Nat.mul_lt_mul_of_pos_left hVc_lo hw2n_pos
  have hgt_exact : 10 ^ n * P_exact < (w * 2 ^ s.toNat + 10 ^ n) * 2 ^ 64 := by
    have h1 : w * 2 ^ lz * 2 ^ n * (V * 5 ^ n) < w * 2 ^ lz * 2 ^ n * (2 ^ (Nat.log2 (5 ^ n) + 128) + 5 ^ n) :=
      Nat.mul_lt_mul_of_pos_left hVc_hi hw2n_pos
    rw [Nat.mul_add, ← hX_lhs, ← hX_rhs] at h1
    have h2 : w * 2 ^ lz * 2 ^ n * 5 ^ n = 10 ^ n * (w * 2 ^ lz) := by rw [h10]; ac_rfl
    rw [h2] at h1
    have h3 : 10 ^ n * (w * 2 ^ lz) < 10 ^ n * 2 ^ 64 :=
      Nat.mul_lt_mul_of_pos_left hwNorm_hi (Nat.pow_pos (by decide))
    rw [Nat.add_mul]; omega
  have hhi_Phi : w * 2 ^ s.toNat < (P_hi + 1) * 10 ^ n := by
    have h1 : P_exact < (P_hi + 1) * 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : w * 2 ^ s.toNat * 2 ^ 64 < (P_hi + 1) * 10 ^ n * 2 ^ 64 := by
      calc w * 2 ^ s.toNat * 2 ^ 64 < 10 ^ n * P_exact := hlt_exact
        _ < 10 ^ n * ((P_hi + 1) * 2 ^ 64) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
        _ = (P_hi + 1) * 10 ^ n * 2 ^ 64 := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h2
  have hlo_Phi : P_hi * 10 ^ n < w * 2 ^ s.toNat + 10 ^ n := by
    have h1 : P_hi * 2 ^ 64 ≤ P_exact := by omega
    have h2 : P_hi * 10 ^ n * 2 ^ 64 < (w * 2 ^ s.toNat + 10 ^ n) * 2 ^ 64 := by
      calc P_hi * 10 ^ n * 2 ^ 64 = 10 ^ n * (P_hi * 2 ^ 64) := by ac_rfl
        _ ≤ 10 ^ n * P_exact := Nat.mul_le_mul_left _ h1
        _ < (w * 2 ^ s.toNat + 10 ^ n) * 2 ^ 64 := hgt_exact
    exact Nat.lt_of_mul_lt_mul_right h2
  have hdvd_lhs : 2 ^ (64 + n) ∣ w * 2 ^ s.toNat := by
    have hp : s.toNat = (64 + n) + (lz + Nat.log2 (5 ^ n)) := by omega
    rw [hp, Nat.pow_add 2 (64 + n)]
    exact ⟨w * 2 ^ (lz + Nat.log2 (5 ^ n)), Nat.mul_left_comm w _ _⟩
  have hdvd_rhs : 2 ^ (64 + n) ∣ m0 * B * 10 ^ n := by
    rw [hB_eq, h10, Nat.pow_add]
    exact ⟨m0 * 2 ^ shift * 5 ^ n, by
      rw [← Nat.mul_assoc m0, Nat.mul_assoc (m0 * 2 ^ shift), ← Nat.mul_assoc (2 ^ 64),
          Nat.mul_left_comm (m0 * 2 ^ shift)]⟩
  have hlo_m0 : m0 * B * 10 ^ n ≤ w * 2 ^ s.toNat := by
    by_cases hlt : w * 2 ^ s.toNat < m0 * B * 10 ^ n
    · exfalso
      rcases hdvd_lhs with ⟨a, ha⟩
      rcases hdvd_rhs with ⟨b, hb⟩
      have hba : 1 ≤ b - a := by
        have : 2 ^ (64 + n) * a < 2 ^ (64 + n) * b := by rw [← ha, ← hb]; exact hlt
        have : a < b := Nat.lt_of_mul_lt_mul_left this
        omega
      have hdiff : 2 ^ (64 + n) ≤ m0 * B * 10 ^ n - w * 2 ^ s.toNat := by
        rw [ha, hb, ← Nat.mul_sub]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hlt_10n : m0 * B * 10 ^ n - w * 2 ^ s.toNat < 10 ^ n := by
        have := Nat.mul_le_mul_right (10 ^ n) hPhi_in_B.1; omega
      have h5n_le : 5 ^ n ≤ 5 ^ 27 := @Nat.pow_le_pow_right 5 (by decide) n 27 hn27
      have h5_27 : 5 ^ 27 < 2 ^ 64 := by decide
      have h10_lt : 10 ^ n < 2 ^ (64 + n) := by
        rw [h10, Nat.pow_add, Nat.mul_comm (2 ^ 64)]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt h5n_le h5_27) (Nat.pow_pos (by decide))
      omega
    · omega
  have hI : InScaledInterval w (10 ^ n) s (m0 * B) ((m0 + 1) * B) := by
    unfold InScaledInterval; simp only [hs_pos_int, ↓reduceIte]
    exact ⟨hlo_m0, Nat.lt_of_lt_of_le hhi_Phi (Nat.mul_le_mul_right _ hPhi_in_B.2)⟩
  refine ⟨hI, fun h => by omega, ?_⟩
  intro hm0_odd
  unfold EqScaled; simp only [hs_pos_int, ↓reduceIte]
  constructor
  · intro heq
    have hn4 : n ≤ 4 := by
      have hmul : w * 2 ^ s.toNat = m0 * 5 ^ n * 2 ^ (64 + shift + n) := by
        rw [heq, h10, Nat.pow_add 2 (64 + shift)]
        change m0 * B * (2 ^ n * 5 ^ n) = m0 * 5 ^ n * (B * 2 ^ n)
        rw [Nat.mul_comm (2 ^ n) (5 ^ n), ← Nat.mul_assoc (m0 * B), Nat.mul_right_comm m0 B (5 ^ n),
            Nat.mul_assoc (m0 * 5 ^ n)]
      exact odd_neg_tie_forces_le4 hm0_lo hm0_odd hw2 hmul
    have hPhi_eq : P_hi = m0 * B := by
      have h1 : P_hi * 10 ^ n < (m0 * B + 1) * 10 ^ n := by
        rw [Nat.add_mul, Nat.one_mul, ← heq]; exact hlo_Phi
      have h2 : P_hi < m0 * B + 1 := Nat.lt_of_mul_lt_mul_right h1
      have := hPhi_in_B.1; omega
    have hM_eq_Phi : upper * 2 ^ 64 + lower = P_hi := by
      by_cases hc : (upper0 % 512 == 511) = true
      · exact hM_eq_branch hc
      · have hfc : (upper0 % 512 == 511) = false := Bool.eq_false_iff.mpr hc
        have ⟨hMp, hu0, _⟩ := hM_eq_nobranch hfc
        by_cases hlt_p : prod0 < P_hi
        · exfalso
          have hne511 : upper0 % 512 ≠ 511 := by simpa using hfc
          have h1 : m0 * B < prod0 + 2 ^ 64 := by rw [← hPhi_eq, hP_hi_eq]; omega
          have hdm : upper0 * 2 ^ 64 + lower0 = prod0 := by
            rw [hupper0_def, hlower0_def, Nat.mul_comm]; exact Nat.div_add_mod prod0 (2 ^ 64)
          have hlo0_lt : lower0 < 2 ^ 64 := by rw [hlower0_def]; exact Nat.mod_lt _ (by decide)
          rw [hB_eq, ← Nat.mul_assoc] at h1
          have hup_lt : upper0 < m0 * 2 ^ shift := by
            by_cases hge : m0 * 2 ^ shift ≤ upper0
            · have := Nat.mul_le_mul_right (2 ^ 64) hge
              have : m0 * 2 ^ shift * 2 ^ 64 ≤ prod0 := by omega
              have : m0 * B ≤ prod0 := by rw [hB_eq, ← Nat.mul_assoc]; exact this
              omega
            · omega
          have hup_eq : upper0 + 1 = m0 * 2 ^ shift := by
            by_cases h2 : upper0 + 2 ≤ m0 * 2 ^ shift
            · have := Nat.mul_le_mul_right (2 ^ 64) h2; rw [Nat.add_mul] at this; omega
            · omega
          rcases hsh_cases with h9 | h10'
          · rw [h9] at hup_eq; omega
          · rw [h10'] at hup_eq; omega
        · rw [hMp]; omega
    have hMeq : upper * 2 ^ 64 + lower = m0 * 2 ^ shift * 2 ^ 64 := by
      rw [hM_eq_Phi, hPhi_eq, hB_eq, ← Nat.mul_assoc]
    have hup_eq : upper = m0 * 2 ^ shift := by
      have h1 := congrArg (· / 2 ^ 64) hMeq
      rw [Nat.mul_comm upper, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo_lt, Nat.add_zero,
          Nat.mul_div_cancel _ (by decide)] at h1
      exact h1
    have hlo_eq : lower = 0 := by
      have h1 := congrArg (· % 2 ^ 64) hMeq
      rw [Nat.mul_comm upper, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo_lt, Nat.mul_mod_left] at h1
      exact h1
    exact ⟨hup_eq.symm, by omega, by omega, by omega⟩
  · rintro ⟨hup_eq, hlo_lt2, hq_ge4, _⟩
    have hn4 : n ≤ 4 := by omega
    by_cases hc : (upper0 % 512 == 511) = true
    · have hPhi_eq : P_hi = m0 * B + lower := by
        rw [← hM_eq_branch hc, ← hup_eq, hB_eq, Nat.mul_assoc m0]
      have hhi2 : w * 2 ^ s.toNat < (m0 * B + 2) * 10 ^ n := by
        have : P_hi + 1 ≤ m0 * B + 2 := by omega
        exact Nat.lt_of_lt_of_le hhi_Phi (Nat.mul_le_mul_right _ this)
      by_cases hne : w * 2 ^ s.toNat ≠ m0 * B * 10 ^ n
      · exfalso
        rcases hdvd_lhs with ⟨a, ha⟩
        rcases hdvd_rhs with ⟨b, hb⟩
        have hba : 1 ≤ a - b := by
          have : 2 ^ (64 + n) * b < 2 ^ (64 + n) * a := by rw [← ha, ← hb]; omega
          have : b < a := Nat.lt_of_mul_lt_mul_left this
          omega
        have hdiff : 2 ^ (64 + n) ≤ w * 2 ^ s.toNat - m0 * B * 10 ^ n := by
          rw [ha, hb, ← Nat.mul_sub]
          exact Nat.le_mul_of_pos_right _ (by omega)
        have hlt_2 : w * 2 ^ s.toNat - m0 * B * 10 ^ n < 2 * 10 ^ n := by
          rw [Nat.add_mul] at hhi2; omega
        have h5n_le : 5 ^ n ≤ 5 ^ 4 := @Nat.pow_le_pow_right 5 (by decide) n 4 hn4
        have h2_54 : 2 * 5 ^ 4 < 2 ^ 64 := by decide
        have h2_10 : 2 * 10 ^ n < 2 ^ (64 + n) := by
          rw [h10, Nat.pow_add, Nat.mul_comm (2 ^ 64), ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ n), Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h5n_le) h2_54) (Nat.pow_pos (by decide))
        omega
      · exact Decidable.of_not_not hne
    · exfalso
      have hfc : (upper0 % 512 == 511) = false := Bool.eq_false_iff.mpr hc
      have ⟨_, hu0, hlo0⟩ := hM_eq_nobranch hfc
      have hvHi_eq : vHi = V / 2 ^ 64 := by
        rw [← hV_rec, Nat.mul_comm vHi (2 ^ 64), Nat.mul_add_div (by decide),
            Nat.div_eq_of_lt hvLo_lt, Nat.add_zero]
      have hmod_lt2 : (w * 2 ^ lz * (powerOfFive128Val (-(n : Int)) / 2 ^ 64)) % 2 ^ 64 < 2 := by
        rw [← hV_eq, ← hvHi_eq, Nat.mul_comm (w * 2 ^ lz), ← hprod0_def, ← hlower0_def, ← hlo0]; omega
      have hno := lemire_neg1_to_neg4_no_false_tie (-(n : Int)) hq_ge4 (by omega) (w * 2 ^ lz) hwNorm_lo hwNorm_hi hmod_lt2
      dsimp only at hno
      have hhi0_eq : (w * 2 ^ lz * (powerOfFive128Val (-(n : Int)) / 2 ^ 64)) / 2 ^ 64 = upper := by
        rw [← hV_eq, ← hvHi_eq, Nat.mul_comm (w * 2 ^ lz), ← hprod0_def, ← hupper0_def, ← hu0]
      rw [hhi0_eq] at hno
      have hmod0 : upper % 2 ^ (upper / 2 ^ 63 + 9) = 0 := by
        rw [← hsh_eq, ← hup_eq, Nat.mul_mod_left]
      exact hno hmod0

private theorem lemire_case_neg_large {w lz n V m0 shift P_exact P_hi : Nat} {s : Int}
    (hn28 : 28 ≤ n)
    (hwNorm_lo : 2 ^ 63 ≤ w * 2 ^ lz) (hwNorm_hi : w * 2 ^ lz < 2 ^ 64)
    (hV_eq : V = powerOfFive128Val (-(n : Int)))
    (hP_exact_def : P_exact = w * 2 ^ lz * V)
    (hP_hi_def : P_hi = P_exact / 2 ^ 64)
    (hPhi_in_B : m0 * 2 ^ (64 + shift) ≤ P_hi ∧ P_hi < (m0 + 1) * 2 ^ (64 + shift))
    (hPhi2 : P_hi + 2 ≤ (m0 + 1) * 2 ^ (64 + shift))
    (hs_eq : s = ((64 + lz + n + Nat.log2 (5 ^ n) : Nat) : Int)) :
    InScaledInterval w (10 ^ n) s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift)) ∧
    ¬EqScaled w (10 ^ n) s (m0 * 2 ^ (64 + shift)) := by
  let B := 2 ^ (64 + shift)
  change m0 * B ≤ P_hi ∧ P_hi < (m0 + 1) * B at hPhi_in_B
  change P_hi + 2 ≤ (m0 + 1) * B at hPhi2
  have h10 : 10 ^ n = 2 ^ n * 5 ^ n := by rw [← Nat.mul_pow]
  have hs_pos_int : s ≥ 0 := by omega
  have hs_val : s.toNat = 64 + lz + n + Nat.log2 (5 ^ n) := by omega
  have hP_dm : P_hi * 2 ^ 64 + P_exact % 2 ^ 64 = P_exact := by
    rw [hP_hi_def, Nat.mul_comm]; exact Nat.div_add_mod P_exact (2 ^ 64)
  have hP_ml : P_exact % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt P_exact (by decide : 0 < 2 ^ 64)
  have hX_lhs : w * 2 ^ s.toNat * 2 ^ 64 = w * 2 ^ lz * 2 ^ n * 2 ^ (Nat.log2 (5 ^ n) + 128) := by
    have hp : s.toNat + 64 = lz + n + (Nat.log2 (5 ^ n) + 128) := by omega
    calc w * 2 ^ s.toNat * 2 ^ 64 = w * 2 ^ (s.toNat + 64) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = w * 2 ^ (lz + n + (Nat.log2 (5 ^ n) + 128)) := by rw [hp]
      _ = w * 2 ^ lz * 2 ^ n * 2 ^ (Nat.log2 (5 ^ n) + 128) := by
          rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hX_rhs : 10 ^ n * P_exact = w * 2 ^ lz * 2 ^ n * (V * 5 ^ n) := by
    rw [hP_exact_def, h10]; ac_rfl
  have hw2n_pos : 0 < w * 2 ^ lz * 2 ^ n :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hwNorm_lo) (Nat.pow_pos (by decide))
  have ⟨hVf_lo, hVf_hi⟩ := powerOfFive128Val_neg_floor hn28
  rw [← hV_eq] at hVf_lo hVf_hi
  have hgt_exact : 10 ^ n * P_exact < w * 2 ^ s.toNat * 2 ^ 64 := by
    rw [hX_lhs, hX_rhs]; exact Nat.mul_lt_mul_of_pos_left hVf_lo hw2n_pos
  have hlt_exact : w * 2 ^ s.toNat * 2 ^ 64 < 10 ^ n * (P_exact + w * 2 ^ lz) := by
    have h1 : w * 2 ^ lz * 2 ^ n * 2 ^ (Nat.log2 (5 ^ n) + 128) < w * 2 ^ lz * 2 ^ n * ((V + 1) * 5 ^ n) :=
      Nat.mul_lt_mul_of_pos_left hVf_hi hw2n_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← hX_lhs, ← hX_rhs] at h1
    have h2 : w * 2 ^ lz * 2 ^ n * 5 ^ n = 10 ^ n * (w * 2 ^ lz) := by rw [h10]; ac_rfl
    rw [h2, ← Nat.mul_add] at h1; exact h1
  have hlo_strict : P_hi * 10 ^ n < w * 2 ^ s.toNat := by
    have h1 : P_hi * 2 ^ 64 ≤ P_exact := by omega
    have h2 : P_hi * 10 ^ n * 2 ^ 64 < w * 2 ^ s.toNat * 2 ^ 64 := by
      calc P_hi * 10 ^ n * 2 ^ 64 = 10 ^ n * (P_hi * 2 ^ 64) := by ac_rfl
        _ ≤ 10 ^ n * P_exact := Nat.mul_le_mul_left _ h1
        _ < w * 2 ^ s.toNat * 2 ^ 64 := hgt_exact
    exact Nat.lt_of_mul_lt_mul_right h2
  have hhi_strict : w * 2 ^ s.toNat < (P_hi + 2) * 10 ^ n := by
    have h1 : P_exact + w * 2 ^ lz < (P_hi + 2) * 2 ^ 64 := by
      rw [Nat.add_mul, show 2 * 2 ^ 64 = 2 ^ 64 + 2 ^ 64 by decide]; omega
    have h2 : w * 2 ^ s.toNat * 2 ^ 64 < (P_hi + 2) * 10 ^ n * 2 ^ 64 := by
      calc w * 2 ^ s.toNat * 2 ^ 64 < 10 ^ n * (P_exact + w * 2 ^ lz) := hlt_exact
        _ < 10 ^ n * ((P_hi + 2) * 2 ^ 64) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
        _ = (P_hi + 2) * 10 ^ n * 2 ^ 64 := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h2
  have hm0_strict : m0 * B * 10 ^ n < w * 2 ^ s.toNat :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hPhi_in_B.1) hlo_strict
  have hI : InScaledInterval w (10 ^ n) s (m0 * B) ((m0 + 1) * B) := by
    unfold InScaledInterval; simp only [hs_pos_int, ↓reduceIte]
    exact ⟨Nat.le_of_lt hm0_strict, Nat.lt_of_lt_of_le hhi_strict (Nat.mul_le_mul_right _ hPhi2)⟩
  have hne_eq : ¬EqScaled w (10 ^ n) s (m0 * B) := by
    unfold EqScaled; simp only [hs_pos_int, ↓reduceIte]; omega
  exact ⟨hI, hne_eq⟩

private theorem lemire_core_bounds {q : Int} {w : Nat}
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) (hw1 : 0 < w) (hw2 : w < 2 ^ 64) :
    let lz := 63 - Nat.log2 w
    let wNorm := w * 2 ^ lz
    let entry := powerOfFive128 (q + 342).toNat
    let prod0 := entry.1.toNat * wNorm
    let upper0 := prod0 / 2 ^ 64
    let lower0 := prod0 % 2 ^ 64
    let resUL :=
      if upper0 % 512 == 511 then
        let prod1 := (entry.2.toNat * wNorm) / 2 ^ 64
        let s := lower0 + prod1
        (upper0 + s / 2 ^ 64, s % 2 ^ 64)
      else (upper0, lower0)
    let upper := resUL.1
    let lower := resUL.2
    ¬((q < -27 ∨ q > 55) ∧ lower == 2 ^ 64 - 1) →
    let upperbit := upper / 2 ^ 63
    let shift := upperbit + 9
    let m0 := upper / 2 ^ shift
    let num := if q ≥ 0 then w * 10 ^ q.toNat else w
    let den := if q ≥ 0 then 1 else 10 ^ (-q).toNat
    let k := Int.ediv (217706 * q) 65536
    let s : Int := 63 + (lz : Int) - k
    2 ^ 53 ≤ m0 ∧ m0 < 2 ^ 54 ∧ upper < 2 ^ 64 ∧ (upperbit = 0 ∨ upperbit = 1) ∧
    InScaledInterval num den s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift)) ∧
    (q ≤ -28 → ¬EqScaled num den s (m0 * 2 ^ (64 + shift))) ∧
    (m0 % 2 = 1 → (EqScaled num den s (m0 * 2 ^ (64 + shift)) ↔
      m0 * 2 ^ shift = upper ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23)) := by
  dsimp only
  intro hnobail
  let lz := 63 - Nat.log2 w
  let wNorm := w * 2 ^ lz
  let idx := (q + 342).toNat
  let entry := powerOfFive128 idx
  let vHi := entry.1.toNat
  let vLo := entry.2.toNat
  let V := powerOfFive128Val q
  have hlog_le63 : Nat.log2 w ≤ 63 := by
    by_cases h : 64 ≤ Nat.log2 w
    · have := two_pow_log2_le (Nat.ne_of_gt hw1)
      have := @Nat.pow_le_pow_right 2 (by decide) 64 (Nat.log2 w) h
      omega
    · omega
  have hwNorm_lo : 2 ^ 63 ≤ wNorm := by
    have h1 := two_pow_log2_le (Nat.ne_of_gt hw1)
    calc 2 ^ 63 = 2 ^ Nat.log2 w * 2 ^ lz := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ w * 2 ^ lz := Nat.mul_le_mul_right _ h1
  have hwNorm_hi : wNorm < 2 ^ 64 := by
    have h2 := lt_two_pow_log2_succ (Nat.ne_of_gt hw1)
    calc w * 2 ^ lz < 2 ^ (Nat.log2 w + 1) * 2 ^ lz := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
      _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hV_rec : vHi * 2 ^ 64 + vLo = V := by
    have h := powerOfFive128_reconstruct (i := idx)
    have hq_idx : ((idx : Int) - 342) = q := by omega
    rwa [hq_idx] at h
  have ⟨hV_lo, hV_hi⟩ := powerOfFive128Val_bounds q
  have hvLo_lt : vLo < 2 ^ 64 := entry.2.isLt
  have hvHi_lo : 2 ^ 63 ≤ vHi := by omega
  have hvHi_hi : vHi < 2 ^ 64 := entry.1.isLt
  let prod0 := vHi * wNorm
  let upper0 := prod0 / 2 ^ 64
  let lower0 := prod0 % 2 ^ 64
  let P_exact := wNorm * V
  let P_hi := P_exact / 2 ^ 64
  have hP_exact_eq : P_exact = prod0 * 2 ^ 64 + vLo * wNorm := by
    calc wNorm * V = wNorm * (vHi * 2 ^ 64 + vLo) := by rw [← hV_rec]
      _ = vHi * wNorm * 2 ^ 64 + vLo * wNorm := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm wNorm vHi, Nat.mul_comm wNorm vLo]
  have hP_hi_eq : P_hi = prod0 + (vLo * wNorm) / 2 ^ 64 := by
    dsimp only [P_hi]; rw [hP_exact_eq, Nat.mul_comm prod0 (2 ^ 64), Nat.mul_add_div (by decide)]
  have hprod1_lt : (vLo * wNorm) / 2 ^ 64 < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hvLo_lt (Nat.lt_of_lt_of_le (by decide) hwNorm_lo))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt hwNorm_hi))
  have hprod0_lo : 2 ^ 126 ≤ prod0 := by
    have h1 : 2 ^ 63 * 2 ^ 63 ≤ prod0 := Nat.mul_le_mul hvHi_lo hwNorm_lo
    have h2 : 2 ^ 126 = 2 ^ 63 * 2 ^ 63 := by decide
    omega
  have hP_hi_lo : 2 ^ 126 ≤ P_hi := by omega
  have hP_hi_hi : P_hi < 2 ^ 128 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    have h1 : wNorm * V < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_lt hwNorm_hi hV_hi
    have h2 : 2 ^ 64 * 2 ^ 128 = 2 ^ 128 * 2 ^ 64 := by decide +kernel
    omega
  have hprod0_hi : prod0 < 2 ^ 128 := Nat.lt_of_le_of_lt (by omega : prod0 ≤ P_hi) hP_hi_hi
  let resUL := if upper0 % 512 == 511 then
      let prod1 := (vLo * wNorm) / 2 ^ 64
      let s := lower0 + prod1
      (upper0 + s / 2 ^ 64, s % 2 ^ 64)
    else (upper0, lower0)
  let upper := resUL.1
  let lower := resUL.2
  let M := upper * 2 ^ 64 + lower
  have hM_rec : upper = M / 2 ^ 64 ∧ lower = M % 2 ^ 64 ∧ lower < 2 ^ 64 := by
    by_cases hc : upper0 % 512 == 511
    · have hlo : lower < 2 ^ 64 := by
        dsimp only [lower, resUL]; simp only [hc, ↓reduceIte]; exact Nat.mod_lt _ (by decide)
      refine ⟨?_, ?_, hlo⟩ <;>
      · dsimp only [M]; rw [Nat.mul_comm upper (2 ^ 64)]
        first | (rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo, Nat.add_zero])
              | (rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlo])
    · have hlo : lower < 2 ^ 64 := by
        dsimp only [lower, resUL]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.mod_lt _ (by decide)
      refine ⟨?_, ?_, hlo⟩ <;>
      · dsimp only [M]; rw [Nat.mul_comm upper (2 ^ 64)]
        first | (rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo, Nat.add_zero])
              | (rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlo])
  have hM_eq_branch : (upper0 % 512 == 511) = true → M = P_hi := by
    intro hc
    dsimp only [M, upper, lower, resUL]
    simp only [hc, ↓reduceIte]; rw [hP_hi_eq]
    have hdm1 : upper0 * 2 ^ 64 + lower0 = prod0 := by
      have h := Nat.div_add_mod prod0 (2 ^ 64); rw [Nat.mul_comm] at h; exact h
    have hdm2 : (lower0 + vLo * wNorm / 2 ^ 64) / 2 ^ 64 * 2 ^ 64 + (lower0 + vLo * wNorm / 2 ^ 64) % 2 ^ 64 =
        lower0 + vLo * wNorm / 2 ^ 64 := by
      have h := Nat.div_add_mod (lower0 + vLo * wNorm / 2 ^ 64) (2 ^ 64); rw [Nat.mul_comm] at h; exact h
    rw [Nat.add_mul, Nat.add_assoc, hdm2, ← Nat.add_assoc, hdm1]
  have hM_eq_nobranch : (upper0 % 512 == 511) = false → M = prod0 ∧ upper = upper0 ∧ lower = lower0 := by
    intro hc
    have hu : upper = upper0 := by dsimp only [upper, resUL]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hl : lower = lower0 := by dsimp only [lower, resUL]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hu, hl⟩
    dsimp only [M]; rw [hu, hl]
    have hdm1 := Nat.div_add_mod prod0 (2 ^ 64)
    rw [Nat.mul_comm (2 ^ 64) upper0] at hdm1
    exact hdm1
  have hM_cases : upper * 2 ^ 64 + lower = P_hi ∨ upper * 2 ^ 64 + lower = prod0 := by
    by_cases hc : (upper0 % 512 == 511) = true
    · exact Or.inl (hM_eq_branch hc)
    · exact Or.inr (hM_eq_nobranch (Bool.eq_false_iff.mpr hc)).1
  have hM_lo : 2 ^ 126 ≤ M := by
    by_cases hc : (upper0 % 512 == 511) = true
    · rw [hM_eq_branch hc]; exact hP_hi_lo
    · rw [(hM_eq_nobranch (Bool.eq_false_iff.mpr hc)).1]; exact hprod0_lo
  have hM_hi : M < 2 ^ 128 := by
    by_cases hc : (upper0 % 512 == 511) = true
    · rw [hM_eq_branch hc]; exact hP_hi_hi
    · rw [(hM_eq_nobranch (Bool.eq_false_iff.mpr hc)).1]; exact hprod0_hi
  have hupper_lo : 2 ^ 62 ≤ upper := by
    have : 2 ^ 62 * 2 ^ 64 = 2 ^ 126 := by decide
    omega
  have hupper_hi : upper < 2 ^ 64 := by
    have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    omega
  let upperbit := upper / 2 ^ 63
  let shift := upperbit + 9
  let m0 := upper / 2 ^ shift
  let B := 2 ^ (64 + shift)
  have hub_cases : upperbit = 0 ∨ upperbit = 1 := by
    have : 2 * 2 ^ 63 = 2 ^ 64 := by decide
    omega
  have hsh_cases : shift = 9 ∨ shift = 10 := by omega
  have hm0_bounds : 2 ^ 53 ≤ m0 ∧ m0 < 2 ^ 54 := by
    rcases hub_cases with h0 | h1
    · have hsh9 : shift = 9 := by omega
      have hu_lt : upper < 2 ^ 63 := by omega
      dsimp only [m0]; rw [hsh9]
      have ha : 2 ^ 53 * 2 ^ 9 = 2 ^ 62 := by decide
      have hb : 2 ^ 54 * 2 ^ 9 = 2 ^ 63 := by decide
      omega
    · have hsh10 : shift = 10 := by omega
      have hu_ge : 2 ^ 63 ≤ upper := by omega
      dsimp only [m0]; rw [hsh10]
      have ha : 2 ^ 53 * 2 ^ 10 = 2 ^ 63 := by decide
      have hb : 2 ^ 54 * 2 ^ 10 = 2 ^ 64 := by decide
      omega
  have hB_eq : B = 2 ^ shift * 2 ^ 64 := by dsimp only [B]; rw [Nat.pow_add, Nat.mul_comm]
  have hM_in_B : m0 * B ≤ M ∧ M < (m0 + 1) * B := by
    rw [hB_eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hdm := Nat.div_add_mod upper (2 ^ shift)
    have hml : upper % 2 ^ shift < 2 ^ shift := Nat.mod_lt upper (Nat.pow_pos (by decide))
    have h1 : m0 * 2 ^ shift ≤ upper := by dsimp only [m0]; rw [Nat.mul_comm]; omega
    have h2 : upper + 1 ≤ (m0 + 1) * 2 ^ shift := by dsimp only [m0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    have h2m := Nat.mul_le_mul_right (2 ^ 64) h2
    rw [Nat.add_mul, Nat.one_mul] at h2m
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_add_right _ _), by omega⟩
  have hPhi_in_B : m0 * B ≤ P_hi ∧ P_hi < (m0 + 1) * B := by
    by_cases hc : (upper0 % 512 == 511) = true
    · rw [← hM_eq_branch hc]; exact hM_in_B
    · have hfc : (upper0 % 512 == 511) = false := Bool.eq_false_iff.mpr hc
      have ⟨hMp, hu0, _⟩ := hM_eq_nobranch hfc
      have hne511 : upper0 % 512 ≠ 511 := by simpa using hfc
      have hgap := upper_gap_of_not_all_ones hsh_cases hne511
      have hgap_m : (upper0 + 2) * 2 ^ 64 ≤ (m0 + 1) * B := by
        rw [hB_eq, ← Nat.mul_assoc]
        have : m0 = upper0 / 2 ^ shift := by rw [← hu0]
        rw [this]; exact Nat.mul_le_mul_right _ hgap
      have hdm : upper0 * 2 ^ 64 + lower0 = prod0 := by
        have h := Nat.div_add_mod prod0 (2 ^ 64); rw [Nat.mul_comm] at h; exact h
      have hlo_lt : lower0 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have hge : m0 * B ≤ P_hi := by
        rw [hP_hi_eq, ← hMp]; exact Nat.le_trans hM_in_B.1 (Nat.le_add_right _ _)
      have hlt : P_hi < (upper0 + 2) * 2 ^ 64 := by
        rw [hP_hi_eq, ← hdm, Nat.add_mul, show 2 * 2 ^ 64 = 2 ^ 64 + 2 ^ 64 by decide, Nat.add_assoc]
        exact Nat.add_lt_add_left (Nat.add_lt_add hlo_lt hprod1_lt) (upper0 * 2 ^ 64)
      exact ⟨hge, Nat.lt_of_lt_of_le hlt hgap_m⟩
  have hPhi_plus2 : lower < 2 ^ 64 - 1 → P_hi + 2 ≤ (m0 + 1) * B := by
    intro hlo_lt
    by_cases hc : (upper0 % 512 == 511) = true
    · rw [← hM_eq_branch hc]
      have hup_le : upper + 1 ≤ (m0 + 1) * 2 ^ shift := by
        have hdm := Nat.div_add_mod upper (2 ^ shift)
        have hml : upper % 2 ^ shift < 2 ^ shift := Nat.mod_lt upper (Nat.pow_pos (by decide))
        dsimp only [m0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      have hm := Nat.mul_le_mul_right (2 ^ 64) hup_le
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [hB_eq, ← Nat.mul_assoc]; omega
    · have hfc : (upper0 % 512 == 511) = false := Bool.eq_false_iff.mpr hc
      have ⟨hMp, hu0, hlo0⟩ := hM_eq_nobranch hfc
      have hne511 : upper0 % 512 ≠ 511 := by simpa using hfc
      have hgap := upper_gap_of_not_all_ones hsh_cases hne511
      have hgap_m : (upper0 + 2) * 2 ^ 64 ≤ (m0 + 1) * B := by
        rw [hB_eq, ← Nat.mul_assoc]
        have : m0 = upper0 / 2 ^ shift := by rw [← hu0]
        rw [this]; exact Nat.mul_le_mul_right _ hgap
      have hdm : upper0 * 2 ^ 64 + lower0 = prod0 := by
        have h := Nat.div_add_mod prod0 (2 ^ 64); rw [Nat.mul_comm] at h; exact h
      have hlo0_lt : lower0 < 2 ^ 64 - 1 := by rw [← hlo0]; exact hlo_lt
      have hle : P_hi + 2 ≤ (upper0 + 2) * 2 ^ 64 := by
        rw [hP_hi_eq, ← hdm, Nat.add_mul, show 2 * 2 ^ 64 = 2 ^ 64 + 2 ^ 64 by decide]
        have hsum : lower0 + vLo * wNorm / 2 ^ 64 + 2 ≤ 2 ^ 64 + 2 ^ 64 := by
          clear hV_lo hV_hi hP_exact_eq hgap_m hM_in_B hPhi_in_B; omega
        rw [Nat.add_assoc, Nat.add_assoc]
        exact Nat.add_le_add_left hsum (upper0 * 2 ^ 64)
      exact Nat.le_trans hle hgap_m
  let k := Int.ediv (217706 * q) 65536
  let s : Int := 63 + (lz : Int) - k
  have hk_eq := mul217706_ediv_eq hq1 hq2
  refine ⟨hm0_bounds.1, hm0_bounds.2, hupper_hi, hub_cases, ?_⟩
  by_cases hq_ge0 : q ≥ 0
  · simp only [hq_ge0, ↓reduceIte] at hk_eq ⊢
    let qn := q.toNat
    have hqn_eq : (qn : Int) = q := by omega
    have hV_eq : V = powerOfFive128Val (qn : Int) := by dsimp only [V]; rw [hqn_eq]
    have hs_eq : s = 63 + (lz : Int) - ((Nat.log2 (5 ^ qn) + qn : Nat) : Int) := by
      dsimp only [s, k, qn]; rw [hk_eq]; omega
    by_cases hq55 : qn ≤ 55
    · have hres := lemire_case_pos_exact hq55 hvLo_lt hV_eq hV_rec
        rfl hP_exact_eq rfl hP_hi_eq hM_cases hM_rec.2.2 rfl hm0_bounds.2 hPhi_in_B hs_eq
      rw [hqn_eq] at hres; exact hres
    · have hq56 : 56 ≤ qn := by omega
      have hlo_lt : lower < 2 ^ 64 - 1 := by
        have : ¬(lower == 2 ^ 64 - 1) := fun h => hnobail ⟨Or.inr (by omega), h⟩
        have hne : lower ≠ 2 ^ 64 - 1 := fun h => this (beq_iff_eq.mpr h)
        have := hM_rec.2.2; omega
      have ⟨hI, _, hno_odd⟩ := lemire_case_pos_large hq56 (Nat.sub_le 63 _) hwNorm_lo hwNorm_hi
        hV_eq rfl rfl hm0_bounds.2 hPhi_in_B (hPhi_plus2 hlo_lt) hs_eq
      exact ⟨hI, fun h => by omega, fun hodd => ⟨fun heq => absurd heq (hno_odd hodd), fun h => by omega⟩⟩
  · simp only [hq_ge0, ↓reduceIte] at hk_eq ⊢
    let n := (-q).toNat
    have hn1 : 1 ≤ n := by omega
    have hqn_eq : -(n : Int) = q := by omega
    have hV_eq : V = powerOfFive128Val (-(n : Int)) := by dsimp only [V]; rw [hqn_eq]
    have hs_eq : s = ((64 + lz + n + Nat.log2 (5 ^ n) : Nat) : Int) := by
      dsimp only [s, k, n]; rw [hk_eq]; omega
    by_cases hn27 : n ≤ 27
    · have hres := lemire_case_neg_small hn1 hn27 hw2 hwNorm_lo hwNorm_hi hvLo_lt hV_eq hV_rec
        rfl rfl hP_hi_eq rfl hprod1_lt rfl rfl hM_eq_branch hM_eq_nobranch hM_rec.2.2
        rfl hsh_cases hm0_bounds.1 hPhi_in_B hs_eq
      rw [hqn_eq] at hres; exact hres
    · have hn28 : 28 ≤ n := by omega
      have hlo_lt : lower < 2 ^ 64 - 1 := by
        have : ¬(lower == 2 ^ 64 - 1) := fun h => hnobail ⟨Or.inl (by omega), h⟩
        have hne : lower ≠ 2 ^ 64 - 1 := fun h => this (beq_iff_eq.mpr h)
        have := hM_rec.2.2; omega
      have ⟨hI, hne_eq⟩ := lemire_case_neg_large hn28 hwNorm_lo hwNorm_hi
        hV_eq rfl rfl hPhi_in_B (hPhi_plus2 hlo_lt) hs_eq
      exact ⟨hI, fun _ => hne_eq, fun _ => ⟨fun h => absurd h hne_eq, fun h => by omega⟩⟩

/-! ## 4. Main Eisel-Lemire Soundness & `many_digits` Sandwich Theorems -/

private theorem packLemire_eq_bv_or {b f : Nat} (hb : b < 2047) (hf : f < 2 ^ 52) :
    packLemireResult (BitVec.ofNat 64 f, BitVec.ofNat 32 b) =
      (BitVec.ofNat 64 b <<< 52) ||| BitVec.ofNat 64 f := by
  unfold packLemireResult
  apply BitVec.eq_of_toNat_eq
  have hb32 : b < 2 ^ 32 := Nat.lt_trans hb (by decide)
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hf64 : f < 2 ^ 64 := Nat.lt_trans hf (by decide)
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hf64]

private theorem pureComputeFloat_sound_core {q : Int} {upper lower shift m0 num den : Nat}
    {e2 s : Int}
    (hnum_pos : 0 < num) (hden_pos : 0 < den)
    (hm0_lo : 2 ^ 53 ≤ m0) (hm0_hi : m0 < 2 ^ 54)
    (he2_s : ((63 + shift : Nat) : Int) + 2 - s = e2 - 52)
    (he2_q : e2 < -1022 → q ≤ -28)
    (hI : InScaledInterval num den s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift)))
    (hno_tie_d : q ≤ -28 → ¬EqScaled num den s (m0 * 2 ^ (64 + shift)))
    (htie_iff : m0 % 2 = 1 → (EqScaled num den s (m0 * 2 ^ (64 + shift)) ↔
      m0 * 2 ^ shift = upper ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23)) :
    packLemireResult (
      if e2 < -1022 then
        if e2 < -1085 then (0#64, 0#32)
        else
          let sh : Nat := (-1022 - e2).toNat
          let m1 : Nat := m0 / 2 ^ sh
          let m2 : Nat := m1 + m1 % 2
          (BitVec.ofNat 64 (m2 / 2), if m2 ≥ 2 ^ 53 then 1#32 else 0#32)
      else
        let m1 : Nat :=
          if m0 * 2 ^ shift == upper ∧ m0 % 4 == 1 ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23 then m0 - 1 else m0
        let m2 : Nat := m1 + m1 % 2
        let carry : Bool := decide (m2 ≥ 2 ^ 54)
        let bexpNat : Nat := (e2 + if carry then 1024 else 1023).toNat
        if bexpNat > 2046 then (0#64, 0x7ff#32)
        else (if carry then 0#64 else BitVec.ofNat 64 (m2 / 2 - 2 ^ 52), BitVec.ofNat 32 bexpNat)) =
      ratToF64 false num den := by
  have hlog_eq : ratLog2 num den = e2 := by
    have h := ratLog2_of_scaled hnum_pos hden_pos hm0_lo hm0_hi hI
    rw [h]; omega
  unfold ratToF64
  dsimp only
  rw [hlog_eq]
  by_cases hsub : e2 < -1022
  · simp only [hsub, ↓reduceIte]
    have hq_le28 : q ≤ -28 := he2_q hsub
    have hmax_sub : max (-1074) (e2 - 52) = -1074 := by omega
    rw [hmax_sub]
    by_cases htiny : e2 < -1085
    · simp only [htiny, ↓reduceIte]
      have hlog_b := isRatLog2_ratLog2 hnum_pos hden_pos
      rw [hlog_eq] at hlog_b
      unfold IsRatLog2 at hlog_b
      have he2_neg : ¬(e2 ≥ 0) := by omega
      simp only [he2_neg, ↓reduceIte] at hlog_b
      have h2num_lt : 2 * (num * 2 ^ 1074) < den := by
        have hlt : 1074 + 1 ≤ (-e2).toNat - 1 := by omega
        generalize (1074 : Nat) = c at hlt ⊢
        have hpow_le : 2 ^ (c + 1) ≤ 2 ^ ((-e2).toNat - 1) :=
          Nat.pow_le_pow_right (by decide) hlt
        have h2eq : 2 * (num * 2 ^ c) = num * 2 ^ (c + 1) := by
          rw [Nat.pow_succ', Nat.mul_left_comm]
        rw [h2eq]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left num hpow_le) hlog_b.2
      unfold scaleByPow2
      have hneg1074 : ¬((-1074 : Int) ≥ 0) := by decide
      simp only [hneg1074, ↓reduceIte]
      rw [Nat.shiftLeft_eq]
      have h1074_eq : (-(-1074 : Int)).toNat = 1074 := by decide
      rw [h1074_eq]
      have hrne0 : rneQuot (num * 2 ^ 1074) den = 0 := by
        apply rneQuot_eq_of_isRneQuot hden_pos
        unfold IsRneQuot; simp only [↓reduceIte]; exact Nat.le_of_lt h2num_lt
      rw [hrne0]
      unfold packF64FromRounded
      simp only [Bool.false_eq_true, ↓reduceIte, hsub, BitVec.zero_or]
      decide
    · simp only [htiny, ↓reduceIte]
      generalize hsh_def : (-1022 - e2).toNat = sh
      generalize hm1_def : m0 / 2 ^ sh = m1
      generalize hm2_def : m1 + m1 % 2 = m2
      have hsh_pos : 1 ≤ sh := by omega
      have hm1_lt : m1 < 2 ^ 53 := by
        rw [← hm1_def]
        apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
        have : 2 ^ 53 * 2 ^ 1 ≤ 2 ^ 53 * 2 ^ sh := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsh_pos)
        have : 2 ^ 54 = 2 ^ 53 * 2 ^ 1 := by decide
        omega
      have hm1_le : m1 * 2 ^ sh ≤ m0 := by
        have := Nat.div_add_mod m0 (2 ^ sh); rw [← hm1_def, Nat.mul_comm]; omega
      have hI_sub : InScaledInterval num den s (m1 * 2 ^ (64 + shift + sh)) ((m1 + 1) * 2 ^ (64 + shift + sh)) := by
        have h2 : m0 + 1 ≤ (m1 + 1) * 2 ^ sh := by
          have hdm := Nat.div_add_mod m0 (2 ^ sh)
          have hml : m0 % 2 ^ sh < 2 ^ sh := Nat.mod_lt m0 (Nat.pow_pos (by decide))
          rw [← hm1_def, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
        rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm m1, Nat.mul_right_comm (m1 + 1)]
        exact inScaledInterval_mono hI (Nat.mul_le_mul_right _ hm1_le) (Nat.mul_le_mul_right _ h2)
      have hhalf := rneQuot_of_scaled_half (a := 63 + shift + sh)
        (by simpa only [show 63 + shift + sh + 1 = 64 + shift + sh by omega] using hI_sub)
      dsimp only at hhalf
      have he_sub : ((63 + shift + sh : Nat) : Int) + 2 - s = -1074 := by omega
      rw [he_sub] at hhalf
      have hd_pos : 0 < (scaleByPow2 num den (-1074)).2 := by
        unfold scaleByPow2; have : ¬((-1074 : Int) ≥ 0) := by decide
        simp only [this, ↓reduceIte]; exact hden_pos
      have hrne := rneQuot_from_half_bits hd_pos hhalf.1 hhalf.2.1
      have hno_sub_tie : ¬EqScaled num den s (m1 * 2 ^ (64 + shift + sh)) := by
        intro heq
        have hstrict : ¬EqScaled num den s (m0 * 2 ^ (64 + shift)) := hno_tie_d hq_le28
        unfold InScaledInterval at hI; unfold EqScaled at heq hstrict
        rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm m1] at heq
        by_cases hs : s ≥ 0 <;> simp only [hs, ↓reduceIte] at hI heq hstrict
        · have hge := hI.1
          have hle : m1 * 2 ^ sh * 2 ^ (64 + shift) * den ≤ m0 * 2 ^ (64 + shift) * den :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm1_le)
          omega
        · have hge := hI.1
          have hle : m1 * 2 ^ sh * 2 ^ (64 + shift) * (den * 2 ^ (-s).toNat) ≤ m0 * 2 ^ (64 + shift) * (den * 2 ^ (-s).toNat) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm1_le)
          omega
      have hne_2p : 2 * (scaleByPow2 num den (-1074)).1 ≠ m1 * (scaleByPow2 num den (-1074)).2 := by
        intro h
        exact hno_sub_tie (by simpa only [show 63 + shift + sh + 1 = 64 + shift + sh by omega] using hhalf.2.2.mp h)
      have hrne_eq : rneQuot (scaleByPow2 num den (-1074)).1 (scaleByPow2 num den (-1074)).2 = m2 / 2 := by
        rw [hrne, ← hm2_def]
        by_cases hev : m1 % 2 = 0
        · simp only [hev, ↓reduceIte, Nat.add_zero]
        · simp only [hev, hne_2p, and_false, ↓reduceIte]; omega
      rw [hrne_eq]
      unfold packF64FromRounded
      simp only [Bool.false_eq_true, ↓reduceIte, hsub, BitVec.zero_or]
      by_cases hcarry : m2 ≥ 2 ^ 53
      · have hm2_eq : m2 = 2 ^ 53 := by omega
        have hdiv : m2 / 2 = 2 ^ 52 := by rw [hm2_eq]
        simp only [hcarry, hdiv, ↓reduceIte]
        decide
      · have hne52 : (m2 / 2 == 1 <<< 52) = false := beq_false_of_ne (by
          have : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
          omega)
        simp only [hcarry, hne52, Bool.false_eq_true, ↓reduceIte]
        unfold packLemireResult
        have h0 : BitVec.zeroExtend 64 0#32 <<< 52 = 0#64 := by decide
        rw [h0, BitVec.zero_or]
  · simp only [hsub, ↓reduceIte]
    generalize hm1_def : (if (m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23 then m0 - 1 else m0) = m1
    generalize hm2_def : m1 + m1 % 2 = m2
    have hmax_norm : max (-1074) (e2 - 52) = e2 - 52 := by omega
    rw [hmax_norm]
    have hhalf := rneQuot_of_scaled_half (a := 63 + shift)
      (by simpa only [show 63 + shift + 1 = 64 + shift by omega] using hI)
    dsimp only at hhalf
    rw [he2_s] at hhalf
    have hd_pos : 0 < (scaleByPow2 num den (e2 - 52)).2 := by
      unfold scaleByPow2; split
      · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hden_pos (Nat.pow_pos (by decide))
      · exact hden_pos
    have hrne := rneQuot_from_half_bits hd_pos hhalf.1 hhalf.2.1
    have hrne_eq : rneQuot (scaleByPow2 num den (e2 - 52)).1 (scaleByPow2 num den (e2 - 52)).2 = m2 / 2 := by
      rw [hrne, ← hm2_def, ← hm1_def]
      by_cases hm0_ev : m0 % 2 = 0
      · have hnotTie : ¬((m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23) := by
          intro h; have := beq_iff_eq.mp h.2.1; omega
        simp only [hm0_ev, hnotTie, ↓reduceIte, Nat.add_zero]
      · have hm0_odd : m0 % 2 = 1 := by omega
        simp only [hm0_ev, ↓reduceIte]
        by_cases hm0_4 : m0 % 4 = 1
        · have hiff_tie : (2 * (scaleByPow2 num den (e2 - 52)).1 = m0 * (scaleByPow2 num den (e2 - 52)).2) ↔
              ((m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23) := by
            rw [hhalf.2.2, show 63 + shift + 1 = 64 + shift by omega, htie_iff hm0_odd]
            simp [beq_iff_eq, hm0_4]
          by_cases ht : (m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23
          · have ht2 := hiff_tie.mpr ht
            have hif : (if (m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23 then m0 - 1 else m0) = m0 - 1 := by
              split
              · rfl
              · contradiction
            rw [hif]
            simp only [hm0_4, ht2, and_self, ↓reduceIte]; omega
          · have ht2 : ¬(2 * (scaleByPow2 num den (e2 - 52)).1 = m0 * (scaleByPow2 num den (e2 - 52)).2) :=
              fun h => ht (hiff_tie.mp h)
            have hif : (if (m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23 then m0 - 1 else m0) = m0 := by
              split
              · contradiction
              · rfl
            rw [hif]
            simp only [hm0_4, ht2, and_false, ↓reduceIte]; omega
        · have hnotTie : ¬((m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23) := by
            intro h; have := beq_iff_eq.mp h.2.1; omega
          simp only [hm0_4, hnotTie, false_and, ↓reduceIte]; omega
    rw [hrne_eq]
    have hm1_bounds : 2 ^ 53 ≤ m1 ∧ m1 < 2 ^ 54 := by
      rw [← hm1_def]
      split
      · rename_i ht
        have hm4 : m0 % 4 = 1 := beq_iff_eq.mp ht.2.1
        have h253_mod : (2 ^ 53 : Nat) % 4 = 0 := by decide
        omega
      · exact ⟨hm0_lo, hm0_hi⟩
    have hm2_bounds : 2 ^ 53 ≤ m2 ∧ m2 ≤ 2 ^ 54 := by omega
    unfold packF64FromRounded
    simp only [Bool.false_eq_true, ↓reduceIte, hsub, BitVec.zero_or]
    have h153 : (1 <<< 53 : Nat) = 2 ^ 53 := by decide
    rw [h153]
    by_cases hcarry : m2 ≥ 2 ^ 54
    · have hm2_eq : m2 = 2 ^ 54 := by omega
      have hdiv53 : m2 / 2 = 2 ^ 53 := by rw [hm2_eq]
      have hdec_true : decide (m2 ≥ 2 ^ 54) = true := decide_eq_true hcarry
      simp only [hdec_true, hdiv53, beq_self_eq_true, ↓reduceIte]
      by_cases hovf : (e2 + 1024).toNat > 2046
      · have hovf2 : (e2 + 1024).toNat ≥ 2047 := by omega
        simp only [hovf, hovf2, ↓reduceIte]; decide
      · have hovf2 : ¬((e2 + 1024).toNat ≥ 2047) := by omega
        simp only [hovf, hovf2, ↓reduceIte]
        exact packLemire_eq_bv_or (by omega) (by decide)
    · have hm2_lt : m2 < 2 ^ 54 := by omega
      have hdiv_lt : m2 / 2 < 2 ^ 53 := by
        have : 2 ^ 54 = 2 * 2 ^ 53 := by decide
        omega
      have hdiv_ge : 2 ^ 52 ≤ m2 / 2 := by
        have : 2 ^ 53 = 2 * 2 ^ 52 := by decide
        omega
      have hdec_false : decide (m2 ≥ 2 ^ 54) = false := decide_eq_false hcarry
      have hbeq_false : (m2 / 2 == 2 ^ 53) = false := beq_false_of_ne (by omega)
      simp only [hdec_false, hbeq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hovf : (e2 + 1023).toNat > 2046
      · have hovf2 : (e2 + 1023).toNat ≥ 2047 := by omega
        simp only [hovf, hovf2, ↓reduceIte]; decide
      · have hovf2 : ¬((e2 + 1023).toNat ≥ 2047) := by omega
        simp only [hovf, hovf2, ↓reduceIte]
        have h253 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
        have hfrac_lt : m2 / 2 - 2 ^ 52 < 2 ^ 52 :=
          Nat.sub_lt_left_of_lt_add hdiv_ge (by rw [← h253]; exact hdiv_lt)
        exact packLemire_eq_bv_or (by omega) hfrac_lt

theorem pureComputeFloat_sound {q : Int} {w : Nat} (hw : w < 2 ^ 64)
    (hok : (pureComputeFloat q w).2.msb = false) :
    packLemireResult (pureComputeFloat q w) = decToF64 false w q := by
  by_cases hzero : q < -342 ∨ w == 0
  · unfold pureComputeFloat
    simp only [hzero, ↓reduceIte]
    rcases hzero with hq | hw0
    · by_cases hw0' : w = 0
      · subst hw0'; rw [decToF64_zero]; decide
      · rw [decToF64_tiny_neg_exp (by omega) hw hq]; decide
    · have hw0' : w = 0 := beq_iff_eq.mp hw0
      subst hw0'; rw [decToF64_zero]; decide
  · have hq1 : -342 ≤ q := by omega
    have hw1 : 0 < w := by
      have : ¬(w = 0) := fun h => hzero (Or.inr (beq_iff_eq.mpr h))
      omega
    by_cases hbig : q > 308
    · unfold pureComputeFloat
      simp only [hzero, hbig, ↓reduceIte]
      rw [decToF64_huge_pos_exp hw1 hbig]; decide
    · have hq2 : q ≤ 308 := by omega
      unfold pureComputeFloat at hok ⊢
      simp only [hzero, hbig, ↓reduceIte] at hok ⊢
      let lz : Nat := 63 - Nat.log2 w
      let wNorm : Nat := w * 2 ^ lz
      let entry := powerOfFive128 (q + 342).toNat
      let prod0 : Nat := entry.1.toNat * wNorm
      let upper0 : Nat := prod0 / 2 ^ 64
      let lower0 : Nat := prod0 % 2 ^ 64
      let resUL :=
        if upper0 % 512 == 511 then
          let prod1 : Nat := (entry.2.toNat * wNorm) / 2 ^ 64
          let s : Nat := lower0 + prod1
          (upper0 + s / 2 ^ 64, s % 2 ^ 64)
        else (upper0, lower0)
      let upper : Nat := resUL.1
      let lower : Nat := resUL.2
      have hnobail : ¬((q < -27 ∨ q > 55) ∧ lower == 2 ^ 64 - 1) := by
        intro hb
        change (if (q < -27 ∨ q > 55) ∧ lower == 2 ^ 64 - 1 then (0#64, 0xffffffff#32) else _).2.msb = false at hok
        split at hok
        · exact absurd hok (by decide)
        · contradiction
      change packLemireResult (if (q < -27 ∨ q > 55) ∧ lower == 2 ^ 64 - 1 then _ else _) = _
      simp only [hnobail, ↓reduceIte]
      have ⟨hm0_lo, hm0_hi, _hup_lt, _hub_cases, hI, hno_tie_d, htie_iff⟩ :=
        lemire_core_bounds hq1 hq2 hw1 hw hnobail
      dsimp only at hm0_lo hm0_hi hI hno_tie_d htie_iff
      let upperbit : Nat := upper / 2 ^ 63
      let k : Int := Int.ediv (217706 * q) 65536
      let e2 : Int := (upperbit : Int) - (lz : Int) + k + 63
      let shift : Nat := upperbit + 9
      let m0 : Nat := upper / 2 ^ shift
      let num : Nat := if q ≥ 0 then w * 10 ^ q.toNat else w
      let den : Nat := if q ≥ 0 then 1 else 10 ^ (-q).toNat
      let s : Int := 63 + (lz : Int) - k
      change 2 ^ 53 ≤ m0 at hm0_lo
      change m0 < 2 ^ 54 at hm0_hi
      change InScaledInterval num den s (m0 * 2 ^ (64 + shift)) ((m0 + 1) * 2 ^ (64 + shift)) at hI
      change q ≤ -28 → ¬EqScaled num den s (m0 * 2 ^ (64 + shift)) at hno_tie_d
      change m0 % 2 = 1 → (EqScaled num den s (m0 * 2 ^ (64 + shift)) ↔
        m0 * 2 ^ shift = upper ∧ lower < 2 ∧ -4 ≤ q ∧ q ≤ 23) at htie_iff
      have hnum_pos : 0 < num := by
        dsimp only [num]; split
        · exact Nat.mul_pos hw1 (Nat.pow_pos (by decide))
        · exact hw1
      have hden_pos : 0 < den := by
        dsimp only [den]; split
        · decide
        · exact Nat.pow_pos (by decide)
      have he2_s : ((63 + shift : Nat) : Int) + 2 - s = e2 - 52 := by
        dsimp only [e2, shift, s]; omega
      have he2_q : e2 < -1022 → q ≤ -28 := by
        intro hsub
        by_cases hge : -27 ≤ q
        · exfalso
          have h1 : Int.ediv (-5898240) 65536 ≤ Int.ediv (217706 * q) 65536 :=
            Int.ediv_le_ediv (by decide : (0 : Int) < 65536) (by omega)
          have h2 : Int.ediv (-5898240) 65536 = -90 := by decide
          have hk_lo : -90 ≤ k := by dsimp only [k]; omega
          have hlz_le : lz ≤ 63 := by dsimp only [lz]; omega
          dsimp only [e2] at hsub
          omega
        · omega
      rw [decToF64_eq_ratToF64 false hw1 q]
      have hrhs : (if q ≥ 0 then ratToF64 false (w * 10 ^ q.toNat) 1 else ratToF64 false w (10 ^ (-q).toNat)) =
          ratToF64 false num den := by
        by_cases hq0 : q ≥ 0 <;> simp only [hq0, ↓reduceIte, num, den]
      rw [hrhs]
      exact pureComputeFloat_sound_core hnum_pos hden_pos hm0_lo hm0_hi he2_s he2_q hI hno_tie_d htie_iff

/-- `many_digits` interval sandwich: if `compute_float(e, w)` and `compute_float(e, w + 1)` both
    succeed with the same `(mant, bexp)` and `w * 10^e ≤ trueSig * 10^trueExp ≤ (w + 1) * 10^e`,
    then `packLemireResult` equals `decToF64 false trueSig trueExp`. -/
theorem pureComputeFloat_sandwich {w trueSig : Nat} {e trueExp : Int}
    (hw1 : 0 < w) (hw2 : w + 1 < 2 ^ 64) (hsig : 0 < trueSig)
    (hok : (pureComputeFloat e w).2.msb = false)
    (hsame : pureComputeFloat e (w + 1) = pureComputeFloat e w)
    (hlo : (if e ≥ 0 then w * 10 ^ e.toNat else w) * (if trueExp ≥ 0 then 1 else 10 ^ (-trueExp).toNat) ≤
           (if trueExp ≥ 0 then trueSig * 10 ^ trueExp.toNat else trueSig) * (if e ≥ 0 then 1 else 10 ^ (-e).toNat))
    (hhi : (if trueExp ≥ 0 then trueSig * 10 ^ trueExp.toNat else trueSig) * (if e ≥ 0 then 1 else 10 ^ (-e).toNat) ≤
           (if e ≥ 0 then (w + 1) * 10 ^ e.toNat else w + 1) * (if trueExp ≥ 0 then 1 else 10 ^ (-trueExp).toNat)) :
    packLemireResult (pureComputeFloat e w) = decToF64 false trueSig trueExp := by
  have h1 := pureComputeFloat_sound (Nat.lt_trans (Nat.lt_succ_self w) hw2) hok
  have hok2 : (pureComputeFloat e (w + 1)).2.msb = false := by rw [hsame]; exact hok
  have h2 := pureComputeFloat_sound hw2 hok2
  rw [hsame] at h2
  have hle1 := decToF64_mono hw1 hsig hlo
  have hle2 := decToF64_mono hsig (by omega : 0 < w + 1) hhi
  rw [← h1] at hle1
  rw [← h2] at hle2
  exact BitVec.eq_of_toNat_eq (by omega)

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
