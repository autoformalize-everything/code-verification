/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonModel
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecDragon

/-!
# Pure Bridge: `dragonFormatShortestPure` ↔ `Pure.Float.dragonShortest`
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonBridge`)

Proves `DragonValid` and byte-for-byte agreement between `dragonFormatShortestPure` and
`VerifiedLibraries.RustStd.Pure.Float.dragonShortest` for every nonzero finite `f64` decoded by
`Pure.Float.decodeF64`, plus `dragonFormatShortestPureSpec`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.RustStd.Pure.Float

/-! ## 9. Pure Bridge to `VerifiedLibraries.RustStd.Pure.Float.dragonShortest` -/


private theorem clz64_loop_eq_leadingZeros64_go :
    ∀ (k a n : Nat), k + a = 64 → n < 2 ^ k →
      Arm64.countLeadingZeros.loop (BitVec.ofNat 64 n) k = leadingZeros64.go n k a
  | 0, a, n, hka, _ => by
    rw [Arm64.countLeadingZeros.loop, leadingZeros64.go.eq_1]; omega
  | k' + 1, a, n, hka, hlt => by
    rw [Arm64.countLeadingZeros.loop, leadingZeros64.go.eq_2]
    have hpow2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    have hbit : (BitVec.ofNat 64 n).getLsbD k' = decide (n ≥ 2 ^ k') := by
      rw [BitVec.getLsbD_ofNat]
      have hk64 : decide (k' < 64) = true := decide_eq_true (by omega)
      rw [hk64, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hge : n ≥ 2 ^ k'
      · have hdiv : n / 2 ^ k' = 1 := by
          have hpos : 0 < 2 ^ k' := Nat.pow_pos (by decide)
          have h1 : 1 ≤ n / 2 ^ k' := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have h2 : n / 2 ^ k' < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          omega
        rw [hdiv, decide_eq_true hge]; decide
      · have hdiv : n / 2 ^ k' = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv, decide_eq_false hge]; decide
    rw [hbit]
    by_cases hge : n ≥ 2 ^ k'
    · rw [decide_eq_true hge]; simp only [hge, ↓reduceIte]; omega
    · rw [decide_eq_false hge]; simp only [hge, Bool.false_eq_true, ↓reduceIte]
      exact clz64_loop_eq_leadingZeros64_go k' (a + 1) n (by omega) (by omega)

private theorem clz64_eq_leadingZeros64 {n : Nat} (hlt : n < 2 ^ 64) :
    Arm64.countLeadingZeros (BitVec.ofNat 64 n) = leadingZeros64 n :=
  clz64_loop_eq_leadingZeros64_go 64 0 n rfl hlt

private theorem leadingZeros64_go_bounds :
    ∀ (k a n : Nat), k + a = 64 → n < 2 ^ k → 0 < n →
      let lz := leadingZeros64.go n k a
      lz < 64 ∧ 2 ^ (63 - lz) ≤ n ∧ n < 2 ^ (64 - lz)
  | 0, _, n, _, hlt, hpos => by simp at hlt; omega
  | k' + 1, a, n, hka, hlt, hpos => by
    dsimp only
    rw [leadingZeros64.go.eq_2]
    by_cases hge : n ≥ 2 ^ k'
    · simp only [hge, ↓reduceIte]
      refine ⟨by omega, ?_, ?_⟩
      · rwa [show 63 - a = k' by omega]
      · rwa [show 64 - a = k' + 1 by omega]
    · simp only [hge, ↓reduceIte]
      exact leadingZeros64_go_bounds k' (a + 1) n (by omega) (by omega) hpos

private theorem leadingZeros64_bounds_55 {n : Nat} (hge2 : 2 ≤ n) (hlt : n < 2 ^ 55) :
    9 ≤ leadingZeros64 n ∧ leadingZeros64 n ≤ 62 := by
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide))
  have ⟨hlz64, hlo, hhi⟩ := leadingZeros64_go_bounds 64 0 n rfl hn64 (by omega)
  dsimp only [leadingZeros64]
  constructor
  · exact Nat.le_of_not_lt fun h => by
      have h55 : 55 ≤ 63 - leadingZeros64.go n 64 0 := by omega
      have := Nat.le_trans (Nat.pow_le_pow_right (by decide) h55) hlo
      omega
  · exact Nat.le_of_not_lt fun h => by
      have h1 : 64 - leadingZeros64.go n 64 0 ≤ 1 := by omega
      have := Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) h1)
      omega

private theorem bv64_ofInt_shr32_truncate16_toInt {P : Int}
    (hlo : (-2 ^ 47 : Int) ≤ P) (hhi : P < 2 ^ 47) :
    (((BitVec.ofInt 64 P) >>> 32).truncate 16).toInt = P.ediv (2 ^ 32) := by
  have htoNat : (BitVec.ofInt 64 P).toNat = (P % (2 ^ 64 : Int)).toNat := by
    rw [BitVec.toNat_ofInt]; rfl
  have hsh : (((BitVec.ofInt 64 P) >>> 32).truncate 16).toNat =
      ((P % (2 ^ 64 : Int)).toNat / 2 ^ 32) % 2 ^ 16 := by
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, htoNat]
  rw [BitVec.toInt_eq_toNat_cond, hsh]
  change _ = P / (2 ^ 32 : Int)
  split <;> omega

private theorem dragonInitK_eq_estimateScalingFactor {mant plus : Nat} {exp : Int}
    (hge : 1 ≤ mant + plus) (hlt : mant + plus < 2 ^ 64)
    (hexp_lo : -1076 ≤ exp) (hexp_hi : exp ≤ 970) :
    dragonInitK (BitVec.ofNat 64 mant) (BitVec.ofNat 64 plus) (BitVec.ofInt 16 exp) =
      estimateScalingFactor (mant + plus) exp := by
  unfold dragonInitK estimateScalingFactor
  have hmp_sub : BitVec.ofNat 64 mant + BitVec.ofNat 64 plus - 1#64 =
      BitVec.ofNat 64 (mant + plus - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm64 : mant < 2 ^ 64 := by omega
    have hp64 : plus < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hp64, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : mant + plus - 1 < 2 ^ 64)]
    omega
  rw [hmp_sub, clz64_eq_leadingZeros64 (by omega)]
  let lz : Nat := leadingZeros64 (mant + plus - 1)
  have hlz64 : lz ≤ 64 := by
    by_cases hz : mant + plus - 1 = 0
    · have : leadingZeros64 0 = 64 := by decide
      simp [lz, hz, this]
    · have ⟨h, _, _⟩ := leadingZeros64_go_bounds 64 0 (mant + plus - 1) rfl (by omega) (by omega)
      exact Nat.le_of_lt h
  have hexp16 : (BitVec.ofInt 16 exp).toInt = exp := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hv36_sub : (BitVec.ofInt 16 exp).signExtend 64 - BitVec.ofNat 64 lz =
      BitVec.ofInt 64 (exp - (lz : Int)) := by
    apply BitVec.eq_of_toInt_eq
    have hsx : ((BitVec.ofInt 16 exp).signExtend 64).toInt = exp := by
      rw [BitVec.toInt_signExtend_of_le (by decide), hexp16]
    have hlz_int : (BitVec.ofNat 64 lz).toInt = (lz : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      split <;> omega
    rw [BitVec.toInt_sub, hsx, hlz_int, BitVec.toInt_ofInt]
  have hv36_trunc : ((BitVec.ofInt 64 (exp - (lz : Int))).truncate 32).toInt = exp - (lz : Int) := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    split <;> omega
  have hv36_eq : (((BitVec.ofInt 16 exp).signExtend 64 - BitVec.ofNat 64 lz).truncate 32).signExtend 64 =
      BitVec.ofInt 64 (exp - (lz : Int)) := by
    apply BitVec.eq_of_toInt_eq
    rw [hv36_sub, BitVec.toInt_signExtend_of_le (by decide), hv36_trunc, BitVec.toInt_ofInt]
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  have hmul_eq : (0x1344135080#64 : BitVec 64) +
      BitVec.ofInt 64 (exp - (lz : Int)) * (0x4d104d42#32).signExtend 64 =
      BitVec.ofInt 64 ((64 - (lz : Int) + exp) * 1292913986) := by
    apply BitVec.eq_of_toInt_eq
    have hc1 : (0x1344135080#64 : BitVec 64).toInt = 64 * 1292913986 := by decide
    have hc2 : ((0x4d104d42#32 : BitVec 32).signExtend 64).toInt = 1292913986 := by decide
    have ha : (BitVec.ofInt 64 (exp - (lz : Int))).toInt = exp - (lz : Int) := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [BitVec.toInt_add, BitVec.toInt_mul, hc1, ha, hc2, BitVec.toInt_ofInt]
    have h1 : ((exp - (lz : Int)) * 1292913986).bmod (2 ^ 64) = (exp - (lz : Int)) * 1292913986 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [h1]
    have h2 : (64 * 1292913986 + (exp - (lz : Int)) * 1292913986) =
        (64 - (lz : Int) + exp) * 1292913986 := by omega
    rw [h2]
  show ((((0x1344135080#64 +
      (((BitVec.ofInt 16 exp).signExtend 64 - BitVec.ofNat 64 lz).truncate 32).signExtend 64 *
      (0x4d104d42#32).signExtend 64) >>> 32).truncate 16).toInt) =
    ((64 - (lz : Int) + exp) * 1292913986).ediv (2 ^ 32)
  rw [hv36_eq, hmul_eq]
  exact bv64_ofInt_shr32_truncate16_toInt (by omega) (by omega)

private theorem pow10_le_pow2_coarse (n : Nat) :
    10 ^ n ≤ 2 ^ (10 * (n / 3) + 4 * (n % 3)) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv => lhs; rw [hdiv, Nat.pow_add, Nat.pow_mul]
  rw [Nat.pow_add, Nat.pow_mul]
  have h3 : (10 ^ 3) ^ (n / 3) ≤ (2 ^ 10) ^ (n / 3) := Nat.pow_le_pow_left (by decide) _
  have hr : 10 ^ (n % 3) ≤ 2 ^ (4 * (n % 3)) := by
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide
  exact Nat.mul_le_mul h3 hr

private theorem pow10_le_pow2_of_308 {n : Nat} (h : n ≤ 308) : 10 ^ n ≤ 2 ^ 1030 :=
  Nat.le_trans (pow10_le_pow2_coarse n) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem pow10_le_pow2_of_16 {n : Nat} (h : n ≤ 16) : 10 ^ n ≤ 2 ^ 54 :=
  Nat.le_trans (pow10_le_pow2_coarse n) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem pow10_le_pow2_of_324 {n : Nat} (h : n ≤ 324) : 10 ^ n ≤ 2 ^ 1080 :=
  Nat.le_trans (pow10_le_pow2_coarse n) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem est_k0_bounds {lz : Nat} {exp : Int}
    (hlz_lo : 9 ≤ lz) (hlz_hi : lz ≤ 62) (hexp_lo : -1076 ≤ exp) (hexp_hi : exp ≤ 970) :
    let k0 : Int := ((64 - (lz : Int) + exp) * 1292913986) / (2 ^ 32 : Int)
    (-324 : Int) ≤ k0 ∧ k0 ≤ 308 ∧
    (0 ≤ exp → 0 ≤ k0) ∧
    (exp < 0 → 0 ≤ k0 → (-exp).toNat ≤ 55 ∧ k0.toNat ≤ 16) := by
  dsimp only
  refine ⟨by omega, by omega, fun _ => by omega, fun _ _ => ⟨by omega, by omega⟩⟩

private theorem dragonExtractDigit_eq_flat (sv sc : Nat) :
    dragonExtractDigit sv sc =
      let sv1 := if 8 * sc ≤ sv then sv - 8 * sc else sv
      let d1 := if 8 * sc ≤ sv then 8 else 0
      let sv2 := if 4 * sc ≤ sv1 then sv1 - 4 * sc else sv1
      let d2 := if 4 * sc ≤ sv1 then d1 + 4 else d1
      let sv3 := if 2 * sc ≤ sv2 then sv2 - 2 * sc else sv2
      let d3 := if 2 * sc ≤ sv2 then d2 + 2 else d2
      (if sc ≤ sv3 then d3 + 1 else d3, if sc ≤ sv3 then sv3 - sc else sv3) := by
  unfold dragonExtractDigit
  by_cases h8 : 8 * sc ≤ sv <;> simp only [h8, ↓reduceIte]
  · by_cases h4 : 4 * sc ≤ sv - 8 * sc <;> simp only [h4, ↓reduceIte]
    · by_cases h2 : 2 * sc ≤ sv - 8 * sc - 4 * sc <;> simp only [h2, ↓reduceIte]
      · by_cases h1 : sc ≤ sv - 8 * sc - 4 * sc - 2 * sc <;> simp only [h1, ↓reduceIte]
      · by_cases h1 : sc ≤ sv - 8 * sc - 4 * sc <;> simp only [h1, ↓reduceIte]
    · by_cases h2 : 2 * sc ≤ sv - 8 * sc <;> simp only [h2, ↓reduceIte]
      · by_cases h1 : sc ≤ sv - 8 * sc - 2 * sc <;> simp only [h1, ↓reduceIte]
      · by_cases h1 : sc ≤ sv - 8 * sc <;> simp only [h1, ↓reduceIte]
  · by_cases h4 : 4 * sc ≤ sv <;> simp only [h4, ↓reduceIte]
    · by_cases h2 : 2 * sc ≤ sv - 4 * sc <;> simp only [h2, ↓reduceIte]
      · by_cases h1 : sc ≤ sv - 4 * sc - 2 * sc <;> simp only [h1, ↓reduceIte]
      · by_cases h1 : sc ≤ sv - 4 * sc <;> simp only [h1, ↓reduceIte]
    · by_cases h2 : 2 * sc ≤ sv <;> simp only [h2, ↓reduceIte]
      · by_cases h1 : sc ≤ sv - 2 * sc <;> simp only [h1, ↓reduceIte]
      · by_cases h1 : sc ≤ sv <;> simp only [h1, ↓reduceIte]

private theorem dragonExtractDigit_of_mul_add {q r sc : Nat} (hq : q < 10) (hr : r < sc) :
    dragonExtractDigit (sc * q + r) sc = (q, r) := by
  rw [dragonExtractDigit_eq_flat]
  dsimp only
  match q with
  | 0 =>
    simp only [show ¬(8 * sc ≤ sc * 0 + r) by omega, show ¬(4 * sc ≤ sc * 0 + r) by omega,
      show ¬(2 * sc ≤ sc * 0 + r) by omega, show ¬(sc ≤ sc * 0 + r) by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 1 =>
    simp only [show ¬(8 * sc ≤ sc * 1 + r) by omega, show ¬(4 * sc ≤ sc * 1 + r) by omega,
      show ¬(2 * sc ≤ sc * 1 + r) by omega, show sc ≤ sc * 1 + r by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 2 =>
    simp only [show ¬(8 * sc ≤ sc * 2 + r) by omega, show ¬(4 * sc ≤ sc * 2 + r) by omega,
      show 2 * sc ≤ sc * 2 + r by omega, show ¬(sc ≤ sc * 2 + r - 2 * sc) by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 3 =>
    simp only [show ¬(8 * sc ≤ sc * 3 + r) by omega, show ¬(4 * sc ≤ sc * 3 + r) by omega,
      show 2 * sc ≤ sc * 3 + r by omega, show sc ≤ sc * 3 + r - 2 * sc by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 4 =>
    simp only [show ¬(8 * sc ≤ sc * 4 + r) by omega, show 4 * sc ≤ sc * 4 + r by omega,
      show ¬(2 * sc ≤ sc * 4 + r - 4 * sc) by omega, show ¬(sc ≤ sc * 4 + r - 4 * sc) by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 5 =>
    simp only [show ¬(8 * sc ≤ sc * 5 + r) by omega, show 4 * sc ≤ sc * 5 + r by omega,
      show ¬(2 * sc ≤ sc * 5 + r - 4 * sc) by omega, show sc ≤ sc * 5 + r - 4 * sc by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 6 =>
    simp only [show ¬(8 * sc ≤ sc * 6 + r) by omega, show 4 * sc ≤ sc * 6 + r by omega,
      show 2 * sc ≤ sc * 6 + r - 4 * sc by omega, show ¬(sc ≤ sc * 6 + r - 4 * sc - 2 * sc) by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 7 =>
    simp only [show ¬(8 * sc ≤ sc * 7 + r) by omega, show 4 * sc ≤ sc * 7 + r by omega,
      show 2 * sc ≤ sc * 7 + r - 4 * sc by omega, show sc ≤ sc * 7 + r - 4 * sc - 2 * sc by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 8 =>
    simp only [show 8 * sc ≤ sc * 8 + r by omega, show ¬(4 * sc ≤ sc * 8 + r - 8 * sc) by omega,
      show ¬(2 * sc ≤ sc * 8 + r - 8 * sc) by omega, show ¬(sc ≤ sc * 8 + r - 8 * sc) by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | 9 =>
    simp only [show 8 * sc ≤ sc * 9 + r by omega, show ¬(4 * sc ≤ sc * 9 + r - 8 * sc) by omega,
      show ¬(2 * sc ≤ sc * 9 + r - 8 * sc) by omega, show sc ≤ sc * 9 + r - 8 * sc by omega, ↓reduceIte, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  | k + 10 => omega

private theorem dragonExtractDigit_eq_div_mod {sv sc : Nat} (hsc : 0 < sc) (hlt : sv < 10 * sc) :
    dragonExtractDigit sv sc = (sv / sc, sv % sc) := by
  have hq : sv / sc < 10 := (Nat.div_lt_iff_lt_mul hsc).mpr (by omega)
  have hdm : sv = sc * (sv / sc) + sv % sc := (Nat.div_add_mod sv sc).symm
  have hrm : sv % sc < sc := Nat.mod_lt sv hsc
  conv => lhs; rw [hdm]
  exact dragonExtractDigit_of_mul_add hq hrm

private theorem dragonRoundUpAux_eq_roundUpRev :
    ∀ (rev : List Nat), rev ≠ [] → (∀ c ∈ rev, c < 10) →
      match roundUpRev rev with
      | (rev', none) =>
        dragonRoundUpAux (rev.map (fun c => BitVec.ofNat 8 (0x30 + c))) =
          some (rev'.map (fun c => BitVec.ofNat 8 (0x30 + c)))
      | (rev', some c) =>
        dragonRoundUpAux (rev.map (fun c => BitVec.ofNat 8 (0x30 + c))) = none ∧
        c = 0 ∧ rev' = List.replicate (rev.length - 1) 0 ++ [1]
  | [], hne, _ => absurd rfl hne
  | [d], _, hall => by
    have hd : d < 10 := hall d (by simp)
    by_cases h9 : d = 9
    · subst h9
      rw [roundUpRev.eq_2]
      simp [dragonRoundUpAux]
    · rw [roundUpRev.eq_4 d [] (fun h => absurd h h9) h9]
      simp only [List.map, dragonRoundUpAux]
      have hne9 : (BitVec.ofNat 8 (0x30 + d) == 0x39#8) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [hne9]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  | d :: a :: rest, _, hall => by
    have hd : d < 10 := hall d (by simp)
    have hrest_ne : a :: rest ≠ [] := List.cons_ne_nil a rest
    have hrest_all : ∀ c ∈ a :: rest, c < 10 := fun c hc => hall c (List.mem_cons_of_mem d hc)
    by_cases h9 : d = 9
    · subst h9
      rw [roundUpRev.eq_3 (a :: rest) hrest_ne]
      have ih := dragonRoundUpAux_eq_roundUpRev (a :: rest) hrest_ne hrest_all
      cases hru : roundUpRev (a :: rest) with
      | mk rev' carry =>
        rw [hru] at ih
        cases carry with
        | none =>
          show dragonRoundUpAux (0x39#8 :: (a :: rest).map (fun c => BitVec.ofNat 8 (0x30 + c))) =
            some (0x30#8 :: rev'.map (fun c => BitVec.ofNat 8 (0x30 + c)))
          simp only [dragonRoundUpAux, beq_self_eq_true, ↓reduceIte, ih, Option.map_some]
        | some c =>
          rcases ih with ⟨haux, rfl, hrev'⟩
          refine ⟨?_, rfl, ?_⟩
          · show dragonRoundUpAux (0x39#8 :: (a :: rest).map (fun c => BitVec.ofNat 8 (0x30 + c))) = none
            simp only [dragonRoundUpAux, beq_self_eq_true, ↓reduceIte, haux, Option.map_none]
          · rw [hrev']; simp [List.replicate_succ]
    · rw [roundUpRev.eq_4 d (a :: rest) (fun h => absurd h h9) h9]
      simp only [List.map, dragonRoundUpAux]
      have hne9 : (BitVec.ofNat 8 (0x30 + d) == 0x39#8) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [hne9]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

private theorem dragonRoundUp_eq_applyRoundUp {rev : List Nat} {k : Int}
    (hne : rev ≠ []) (hall : ∀ c ∈ rev, c < 10) :
    dragonRoundUp (rev.reverse.map (fun c => BitVec.ofNat 8 (0x30 + c))) k =
      ((applyRoundUp rev k).1.map (fun c => BitVec.ofNat 8 (0x30 + c)),
       (applyRoundUp rev k).2) := by
  unfold dragonRoundUp applyRoundUp
  rw [← List.map_reverse, List.reverse_reverse]
  have haux := dragonRoundUpAux_eq_roundUpRev rev hne hall
  cases hru : roundUpRev rev with
  | mk rev' carry =>
    rw [hru] at haux
    cases carry with
    | none =>
      rw [haux]; simp [List.map_reverse]
    | some c =>
      rcases haux with ⟨hnone, rfl, hrev'⟩
      rw [hnone, hrev']
      have hlen : 1 ≤ rev.length := by cases rev with | nil => exact absurd rfl hne | cons _ _ => simp
      simp only [List.length_map, List.length_reverse, Prod.mk.injEq, and_true]
      rw [show (0 :: (List.replicate (rev.length - 1) 0 ++ [1])).reverse =
          1 :: List.replicate rev.length 0 by
        rw [List.reverse_cons, List.reverse_append, List.reverse_replicate]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        congr 1
        rw [show rev.length = (rev.length - 1) + 1 by omega, List.replicate_succ']
        simp]
      simp [List.map_replicate]

private theorem pureDragonLoop_rev_suffix (inclusive : Bool) (scale : Nat) :
    ∀ (fuel mant minus plus : Nat) (rev : List Nat),
      ∃ pfx : List Nat,
        (dragonLoop inclusive scale fuel mant minus plus rev).1 = pfx ++ rev ∧
        pfx.length ≤ fuel
  | 0, _, _, _, rev => by
    rw [dragonLoop.eq_1]; exact ⟨[], rfl, Nat.le_refl 0⟩
  | fuel + 1, mant, minus, plus, rev => by
    rw [dragonLoop.eq_2]
    split
    · exact ⟨[mant / scale], rfl, by simp⟩
    · obtain ⟨pfx, hpfx, hlen⟩ :=
        pureDragonLoop_rev_suffix inclusive scale fuel (mant % scale * 10) (minus * 10) (plus * 10)
          (mant / scale :: rev)
      refine ⟨pfx ++ [mant / scale], ?_, by simp; omega⟩
      rw [hpfx, List.append_assoc]; rfl

private theorem roundUpRev_ge10_last :
    ∀ (pfx : List Nat) (d0 : Nat), 10 ≤ d0 →
      ∃ c ∈ (applyRoundUp (pfx ++ [d0]) 0).1, 10 ≤ c := by
  intro pfx d0 hd0
  suffices h : ∀ (xs : List Nat),
      match roundUpRev (xs ++ [d0]) with
      | (rev', none) => ∃ c ∈ rev', 10 ≤ c
      | (rev', some _) => False by
    have h0 := h pfx
    unfold applyRoundUp
    cases hru : roundUpRev (pfx ++ [d0]) with
    | mk rev' carry =>
      rw [hru] at h0
      cases carry with
      | none =>
        rcases h0 with ⟨c, hc, h10⟩
        exact ⟨c, List.mem_reverse.mpr hc, h10⟩
      | some _ => exact h0.elim
  intro xs
  induction xs with
  | nil =>
    simp only [List.nil_append]
    rw [roundUpRev.eq_4 d0 [] (by omega) (by omega)]
    exact ⟨d0 + 1, by simp, by omega⟩
  | cons a rest ih =>
    simp only [List.cons_append]
    have hne : rest ++ [d0] ≠ [] := by simp
    by_cases h9 : a = 9
    · subst h9
      rw [roundUpRev.eq_3 (rest ++ [d0]) hne]
      cases hru : roundUpRev (rest ++ [d0]) with
      | mk rev' carry =>
        rw [hru] at ih
        cases carry with
        | none =>
          rcases ih with ⟨c, hc, h10⟩
          exact ⟨c, List.mem_cons_of_mem 0 hc, h10⟩
        | some _ => exact ih
    · rw [roundUpRev.eq_4 a (rest ++ [d0]) (fun h => absurd h h9) h9]
      exact ⟨d0, by simp, hd0⟩

private theorem applyRoundUp_fst_eq_of_k (rev : List Nat) (k : Int) :
    (applyRoundUp rev k).1 = (applyRoundUp rev 0).1 := by
  unfold applyRoundUp
  cases roundUpRev rev with
  | mk rev' carry => cases carry <;> rfl

/-- If `dragonLoop` stops strictly before exhausting `fuel` (which follows from output length `< fuel`),
    then `dragonMirrorLoop` matches `dragonLoop` and satisfies `DragonLoopSafe`. -/
private theorem dragonLoop_match_and_safe
    (inclusive : Bool) (sc bufLen : Nat) (k : Int)
    (hsc_pos : 0 < sc) (hsc_bnd : sc < 2 ^ 1077) :
    ∀ (fuel rem sv sml smh : Nat) (rev revOut : List Nat) (mantFinal : Nat) (down up : Bool),
      dragonLoop inclusive sc fuel sv sml smh rev = (revOut, mantFinal, down, up) →
      let res := if up && (!down || decide (mantFinal * 2 ≥ sc)) then applyRoundUp revOut k else (revOut.reverse, k)
      revOut.length < rev.length + fuel →
      revOut.length ≤ bufLen →
      rem = bufLen - rev.length →
      sv < 10 * sc →
      sml < 2 ^ 1140 →
      smh < 2 ^ 1140 →
      (∀ c ∈ res.1, c < 10) →
      (∀ c ∈ rev, c < 10) →
      DragonLoopSafe inclusive sc bufLen rem sv sml smh rev.length ∧
      dragonMirrorLoop inclusive sc k rem sv sml smh (rev.reverse.map (fun c => BitVec.ofNat 8 (0x30 + c))) =
        some (res.1.map (fun c => BitVec.ofNat 8 (0x30 + c)), res.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem sv sml smh rev revOut mantFinal down up hloop
    rw [dragonLoop.eq_1] at hloop
    rcases Prod.mk.inj hloop with ⟨rfl, _⟩
    dsimp only
    intro hlt_fuel _ _ _ _ _ _ _
    omega
  | succ fuel ih =>
    intro rem sv sml smh rev revOut mantFinal down up hloop
    dsimp only
    intro hlt_fuel hle_buf hrem hsv hsml hsmh hres_lt10 hrev_lt10
    rw [dragonLoop.eq_2] at hloop
    have hextr : dragonExtractDigit sv sc = (sv / sc, sv % sc) := dragonExtractDigit_eq_div_mod hsc_pos hsv
    have hd_lt10 : sv / sc < 10 := (Nat.div_lt_iff_lt_mul hsc_pos).mpr (by omega)
    have hmod_lt : sv % sc < sc := Nat.mod_lt sv hsc_pos
    have hpow_1081 : 10 * sc < 2 ^ 1280 := by
      have h1 : 10 * sc < 16 * 2 ^ 1077 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsc_bnd (by decide))
          (Nat.mul_le_mul_right _ (by decide))
      have h2 : 16 * 2 ^ 1077 < 2 ^ 1280 := by
        rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by decide)
      exact Nat.lt_trans h1 h2
    have hpow_1140 : (2 ^ 1140 : Nat) + 2 ^ 1077 < 2 ^ 1280 := by
      have h1 : (2 ^ 1077 : Nat) ≤ 2 ^ 1140 := Nat.pow_le_pow_right (by decide) (by decide)
      have h2 : (2 ^ 1140 : Nat) * 2 < 2 ^ 1280 := by
        rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by decide)
      exact Nat.lt_of_le_of_lt (by rw [Nat.mul_two]; exact Nat.add_le_add_left h1 _) h2
    have h1140_lt_1280 : (2 ^ 1140 : Nat) < 2 ^ 1280 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hsv_1280 : sv < 2 ^ 1280 := Nat.lt_trans hsv hpow_1081
    have hsml_1280 : sml < 2 ^ 1280 := Nat.lt_trans hsml h1140_lt_1280
    have hsmh_1280 : smh < 2 ^ 1280 := Nat.lt_trans hsmh h1140_lt_1280
    have hup_1280 : sv % sc + smh < 2 ^ 1280 := by
      have hmod_1077 : sv % sc < 2 ^ 1077 := Nat.lt_trans hmod_lt hsc_bnd
      have hadd : sv % sc + smh < 2 ^ 1077 + 2 ^ 1140 := Nat.add_lt_add hmod_1077 hsmh
      rw [Nat.add_comm (2 ^ 1077)] at hadd
      exact Nat.lt_trans hadd hpow_1140
    have hdbl_1280 : 2 * (sv % sc) < 2 ^ 1280 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmod_lt (by decide))
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right sc (by decide : 2 ≤ 10)) hpow_1081)
    have hlow_eq : cmpLtRounding inclusive (sv % sc) sml =
        decide (if inclusive then sv % sc ≤ sml else sv % sc < sml) := by
      unfold cmpLtRounding; cases inclusive <;> rfl
    have hhigh_eq : cmpLtRounding inclusive sc (sv % sc + smh) =
        decide (if inclusive then sc ≤ sv % sc + smh else sc < sv % sc + smh) := by
      unfold cmpLtRounding; cases inclusive <;> rfl
    have hcur_lt : rev.length < bufLen := by
      by_cases hcond : (cmpLtRounding inclusive (sv % sc) sml ||
          cmpLtRounding inclusive sc (sv % sc + smh)) = true
      · simp only [hcond, ↓reduceIte] at hloop
        rcases Prod.mk.inj hloop with ⟨rfl, _⟩
        simp at hle_buf; omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hloop
        obtain ⟨pfx, hpfx, _⟩ := pureDragonLoop_rev_suffix inclusive sc fuel
          (sv % sc * 10) (sml * 10) (smh * 10) (sv / sc :: rev)
        rw [hloop] at hpfx; dsimp only at hpfx; rw [hpfx] at hle_buf; simp at hle_buf; omega
    obtain ⟨rem', hrem_eq⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
    rw [hrem_eq]
    by_cases hcond : (cmpLtRounding inclusive (sv % sc) sml ||
        cmpLtRounding inclusive sc (sv % sc + smh)) = true
    · simp only [hcond, ↓reduceIte] at hloop
      rcases Prod.mk.inj hloop with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
      have hstop_prop : (if inclusive then sv % sc ≤ sml else sv % sc < sml) ∨
          (if inclusive then sc ≤ sv % sc + smh else sc < sv % sc + smh) := by
        rw [hlow_eq, hhigh_eq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
        exact hcond
      constructor
      · refine DragonLoopSafe.done hcur_lt hsv_1280 hsml_1280 hsmh_1280
          (by rw [hextr]; exact hup_1280) (by rw [hextr]; exact hstop_prop)
          (fun _ => by rw [hextr]; exact hdbl_1280)
      · unfold dragonMirrorLoop
        rw [hextr]
        dsimp only
        have hstop_b : (decide (if inclusive then sv % sc ≤ sml else sv % sc < sml) ||
            decide (if inclusive then sc ≤ sv % sc + smh else sc < sv % sc + smh)) = true := by
          rwa [← hlow_eq, ← hhigh_eq]
        rw [hstop_b]; simp only [↓reduceIte]
        have hrev'_eq : (rev.reverse.map (fun c => BitVec.ofNat 8 (0x30 + c))) ++
            [BitVec.ofNat 8 (0x30 + sv / sc)] =
            (sv / sc :: rev).reverse.map (fun c => BitVec.ofNat 8 (0x30 + c)) := by
          simp [List.reverse_cons, List.map_append]
        rw [hrev'_eq]
        have hru_cond :
            (decide (if inclusive then sc ≤ sv % sc + smh else sc < sv % sc + smh) &&
              (!decide (if inclusive then sv % sc ≤ sml else sv % sc < sml) || decide (sc ≤ 2 * (sv % sc)))) =
            (cmpLtRounding inclusive sc (sv % sc + smh) &&
              (!cmpLtRounding inclusive (sv % sc) sml || decide (sv % sc * 2 ≥ sc))) := by
          rw [← hlow_eq, ← hhigh_eq]
          congr 2
          by_cases h2 : sc ≤ 2 * (sv % sc)
          · rw [decide_eq_true h2, decide_eq_true (by omega)]
          · rw [decide_eq_false h2, decide_eq_false (by omega)]
        rw [hru_cond]
        split
        · rw [dragonRoundUp_eq_applyRoundUp (List.cons_ne_nil _ _)
            (fun c hc => by rcases List.mem_cons.mp hc with rfl | h; exact hd_lt10; exact hrev_lt10 c h)]
        · simp [List.map_reverse]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hloop
      have hcond_f : (cmpLtRounding inclusive (sv % sc) sml ||
          cmpLtRounding inclusive sc (sv % sc + smh)) = false := Bool.eq_false_iff.mpr hcond
      rw [hlow_eq, hhigh_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hcond_f
      rcases hcond_f with ⟨hlow_n, hhigh_n⟩
      have hsml_lt_sc : sml < sc := by
        cases inclusive
        · simp only [Bool.false_eq_true, ↓reduceIte] at hlow_n; omega
        · simp only [↓reduceIte] at hlow_n; omega
      have hsmh_le_sc : smh ≤ sc := by
        cases inclusive
        · simp only [Bool.false_eq_true, ↓reduceIte] at hhigh_n; omega
        · simp only [↓reduceIte] at hhigh_n; omega
      have h10sc_1140 : 10 * sc < 2 ^ 1140 := by
        have h1 : 10 * sc < 16 * 2 ^ 1077 :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsc_bnd (by decide))
            (Nat.mul_le_mul_right _ (by decide))
        have h2 : 16 * 2 ^ 1077 < 2 ^ 1140 := by
          rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]
          exact Nat.pow_lt_pow_right (by decide) (by decide)
        exact Nat.lt_trans h1 h2
      have hsv10_10sc : sv % sc * 10 < 10 * sc := by
        rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hmod_lt (by decide)
      have hsml10_1140 : sml * 10 < 2 ^ 1140 := by
        rw [Nat.mul_comm]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hsml_lt_sc (by decide)) h10sc_1140
      have hsmh10_1140 : smh * 10 < 2 ^ 1140 := by
        rw [Nat.mul_comm]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10 hsmh_le_sc) h10sc_1140
      have hnext := ih rem' (sv % sc * 10) (sml * 10) (smh * 10) (sv / sc :: rev)
        revOut mantFinal down up hloop
        (by simp; omega) hle_buf (by simp; omega)
        hsv10_10sc hsml10_1140 hsmh10_1140 hres_lt10
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | h; exact hd_lt10; exact hrev_lt10 c h)
      rcases hnext with ⟨hsafe_next, hloop_next⟩
      constructor
      · refine DragonLoopSafe.step hcur_lt hsv_1280 hsml_1280 hsmh_1280
          (by rw [hextr]; exact hup_1280) (by rw [hextr]; exact hlow_n) (by rw [hextr]; exact hhigh_n)
          (by rw [hextr]; exact Nat.lt_trans hsv10_10sc hpow_1081)
          (Nat.lt_trans hsml10_1140 h1140_lt_1280)
          (Nat.lt_trans hsmh10_1140 h1140_lt_1280)
          (by rw [hextr]; exact hsafe_next)
      · unfold dragonMirrorLoop
        rw [hextr]
        dsimp only
        have hstop_f : (decide (if inclusive then sv % sc ≤ sml else sv % sc < sml) ||
            decide (if inclusive then sc ≤ sv % sc + smh else sc < sv % sc + smh)) = false := by
          rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          exact ⟨hlow_n, hhigh_n⟩
        rw [hstop_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hrev'_eq : (rev.reverse.map (fun c => BitVec.ofNat 8 (0x30 + c))) ++
            [BitVec.ofNat 8 (0x30 + sv / sc)] =
            (sv / sc :: rev).reverse.map (fun c => BitVec.ofNat 8 (0x30 + c)) := by
          simp [List.reverse_cons, List.map_append]
        rw [hrev'_eq]
        exact hloop_next

private theorem mk_teDragonValid
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {k0 : Int} {svA smlA smhA scA sv0 sml0 smh0 sc0 : Nat} {k1 : Int} {sv1 sml1 smh1 sc1 : Nat}
    (hk0_eq : dragonInitK mant plus exp = k0)
    (hpow2_eq : dragonInitPow2 mant minus plus exp = (svA, smlA, smhA, scA))
    (hsv0_eq : (if 0 ≤ k0 then (svA, smlA, smhA, scA * 10 ^ k0.toNat)
      else let m := 10 ^ (-k0).toNat; (svA * m, smlA * m, smhA * m, scA)) = (sv0, sml0, smh0, sc0))
    (hinit_eq : dragonInitState mant minus plus exp inclusive = (k1, sv1, sml1, smh1, sc1))
    (hmant_ne : mant ≠ 0#64) (hminus_ne : minus ≠ 0#64) (hplus_ne : plus ≠ 0#64)
    (hmp_lt : mant.toNat + plus.toNat < 2 ^ 64) (hminus_le : minus.toNat ≤ mant.toNat)
    (hbuf17 : 17 ≤ bufLen) (hbuf64 : bufLen < 2 ^ 64)
    (hexp_lo : (-1279 : Int) ≤ exp.toInt) (hexp_hi : exp.toInt ≤ 1279)
    (hk0_lo : (-511 : Int) ≤ k0) (hk0_hi : k0 ≤ 511)
    (hsvA : svA < 2 ^ 1280) (hsmlA : smlA < 2 ^ 1280) (hsmhA : smhA < 2 ^ 1280) (hscA : scA < 2 ^ 1280)
    (hsv0 : sv0 < 2 ^ 1280) (hsml0 : sml0 < 2 ^ 1280) (hsmh0 : smh0 < 2 ^ 1280) (hsc0 : sc0 < 2 ^ 1280)
    (hup0 : sv0 + smh0 < 2 ^ 1280) (h8sc0 : 8 * sc0 < 2 ^ 1280)
    (hsv1 : sv1 < 2 ^ 1280) (hsml1 : sml1 < 2 ^ 1280) (hsmh1 : smh1 < 2 ^ 1280)
    (hsafe : DragonLoopSafe inclusive sc1 bufLen bufLen sv1 sml1 smh1 0)
    (hlen : ∀ ds kF, dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (ds, kF) →
      ds.length ≤ bufLen) :
    DragonValid mant minus plus exp inclusive bufLen := by
  unfold DragonValid
  rw [hk0_eq, hpow2_eq]
  dsimp only
  rw [hsv0_eq, hinit_eq]
  dsimp only [dragonPostInitValid]
  exact ⟨hmant_ne, hminus_ne, hplus_ne, hmp_lt, hminus_le, hbuf17, hbuf64,
    hexp_lo, hexp_hi, hk0_lo, hk0_hi, hsvA, hsmlA, hsmhA, hscA,
    hsv0, hsml0, hsmh0, hsc0, hup0, h8sc0, hsv1, hsml1, hsmh1, hsafe, hlen⟩

private theorem dragon_bridge_core {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d)) {bufLen : Nat}
    (hbuf17 : 17 ≤ bufLen) (hbuf64 : bufLen < 2 ^ 64) :
    let mantBv := BitVec.ofNat 64 d.mant
    let minusBv := BitVec.ofNat 64 d.minus
    let plusBv := BitVec.ofNat 64 d.plus
    let expBv := BitVec.ofInt 16 d.exp
    DragonValid mantBv minusBv plusBv expBv d.inclusive bufLen ∧
    dragonFormatShortestPure mantBv minusBv plusBv expBv d.inclusive bufLen =
      some ((dragonShortest d).1.map (fun c => BitVec.ofNat 8 (0x30 + c)),
            BitVec.ofInt 16 (dragonShortest d).2) := by
  have hdv := decodeF64_valid hdec
  have hsound := dragonShortest_sound hdec
  dsimp only
  let mantBv := BitVec.ofNat 64 d.mant
  let minusBv := BitVec.ofNat 64 d.minus
  let plusBv := BitVec.ofNat 64 d.plus
  let expBv := BitVec.ofInt 16 d.exp
  have hm_ge := hdv.hmant_ge
  have hminus_eq := hdv.hminus_eq
  have hplus_b := hdv.hplus_bounds
  have hhi_lt := hdv.hhi_lt
  have hexp_lo := hdv.hexp_lo
  have hexp_hi := hdv.hexp_hi
  have hm_lt55 : d.mant < 2 ^ 55 := by omega
  have hmp_lt55 : d.mant + d.plus < 2 ^ 55 := by omega
  have hm_lt64 : d.mant < 2 ^ 64 := by omega
  have hminus_lt64 : d.minus < 2 ^ 64 := by omega
  have hplus_lt64 : d.plus < 2 ^ 64 := by omega
  have hmp_lt64 : d.mant + d.plus < 2 ^ 64 := by omega
  have hm_toNat : mantBv.toNat = d.mant := by simp [mantBv, Nat.mod_eq_of_lt hm_lt64]
  have hminus_toNat : minusBv.toNat = d.minus := by simp [minusBv, Nat.mod_eq_of_lt hminus_lt64]
  have hplus_toNat : plusBv.toNat = d.plus := by simp [plusBv, Nat.mod_eq_of_lt hplus_lt64]
  have hexp_toInt : expBv.toInt = d.exp := by
    simp only [expBv, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmant_ne : mantBv ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hm_toNat] at this; simp at this; omega
  have hminus_ne : minusBv ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hminus_toNat] at this; simp at this; omega
  have hplus_ne : plusBv ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hplus_toNat] at this; simp at this; omega
  -- Identify `dragonInitK` with `estimateScalingFactor`
  obtain ⟨k0, hk0_est⟩ : ∃ k0, k0 = estimateScalingFactor (d.mant + d.plus) d.exp := ⟨_, rfl⟩
  have hk0_eq : dragonInitK mantBv plusBv expBv = k0 :=
    (dragonInitK_eq_estimateScalingFactor (by omega) hmp_lt64 hexp_lo hexp_hi).trans hk0_est.symm
  have ⟨hlz_lo, hlz_hi⟩ := leadingZeros64_bounds_55 (n := d.mant + d.plus - 1) (by omega) (by omega)
  have hk0_div : k0 = ((64 - (leadingZeros64 (d.mant + d.plus - 1) : Int) + d.exp) * 1292913986) / (2 ^ 32 : Int) := hk0_est
  have ⟨hk0_lo, hk0_hi, hk0_nn_of_exp, hk0_neg_exp_bounds⟩ :=
    est_k0_bounds hlz_lo hlz_hi hexp_lo hexp_hi
  rw [← hk0_div] at hk0_lo hk0_hi hk0_nn_of_exp hk0_neg_exp_bounds
  -- Identify `dragonInitPow2` with `(mant0, minus0, plus0, scale0)`
  let mant0 := if d.exp ≥ 0 then d.mant * 2 ^ d.exp.toNat else d.mant
  let minus0 := if d.exp ≥ 0 then d.minus * 2 ^ d.exp.toNat else d.minus
  let plus0 := if d.exp ≥ 0 then d.plus * 2 ^ d.exp.toNat else d.plus
  let scale0 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  have hpow2_eq : dragonInitPow2 mantBv minusBv plusBv expBv = (mant0, minus0, plus0, scale0) := by
    unfold dragonInitPow2
    rw [hm_toNat, hminus_toNat, hplus_toNat, hexp_toInt]
    by_cases h : 0 ≤ d.exp <;> simp [h, mant0, minus0, plus0, scale0]
  -- Establish `< 2 ^ 1140` / `< 2 ^ 1077` bounds on `(mant0, ..., scale0)` and `(mant1, ..., scale1)`
  let mant1 := if k0 ≥ 0 then mant0 else mant0 * 10 ^ (-k0).toNat
  let minus1 := if k0 ≥ 0 then minus0 else minus0 * 10 ^ (-k0).toNat
  let plus1 := if k0 ≥ 0 then plus0 else plus0 * 10 ^ (-k0).toNat
  let scale1 := if k0 ≥ 0 then scale0 * 10 ^ k0.toNat else scale0
  have hsc1_pos : 0 < scale1 := by
    dsimp only [scale1, scale0]
    split <;> split
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    · decide
    · exact Nat.pow_pos (by decide)
  have hboundsA : mant0 < 2 ^ 1025 ∧ minus0 < 2 ^ 1025 ∧ plus0 < 2 ^ 1025 ∧ scale0 < 2 ^ 1077 := by
    dsimp only [mant0, minus0, plus0, scale0]
    by_cases h : d.exp ≥ 0
    · simp only [h, ↓reduceIte]
      have he : d.exp.toNat ≤ 970 := by omega
      have h2e : 2 ^ d.exp.toNat ≤ 2 ^ 970 := Nat.pow_le_pow_right (by decide) he
      have hm1025 : d.mant * 2 ^ d.exp.toNat < 2 ^ 1025 := by
        have := Nat.mul_lt_mul_of_lt_of_le hm_lt55 h2e (Nat.pow_pos (by decide))
        rwa [← Nat.pow_add] at this
      have hml1025 : d.minus * 2 ^ d.exp.toNat < 2 ^ 1025 := by
        have : d.minus < 2 ^ 55 := by omega
        have := Nat.mul_lt_mul_of_lt_of_le this h2e (Nat.pow_pos (by decide))
        rwa [← Nat.pow_add] at this
      have hpl1025 : d.plus * 2 ^ d.exp.toNat < 2 ^ 1025 := by
        have : d.plus < 2 ^ 55 := by omega
        have := Nat.mul_lt_mul_of_lt_of_le this h2e (Nat.pow_pos (by decide))
        rwa [← Nat.pow_add] at this
      exact ⟨hm1025, hml1025, hpl1025, by have : 1 < 2 ^ 1077 := Nat.one_lt_two_pow (by decide); exact this⟩
    · simp only [h, ↓reduceIte]
      have he : (-d.exp).toNat ≤ 1076 := by omega
      have h2e : 2 ^ (-d.exp).toNat < 2 ^ 1077 :=
        Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) he) (Nat.pow_lt_pow_right (by decide) (by decide))
      have h55 : (2 ^ 55 : Nat) ≤ 2 ^ 1025 := Nat.pow_le_pow_right (by decide) (by decide)
      exact ⟨Nat.lt_of_lt_of_le hm_lt55 h55,
        Nat.lt_of_lt_of_le (by omega) h55,
        Nat.lt_of_lt_of_le (by omega) h55, h2e⟩
  have hbounds0 : mant1 + plus1 < 2 ^ 1136 ∧ minus1 < 2 ^ 1136 ∧ scale1 < 2 ^ 1077 := by
    dsimp only [mant1, minus1, plus1, scale1, mant0, minus0, plus0, scale0]
    by_cases he : d.exp ≥ 0
    · have hk_nn : k0 ≥ 0 := hk0_nn_of_exp he
      simp only [he, hk_nn, ↓reduceIte]
      have he970 : d.exp.toNat ≤ 970 := Int.toNat_le.mpr hexp_hi
      have h2e : 2 ^ d.exp.toNat ≤ 2 ^ 970 := Nat.pow_le_pow_right (by decide) he970
      have hmp1025 : d.mant * 2 ^ d.exp.toNat + d.plus * 2 ^ d.exp.toNat < 2 ^ 1025 := by
        rw [← Nat.add_mul]
        have := Nat.mul_lt_mul_of_lt_of_le hmp_lt55 h2e (Nat.pow_pos (by decide))
        rwa [← Nat.pow_add] at this
      have hml1025 : d.minus * 2 ^ d.exp.toNat < 2 ^ 1025 := by
        have hml55 : d.minus < 2 ^ 55 := by rw [hminus_eq]; decide
        have := Nat.mul_lt_mul_of_lt_of_le hml55 h2e (Nat.pow_pos (by decide))
        rwa [← Nat.pow_add] at this
      have hk308 : k0.toNat ≤ 308 := Int.toNat_le.mpr hk0_hi
      have h10k : 10 ^ k0.toNat ≤ 2 ^ 1030 := pow10_le_pow2_of_308 hk308
      have h1025 : (2 ^ 1025 : Nat) ≤ 2 ^ 1136 := Nat.pow_le_pow_right (by decide) (by decide)
      have h1030 : (2 ^ 1030 : Nat) < 2 ^ 1077 := Nat.pow_lt_pow_right (by decide) (by decide)
      exact ⟨Nat.lt_of_lt_of_le hmp1025 h1025, Nat.lt_of_lt_of_le hml1025 h1025,
        by rw [Nat.one_mul]; exact Nat.lt_of_le_of_lt h10k h1030⟩
    · by_cases hk_nn : k0 ≥ 0
      · simp only [he, hk_nn, ↓reduceIte]
        have ⟨he55, hk16⟩ := hk0_neg_exp_bounds (Int.lt_of_not_ge he) hk_nn
        have h2e : 2 ^ (-d.exp).toNat ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) he55
        have h10k : 10 ^ k0.toNat ≤ 2 ^ 54 := pow10_le_pow2_of_16 hk16
        have hsc109 : 2 ^ (-d.exp).toNat * 10 ^ k0.toNat ≤ 2 ^ 109 := by
          have := Nat.mul_le_mul h2e h10k
          rwa [← Nat.pow_add] at this
        have h55 : (2 ^ 55 : Nat) ≤ 2 ^ 1136 := Nat.pow_le_pow_right (by decide) (by decide)
        have h109 : (2 ^ 109 : Nat) < 2 ^ 1077 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hml55 : d.minus < 2 ^ 55 := by rw [hminus_eq]; decide
        exact ⟨Nat.lt_of_lt_of_le hmp_lt55 h55,
          Nat.lt_of_lt_of_le hml55 h55,
          Nat.lt_of_le_of_lt hsc109 h109⟩
      · simp only [he, hk_nn, ↓reduceIte]
        have hm324 : (-k0).toNat ≤ 324 := Int.toNat_le.mpr (Int.neg_le_of_neg_le hk0_lo)
        have h10m : 10 ^ (-k0).toNat ≤ 2 ^ 1080 := pow10_le_pow2_of_324 hm324
        have hmp1135 : d.mant * 10 ^ (-k0).toNat + d.plus * 10 ^ (-k0).toNat < 2 ^ 1135 := by
          rw [← Nat.add_mul]
          have := Nat.mul_lt_mul_of_lt_of_le hmp_lt55 h10m (Nat.pow_pos (by decide))
          rwa [← Nat.pow_add] at this
        have hml1135 : d.minus * 10 ^ (-k0).toNat < 2 ^ 1135 := by
          have hml55 : d.minus < 2 ^ 55 := by rw [hminus_eq]; decide
          have := Nat.mul_lt_mul_of_lt_of_le hml55 h10m (Nat.pow_pos (by decide))
          rwa [← Nat.pow_add] at this
        have h1135 : (2 ^ 1135 : Nat) ≤ 2 ^ 1136 := Nat.pow_le_pow_right (by decide) (by decide)
        have he1076 : (-d.exp).toNat ≤ 1076 := Int.toNat_le.mpr (Int.neg_le_of_neg_le hexp_lo)
        have hsc1077 : 2 ^ (-d.exp).toNat < 2 ^ 1077 :=
          Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) he1076) (Nat.pow_lt_pow_right (by decide) (by decide))
        exact ⟨Nat.lt_of_lt_of_le hmp1135 h1135, Nat.lt_of_lt_of_le hml1135 h1135, hsc1077⟩
  -- Unfold `dragonShortest d` to relate `(k1, sv1, sml1, smh1, sc1)` and `dragonLoop`
  let bumpK : Bool := cmpLtRounding d.inclusive scale1 (mant1 + plus1)
  let k1 : Int := if bumpK then k0 + 1 else k0
  let sv1 : Nat := if bumpK then mant1 else mant1 * 10
  let sml1 : Nat := if bumpK then minus1 else minus1 * 10
  let smh1 : Nat := if bumpK then plus1 else plus1 * 10
  have hinit_eq : dragonInitState mantBv minusBv plusBv expBv d.inclusive =
      (k1, sv1, sml1, smh1, scale1) := by
    unfold dragonInitState
    rw [hk0_eq, hpow2_eq]
    dsimp only [dragonInitFromPow2, k1, sv1, sml1, smh1, bumpK, cmpLtRounding, mant1, minus1, plus1, scale1]
    by_cases hk : 0 ≤ k0
    · simp only [hk, ↓reduceIte]
      cases d.inclusive
      · by_cases hb : scale0 * 10 ^ k0.toNat < mant0 + plus0 <;> simp [hb]
      · by_cases hb : scale0 * 10 ^ k0.toNat ≤ mant0 + plus0 <;> simp [hb]
    · simp only [hk, ↓reduceIte]
      cases d.inclusive
      · by_cases hb : scale0 < mant0 * 10 ^ (-k0).toNat + plus0 * 10 ^ (-k0).toNat <;> simp [hb]
      · by_cases hb : scale0 ≤ mant0 * 10 ^ (-k0).toNat + plus0 * 10 ^ (-k0).toNat <;> simp [hb]
  have hpure_eq : dragonShortest d =
      match dragonLoop d.inclusive scale1 20 sv1 sml1 smh1 [] with
      | (rev, mantFinal, down, up) =>
        if up && (!down || decide (mantFinal * 2 ≥ scale1)) then
          applyRoundUp rev k1
        else (rev.reverse, k1) := by
    unfold dragonShortest
    rw [← hk0_est]
    by_cases hb : cmpLtRounding d.inclusive scale1 (mant1 + plus1) = true
    · change (match if cmpLtRounding d.inclusive scale1 (mant1 + plus1) = true then
          (k0 + 1, mant1, minus1, plus1) else (k0, mant1 * 10, minus1 * 10, plus1 * 10) with
        | (k, mant2, minus2, plus2) =>
          match dragonLoop d.inclusive scale1 20 mant2 minus2 plus2 [] with
          | (rev, mantFinal, down, up) =>
            if up && (!down || decide (mantFinal * 2 ≥ scale1)) then applyRoundUp rev k else (rev.reverse, k)) = _
      dsimp only [k1, sv1, sml1, smh1, bumpK]
      simp only [hb, ↓reduceIte]
    · change (match if cmpLtRounding d.inclusive scale1 (mant1 + plus1) = true then
          (k0 + 1, mant1, minus1, plus1) else (k0, mant1 * 10, minus1 * 10, plus1 * 10) with
        | (k, mant2, minus2, plus2) =>
          match dragonLoop d.inclusive scale1 20 mant2 minus2 plus2 [] with
          | (rev, mantFinal, down, up) =>
            if up && (!down || decide (mantFinal * 2 ≥ scale1)) then applyRoundUp rev k else (rev.reverse, k)) = _
      dsimp only [k1, sv1, sml1, smh1, bumpK]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
  -- Extract `sv1 < 10 * scale1` and `revOut.length ≤ 17 < 20` from `dragonShortest_sound hdec`
  obtain ⟨⟨revOut, mantFinal, down, up⟩, hloop_res⟩ :
      ∃ t, dragonLoop d.inclusive scale1 20 sv1 sml1 smh1 [] = t := ⟨_, rfl⟩
  have hpure_eq2 : dragonShortest d =
      if up && (!down || decide (mantFinal * 2 ≥ scale1)) then
        applyRoundUp revOut k1
      else (revOut.reverse, k1) := by
    rw [hpure_eq, hloop_res]
  obtain ⟨⟨dsOut, kOut⟩, hds_def⟩ : ∃ p, dragonShortest d = p := ⟨_, rfl⟩
  rw [hds_def] at hsound
  rcases hsound with ⟨_, hds_lt10, _, hds_len17, _⟩
  have hds_eq_if : (dsOut, kOut) =
      if up && (!down || decide (mantFinal * 2 ≥ scale1)) then
        applyRoundUp revOut k1
      else (revOut.reverse, k1) := hds_def.symm.trans hpure_eq2
  have hrevOut_len : revOut.length ≤ 17 := by
    by_cases hru_flag : (up && (!down || decide (mantFinal * 2 ≥ scale1))) = true
    · simp only [hru_flag, ↓reduceIte] at hds_eq_if
      have hds_fst : dsOut = (applyRoundUp revOut k1).1 := (Prod.mk.inj hds_eq_if).1
      rw [hds_fst] at hds_len17
      unfold applyRoundUp at hds_len17
      cases hru : roundUpRev revOut with
      | mk rev' carry =>
        rw [hru] at hds_len17
        have hlen_le : revOut.length ≤ rev'.length := by
          have aux : ∀ xs : List Nat, xs.length ≤ (roundUpRev xs).1.length := by
            intro xs
            induction xs with
            | nil => rw [roundUpRev.eq_1]; simp
            | cons a rs ih =>
              cases rs with
              | nil =>
                by_cases h9 : a = 9
                · subst h9; rw [roundUpRev.eq_2]; simp
                · rw [roundUpRev.eq_4 a [] (fun h => absurd h h9) h9]; simp
              | cons b rs' =>
                by_cases h9 : a = 9
                · subst h9
                  rw [roundUpRev.eq_3 (b :: rs') (List.cons_ne_nil _ _)]
                  cases hsub : roundUpRev (b :: rs') with
                  | mk r1 c1 => rw [hsub] at ih; simp at ih ⊢; omega
                · rw [roundUpRev.eq_4 a (b :: rs') (fun h => absurd h h9) h9]; simp
          have := aux revOut; rw [hru] at this; exact this
        cases carry with
        | none => simp at hds_len17; omega
        | some c => simp at hds_len17; omega
    · simp only [hru_flag, Bool.false_eq_true, ↓reduceIte] at hds_eq_if
      have hds_fst : dsOut = revOut.reverse := (Prod.mk.inj hds_eq_if).1
      rw [hds_fst] at hds_len17
      simp at hds_len17; omega
  have hsv1_lt10sc : sv1 < 10 * scale1 :=
    Nat.lt_of_not_ge fun hge => by
      have hd0_ge10 : 10 ≤ sv1 / scale1 := (Nat.le_div_iff_mul_le hsc1_pos).mpr (by omega)
      have hstep0 : ∃ pfx : List Nat, revOut = pfx ++ [sv1 / scale1] := by
        rw [dragonLoop.eq_2] at hloop_res
        split at hloop_res
        · have := Prod.mk.inj hloop_res
          exact ⟨[], by simpa using this.1.symm⟩
        · obtain ⟨pfx, hpfx, _⟩ := pureDragonLoop_rev_suffix d.inclusive scale1 19
            (sv1 % scale1 * 10) (sml1 * 10) (smh1 * 10) [sv1 / scale1]
          rw [hloop_res] at hpfx
          exact ⟨pfx, hpfx⟩
      rcases hstep0 with ⟨pfx, rfl⟩
      by_cases hru_flag : (up && (!down || decide (mantFinal * 2 ≥ scale1))) = true
      · simp only [hru_flag, ↓reduceIte] at hds_eq_if
        have hds_fst : dsOut = (applyRoundUp (pfx ++ [sv1 / scale1]) k1).1 := (Prod.mk.inj hds_eq_if).1
        obtain ⟨c, hc_mem, hc_ge10⟩ := roundUpRev_ge10_last pfx (sv1 / scale1) hd0_ge10
        rw [← applyRoundUp_fst_eq_of_k (pfx ++ [sv1 / scale1]) k1, ← hds_fst] at hc_mem
        have := hds_lt10 c hc_mem; omega
      · simp only [hru_flag, Bool.false_eq_true, ↓reduceIte] at hds_eq_if
        have hds_fst : dsOut = (pfx ++ [sv1 / scale1]).reverse := (Prod.mk.inj hds_eq_if).1
        have hmem : sv1 / scale1 ∈ dsOut := by rw [hds_fst]; simp
        have := hds_lt10 (sv1 / scale1) hmem; omega
  -- Bounds on `sv1`, `sml1`, `smh1` (`< 2 ^ 1140`)
  have h1136_10 : ∀ x : Nat, x < 2 ^ 1136 → x * 10 < 2 ^ 1140 := fun x hx => by
    have h1 : x * 10 < 2 ^ 1136 * 16 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (by decide)) (Nat.mul_le_mul_left _ (by decide))
    rwa [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add] at h1
  have h1136_1140 : (2 ^ 1136 : Nat) < 2 ^ 1140 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hmant1_1136 : mant1 < 2 ^ 1136 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbounds0.1
  have hplus1_1136 : plus1 < 2 ^ 1136 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbounds0.1
  have hsv1_1140 : sv1 < 2 ^ 1140 := by
    dsimp only [sv1]; split
    · exact Nat.lt_trans hmant1_1136 h1136_1140
    · exact h1136_10 _ hmant1_1136
  have hsml1_1140 : sml1 < 2 ^ 1140 := by
    dsimp only [sml1]; split
    · exact Nat.lt_trans hbounds0.2.1 h1136_1140
    · exact h1136_10 _ hbounds0.2.1
  have hsmh1_1140 : smh1 < 2 ^ 1140 := by
    dsimp only [smh1]; split
    · exact Nat.lt_trans hplus1_1136 h1136_1140
    · exact h1136_10 _ hplus1_1136
  -- Run the simultaneous loop match + `DragonLoopSafe` lemma!
  have hmatch := dragonLoop_match_and_safe d.inclusive scale1 bufLen k1 hsc1_pos hbounds0.2.2
    20 bufLen sv1 sml1 smh1 [] revOut mantFinal down up hloop_res
    (Nat.lt_of_le_of_lt hrevOut_len (by decide))
    (Nat.le_trans hrevOut_len hbuf17)
    (Nat.sub_zero bufLen).symm
    hsv1_lt10sc hsml1_1140 hsmh1_1140
    (by rw [← hds_eq_if]; exact hds_lt10)
    (fun _ h => nomatch h)
  rcases hmatch with ⟨hsafe, hloop_eq⟩
  have hpure_res_eq : dragonFormatShortestPure mantBv minusBv plusBv expBv d.inclusive bufLen =
      some ((dragonShortest d).1.map (fun c => BitVec.ofNat 8 (0x30 + c)),
            BitVec.ofInt 16 (dragonShortest d).2) := by
    rw [hpure_eq2]
    have h1 : dragonFormatShortestPure mantBv minusBv plusBv expBv d.inclusive bufLen =
        dragonFormatShortestFromInit d.inclusive bufLen (k1, sv1, sml1, smh1, scale1) :=
      congrArg (dragonFormatShortestFromInit d.inclusive bufLen) hinit_eq
    rw [h1]
    dsimp only [dragonFormatShortestFromInit]
    simp only [List.reverse_nil, List.map_nil] at hloop_eq
    rw [hloop_eq]
    rfl
  have h1136_1280 : (2 ^ 1136 : Nat) < 2 ^ 1280 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h1140_1280 : (2 ^ 1140 : Nat) < 2 ^ 1280 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h1025_1280 : (2 ^ 1025 : Nat) < 2 ^ 1280 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h1077_1280 : (2 ^ 1077 : Nat) < 2 ^ 1280 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h8sc_1280 : 8 * scale1 < 2 ^ 1280 := by
    have h8_le : 8 * scale1 < 8 * 2 ^ 1077 := Nat.mul_lt_mul_of_pos_left hbounds0.2.2 (by decide)
    have hpow : 8 * 2 ^ 1077 < 2 ^ 1280 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by decide)
    exact Nat.lt_trans h8_le hpow
  have hsv0_eq :
      (if 0 ≤ k0 then (mant0, minus0, plus0, scale0 * 10 ^ k0.toNat)
       else let m := 10 ^ (-k0).toNat; (mant0 * m, minus0 * m, plus0 * m, scale0)) =
      (mant1, minus1, plus1, scale1) := by
    by_cases hk : 0 ≤ k0 <;> simp [hk, mant1, minus1, plus1, scale1]
  refine ⟨?_, hpure_res_eq⟩
  exact mk_teDragonValid hk0_eq hpow2_eq hsv0_eq hinit_eq
    hmant_ne hminus_ne hplus_ne
    (by rw [hm_toNat, hplus_toNat]; exact hmp_lt64)
    (by rw [hminus_toNat, hm_toNat, hminus_eq]; exact Nat.le_trans (by decide : 1 ≤ 2) hm_ge)
    hbuf17 hbuf64
    (by rw [hexp_toInt]; exact Int.le_trans (by decide : (-1279 : Int) ≤ -1076) hexp_lo)
    (by rw [hexp_toInt]; exact Int.le_trans hexp_hi (by decide : (970 : Int) ≤ 1279))
    (Int.le_trans (by decide : (-511 : Int) ≤ -324) hk0_lo)
    (Int.le_trans hk0_hi (by decide : (308 : Int) ≤ 511))
    (Nat.lt_trans hboundsA.1 h1025_1280)
    (Nat.lt_trans hboundsA.2.1 h1025_1280)
    (Nat.lt_trans hboundsA.2.2.1 h1025_1280)
    (Nat.lt_trans hboundsA.2.2.2 h1077_1280)
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbounds0.1) h1136_1280)
    (Nat.lt_trans hbounds0.2.1 h1136_1280)
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbounds0.1) h1136_1280)
    (Nat.lt_trans hbounds0.2.2 h1077_1280)
    (Nat.lt_trans hbounds0.1 h1136_1280)
    h8sc_1280
    (Nat.lt_trans hsv1_1140 h1140_1280)
    (Nat.lt_trans hsml1_1140 h1140_1280)
    (Nat.lt_trans hsmh1_1140 h1140_1280)
    hsafe
    (fun ds kF hEq => by
      rw [hpure_res_eq] at hEq
      have hds_eq := (Prod.mk.inj (Option.some.inj hEq)).1
      rw [← hds_eq, List.length_map, hds_def]
      exact Nat.le_trans hds_len17 hbuf17)

/-- Every finite nonzero `f64` decoded by `Pure.Float.decodeF64` satisfies `DragonValid`
    for any output buffer of length `17 ≤ bufLen < 2 ^ 64`. -/
theorem dragonValid_of_decodeF64 {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d)) {bufLen : Nat}
    (hbuf17 : 17 ≤ bufLen) (hbuf64 : bufLen < 2 ^ 64) :
    DragonValid (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
      (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive bufLen :=
  (dragon_bridge_core hdec hbuf17 hbuf64).1

/-- For every finite nonzero `f64` decoded by `Pure.Float.decodeF64`, the machine-mirror
    `dragonFormatShortestPure` agrees byte-for-byte with `Pure.Float.dragonShortest d`. -/
theorem dragonFormatShortestPure_eq_dragonShortest {bits : BitVec 64} {sign : Bool}
    {d : Decoded} (hdec : decodeF64 bits = (sign, .finite d)) {bufLen : Nat}
    (hbuf17 : 17 ≤ bufLen) (hbuf64 : bufLen < 2 ^ 64) :
    dragonFormatShortestPure (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
      (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive bufLen =
      some ((dragonShortest d).1.map (fun c => BitVec.ofNat 8 (0x30 + c)),
            BitVec.ofInt 16 (dragonShortest d).2) :=
  (dragon_bridge_core hdec hbuf17 hbuf64).2

/-- Convenience ABI specification for `dragon::format_shortest` stated directly in terms of
    `Pure.Float.dragonShortest d` (no `DragonValid` side condition needed by the caller). -/
@[expose] def dragonFormatShortestPureSpec (sretPtr decodedPtr bufPtr : BitVec 64) (dq : Dfrac)
    (d : Decoded) (bufLen : Nat) : AbiSpec where
  stackNeed := 1712
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = decodedPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bufLen ∧
      sretPtr.toNat + 18 ≤ 2 ^ 64 ∧
      bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
      17 ≤ bufLen ∧ bufLen < 2 ^ 64⌝ ∗
    DragonDecodedOwn decodedPtr dq (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
      (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive ∗
    ptsToUninit sretPtr 18 ∗
    ptsToUninit bufPtr bufLen
  post := fun _ _ =>
    let res := dragonShortest d
    let ds := res.1.map (fun c => BitVec.ofNat 8 (0x30 + c))
    let kFinal := BitVec.ofInt 16 res.2
    DragonDecodedOwn decodedPtr dq (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
      (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive ∗
    ptsToU64 sretPtr .full bufPtr ∗
    ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 ds.length) ∗
    ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 kFinal) ∗
    ptsTo bufPtr .full ds ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 ds.length) (bufLen - ds.length)


end VerifiedLibraries.RustStd

end
