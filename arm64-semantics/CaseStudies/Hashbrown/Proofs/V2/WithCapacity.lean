/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V2.Drop
import ProofLib.VDec.V2
import CaseStudies.Hashbrown.Generated.WithCapacityDecomp

/-!
# `hashbrown_with_capacity` Machine Proof (`CaseStudies.Hashbrown.Proofs.WithCapacity`)

Proves `hb_with_capacity_ok` (`HashbrownMapOps.with_capacity_ok`) over `hbWithCapacityAtom`
(`0x225fb8..0x2260f4`, 320 B) via VDec V2 + IPM (`WithCapacityDecomp`), together with reusable
pure/spatial backing-allocation initialization lemmas (`div7_magic_u64`,
`countLeadingZeros_of_pow2_range`, `hw_capacityToBuckets_ge15`,
`ptsToUninit_eq_empty_tableBucketsPrefixOwn`, `split_fresh_table_uninit`,
`replicate_tagEmpty_eq_mirrorCtrlBytes`, `swissTableInv_replicate_empty`,
`ptsTo16_pair_eq_rawMapHdrOwn`) shared with `RehashInPlace` and `ReserveRehash`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated.WithCapacityDecomp

/-! ## 1. Hardware `capacity_to_buckets` & `bucket_mask_to_capacity` Arithmetic -/

/-- Exact 64-bit magic-multiply division `(8 * x) / 7` emitted by LLVM for `hashbrown`'s
    `capacity_to_buckets` (`UMULH` by `0x2492492492492493`, `SUB`, `ADD LSR #1`, `LSR #2`),
    valid for all `x.toNat < 2 ^ 60`. -/
theorem div7_magic_u64 (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    let x8 := x <<< 3
    let magic := 0x2492492492492493#64
    let x9 := (((x8.zeroExtend 128 * magic.zeroExtend 128) >>> 64).truncate 64)
    ((x9 + ((x8 - x9) >>> 1)) >>> 2) = BitVec.ofNat 64 ((8 * x.toNat) / 7) := by
  intro x8 magic x9
  have hx8 : x8.toNat = 8 * x.toNat := by
    dsimp only [x8]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (x.toNat * 8) % 2 ^ 64 = 8 * x.toNat
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmagic : magic.toNat = 2635249153387078803 := rfl
  have hx9 : x9.toNat = (x8.toNat * 2635249153387078803) / 18446744073709551616 := by
    have hx8_128 : x8.toNat % 2 ^ 128 = x8.toNat := Nat.mod_eq_of_lt (by omega)
    have hm_128 : magic.toNat % 2 ^ 128 = 2635249153387078803 := rfl
    dsimp only [x9, BitVec.zeroExtend]
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      hx8_128, hm_128, Nat.shiftRight_eq_div_pow]
    have hprod_lt : x8.toNat * 2635249153387078803 < 2 ^ 128 := by omega
    rw [Nat.mod_eq_of_lt hprod_lt]
    have hq_lt : (x8.toNat * 2635249153387078803) / 2 ^ 64 < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt hq_lt
  have hx9_le : x9 ≤ x8 := by
    rw [BitVec.le_def]; omega
  have hsub : ((x8 - x9) >>> 1).toNat = (x8.toNat - x9.toNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hx9_le, Nat.shiftRight_eq_div_pow]
  have hadd : (x9 + ((x8 - x9) >>> 1)).toNat = x9.toNat + (x8.toNat - x9.toNat) / 2 := by
    rw [BitVec.toNat_add, hsub]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hadd, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  change (x9.toNat + (x8.toNat - x9.toNat) / 2) / 4 = (8 * x.toNat) / 7
  omega

private theorem clz_loop_drop_high {bv : BitVec 64} {k : Nat} :
    ∀ (m : Nat), k ≤ m → (∀ j : Nat, k ≤ j → j < m → bv.getLsbD j = false) →
      countLeadingZeros.loop bv m = countLeadingZeros.loop bv k
  | 0, hk0, _ => by
    have : k = 0 := by omega
    subst this; rfl
  | m + 1, hkm, hhigh => by
    by_cases heq : k = m + 1
    · subst heq; rfl
    · have hkm' : k ≤ m := by omega
      have hbit : bv.getLsbD m = false := hhigh m hkm' (by omega)
      conv => lhs; unfold countLeadingZeros.loop
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      exact clz_loop_drop_high m hkm' (fun j hkj hjm => hhigh j hkj (by omega))

/-- For `1 ≤ k ≤ 64` and `2 ^ (k - 1) ≤ bv.toNat < 2 ^ k`, `countLeadingZeros bv = 64 - k`. -/
theorem countLeadingZeros_of_pow2_range {bv : BitVec 64} {k : Nat}
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (hlo : 2 ^ (k - 1) ≤ bv.toNat) (hhi : bv.toNat < 2 ^ k) :
    countLeadingZeros bv = 64 - k := by
  unfold countLeadingZeros
  have hhigh : ∀ j : Nat, k ≤ j → j < 64 → bv.getLsbD j = false := by
    intro j hkj _hj64
    change bv.toNat.testBit j = false
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide : 0 < 2) hkj)
  rw [clz_loop_drop_high 64 hk64 hhigh]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold countLeadingZeros.loop
  have htop : bv.getLsbD k' = true := by
    change bv.toNat.testBit k' = true
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow_succ : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv1 : bv.toNat / 2 ^ k' = 1 := by
      rw [Nat.add_sub_cancel] at hlo
      have hp : 0 < 2 ^ k' := Nat.two_pow_pos k'
      have hhi' : bv.toNat < 2 * 2 ^ k' := by omega
      have hge1 : 1 ≤ bv.toNat / 2 ^ k' := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have hlt2 : bv.toNat / 2 ^ k' < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      omega
    rw [hdiv1]; rfl
  simp only [htop, ↓reduceIte]
  omega

/-- Shifting `0xffffffffffffffff#64` right by `64 - k` (`1 ≤ k ≤ 63`) yields `2 ^ k - 1`. -/
theorem shift64_allOnes_sub64 {k : Nat} (hk1 : 1 ≤ k) (hk63 : k ≤ 63) :
    shift64 0xffffffffffffffff#64 .LSR (BitVec.ofNat 64 (64 - k)).toNat =
      BitVec.ofNat 64 (2 ^ k - 1) := by
  have h64k : (BitVec.ofNat 64 (64 - k)).toNat = 64 - k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmod64 : (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (by omega)
  unfold shift64
  rw [h64k, hmod64]
  apply BitVec.eq_of_toNat_eq
  have hall : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_ushiftRight, hall, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have hk_lt : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide : 0 < 2) hk63
  have hk_pos : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
  have hpow64 : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by
    rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have hp_pos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos (64 - k)
  rw [Nat.mod_eq_of_lt (by omega)]
  apply Nat.div_eq_of_lt_le
  · calc (2 ^ k - 1) * 2 ^ (64 - k)
      _ = 2 ^ k * 2 ^ (64 - k) - 2 ^ (64 - k) := Nat.sub_one_mul (2 ^ k) (2 ^ (64 - k))
      _ = 2 ^ 64 - 2 ^ (64 - k) := by rw [hpow64]
      _ ≤ 2 ^ 64 - 1 := by omega
  · calc 2 ^ 64 - 1
      _ < 2 ^ 64 := by omega
      _ = ((2 ^ k - 1) + 1) * 2 ^ (64 - k) := by
        rw [show (2 ^ k - 1) + 1 = 2 ^ k by omega, hpow64]

private theorem div8_pow2 {k : Nat} (hk3 : 3 ≤ k) :
    8 * (2 ^ k / 8) = 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have hp : 2 ^ (d + 3) = 2 ^ d * 8 := by rw [Nat.pow_add]
  rw [hp, Nat.mul_div_cancel _ (by decide : 0 < 8), Nat.mul_comm]

theorem nextPow2BucketsAux_spec :
    ∀ (fuel j m c : Nat),
      5 ≤ j → j ≤ m → m ≤ j + fuel →
      (if j = 5 then 15 ≤ c else (2 ^ (j - 1) / 8) * 7 < c) →
      c ≤ (2 ^ m / 8) * 7 →
      ∃ k : Nat,
        j ≤ k ∧ k ≤ m ∧
        Pure.nextPow2BucketsAux fuel (2 ^ j) c = 2 ^ k ∧
        2 ^ (k - 1) ≤ (8 * c) / 7 - 1 ∧
        (8 * c) / 7 - 1 < 2 ^ k
  | 0, j, m, c, hj5, hjm, hmjf, hlo, hhi => by
    have hmj : m = j := by omega
    subst m
    refine ⟨j, Nat.le_refl j, Nat.le_refl j, rfl, ?_, ?_⟩
    · by_cases h5 : j = 5
      · subst h5
        simp only [↓reduceIte] at hlo
        omega
      · simp only [h5, ↓reduceIte] at hlo
        have hd : 8 * (2 ^ (j - 1) / 8) = 2 ^ (j - 1) := div8_pow2 (by omega)
        have hmul : 7 * 2 ^ (j - 1) + 8 ≤ 8 * c := by omega
        omega
    · have hc15 : 15 ≤ c := by
        by_cases h5 : j = 5
        · subst h5; simpa using hlo
        · simp only [h5, ↓reduceIte] at hlo
          have : 2 ^ 4 ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
      have hd : 8 * (2 ^ j / 8) = 2 ^ j := div8_pow2 (by omega)
      have hmul : 8 * c ≤ 7 * 2 ^ j := by omega
      omega
  | fuel + 1, j, m, c, hj5, hjm, hmjf, hlo, hhi => by
    unfold Pure.nextPow2BucketsAux
    by_cases hle : c ≤ (2 ^ j / 8) * 7
    · simp only [hle, ↓reduceIte]
      refine ⟨j, Nat.le_refl j, hjm, rfl, ?_, ?_⟩
      · by_cases h5 : j = 5
        · subst h5; simp only [↓reduceIte] at hlo; omega
        · simp only [h5, ↓reduceIte] at hlo
          have hd : 8 * (2 ^ (j - 1) / 8) = 2 ^ (j - 1) := div8_pow2 (by omega)
          omega
      · have hc15 : 15 ≤ c := by
          by_cases h5 : j = 5
          · subst h5; simpa using hlo
          · simp only [h5, ↓reduceIte] at hlo
            have : 2 ^ 4 ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
        have hd : 8 * (2 ^ j / 8) = 2 ^ j := div8_pow2 (by omega)
        omega
    · simp only [hle, ↓reduceIte]
      have hgt : (2 ^ j / 8) * 7 < c := by omega
      have hmj_gt : j < m := by
        by_cases hlt : j < m
        · exact hlt
        · exfalso
          have hmj_eq : m = j := by omega
          subst hmj_eq
          exact hle hhi
      have hpow_succ : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow_succ]
      have hlo' : (if j + 1 = 5 then 15 ≤ c else (2 ^ ((j + 1) - 1) / 8) * 7 < c) := by
        have hne5 : j + 1 ≠ 5 := by omega
        simpa [hne5] using hgt
      obtain ⟨k, hjk, hkm, heq, hb1, hb2⟩ :=
        nextPow2BucketsAux_spec fuel (j + 1) m c (by omega) (by omega) (by omega) hlo' hhi
      exact ⟨k, by omega, hkm, heq, hb1, hb2⟩

/-- Unified characterization of hardware `capacity_to_buckets` for `15 ≤ x.toNat` bounded by
    `(2 ^ m / 8) * 7` (`5 ≤ m ≤ 30`). -/
theorem hw_capacityToBuckets_ge15 (x : BitVec 64) {m : Nat}
    (hm5 : 5 ≤ m) (hm30 : m ≤ 30)
    (hge15 : 15 ≤ x.toNat) (hle : x.toNat ≤ (2 ^ m / 8) * 7) :
    ∃ k : Nat,
      5 ≤ k ∧ k ≤ m ∧
      Pure.capacityToBuckets x.toNat = 2 ^ k ∧
      shift64 0xffffffffffffffff#64 .LSR
        (BitVec.ofNat 64
          (countLeadingZeros
            (((((((x <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
              (((x <<< 3) -
                ((((x <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) -
              1#64))).toNat =
        BitVec.ofNat 64 (2 ^ k - 1) := by
  have hm_ub : 2 ^ m ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hm30
  have hx60 : x.toNat < 2 ^ 60 := by omega
  have hdiv7 := div7_magic_u64 x hx60
  obtain ⟨k, hk5, hkm, haux, hlo, hhi⟩ :=
    nextPow2BucketsAux_spec 30 5 m x.toNat (by decide) hm5 (by omega) (by simpa using hge15) hle
  have hcap : Pure.capacityToBuckets x.toNat = 2 ^ k := by
    unfold Pure.capacityToBuckets
    have hne0 : x.toNat ≠ 0 := by omega
    have hn4 : ¬ x.toNat < 4 := by omega
    have hn8 : ¬ x.toNat < 8 := by omega
    have hn15 : ¬ x.toNat < 15 := by omega
    simp only [hne0, hn4, hn8, hn15, ↓reduceIte]
    exact haux
  refine ⟨k, hk5, hkm, hcap, ?_⟩
  rw [hdiv7]
  have hk_ub : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hd_ge1 : 1 ≤ (8 * x.toNat) / 7 := by omega
  have hd_lt : (8 * x.toNat) / 7 < 2 ^ 64 := by omega
  have hsub1 : BitVec.ofNat 64 ((8 * x.toNat) / 7) - 1#64 =
      BitVec.ofNat 64 ((8 * x.toNat) / 7 - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hd_nat : (BitVec.ofNat 64 ((8 * x.toNat) / 7)).toNat = (8 * x.toNat) / 7 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
    have h1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 ((8 * x.toNat) / 7) := by
      rw [BitVec.le_def, h1_nat, hd_nat]; exact hd_ge1
    rw [BitVec.toNat_sub_of_le h1, hd_nat, h1_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [hsub1]
  have hw_nat : (BitVec.ofNat 64 ((8 * x.toNat) / 7 - 1)).toNat = (8 * x.toNat) / 7 - 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hclz := countLeadingZeros_of_pow2_range (bv := BitVec.ofNat 64 ((8 * x.toNat) / 7 - 1))
    (k := k) (by omega) (by omega) (by rw [hw_nat]; exact hlo) (by rw [hw_nat]; exact hhi)
  rw [hclz]
  exact shift64_allOnes_sub64 (by omega) (by omega)

/-- Small-capacity `1 ≤ cap < 15` hardware formula `(if cap < 4 then 4 else (cap & 8) + 8)` matches
    `Pure.capacityToBuckets cap.toNat` (`2 ^ k` with `2 ≤ k ≤ 4`). -/
theorem hw_capacityToBuckets_lt15 (cap : BitVec 64)
    (hge1 : 1 ≤ cap.toNat) (hlt15 : cap.toNat < 15) :
    ∃ k : Nat,
      2 ≤ k ∧ k ≤ 4 ∧
      Pure.capacityToBuckets cap.toNat = 2 ^ k ∧
      (if ConditionHolds .CC (subPState cap 4#64) then 4#64 else (cap &&& 8#64) + 8#64) =
        BitVec.ofNat 64 (2 ^ k) := by
  have hcc : ConditionHolds .CC (subPState cap 4#64) = decide (cap < 4#64) := by simp
  rw [hcc]
  by_cases h4 : cap.toNat < 4
  · refine ⟨2, by decide, by decide, ?_, ?_⟩
    · unfold Pure.capacityToBuckets
      have h0 : cap.toNat ≠ 0 := by omega
      simp [h0, h4]
    · have hlt4 : cap < 4#64 := by rw [BitVec.lt_def]; simpa using h4
      simp [hlt4]
  · by_cases h8 : cap.toNat < 8
    · refine ⟨3, by decide, by decide, ?_, ?_⟩
      · unfold Pure.capacityToBuckets
        have h0 : cap.toNat ≠ 0 := by omega
        simp [h0, h4, h8]
      · have hnlt4 : ¬ cap < 4#64 := by rw [BitVec.lt_def]; simpa using h4
        have hand : cap &&& 8#64 = 0#64 := by
          ext i hi
          simp only [BitVec.getElem_and, BitVec.getElem_zero]
          by_cases hi3 : i = 3
          · subst hi3
            have hb3 : cap[3] = false := by
              change cap.toNat.testBit 3 = false
              exact Nat.testBit_lt_two_pow h8
            simp [hb3]
          · have h8_bit : (8#64 : BitVec 64)[i] = false := by
              change (8 : Nat).testBit i = false
              revert hi3
              match i with
              | 0 | 1 | 2 => intro _; decide
              | 3 => intro h; exact False.elim (h rfl)
              | n + 4 =>
                intro _
                exact Nat.testBit_lt_two_pow (by
                  calc 8 < 16 := by decide
                    _ = 2 ^ 4 := by decide
                    _ ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            simp [h8_bit]
        simp [hnlt4, hand]
    · refine ⟨4, by decide, by decide, ?_, ?_⟩
      · unfold Pure.capacityToBuckets
        have h0 : cap.toNat ≠ 0 := by omega
        simp [h0, h4, h8, hlt15]
      · have hnlt4 : ¬ cap < 4#64 := by rw [BitVec.lt_def]; simpa using h4
        have hand : cap &&& 8#64 = 8#64 := by
          ext i hi
          simp only [BitVec.getElem_and]
          by_cases hi3 : i = 3
          · subst hi3
            have hb3 : cap[3] = true := by
              change cap.toNat.testBit 3 = true
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hdiv : cap.toNat / 8 = 1 := by omega
              rw [hdiv]; rfl
            simp [hb3]
          · have h8_bit : (8#64 : BitVec 64)[i] = false := by
              change (8 : Nat).testBit i = false
              revert hi3
              match i with
              | 0 | 1 | 2 => intro _; decide
              | 3 => intro h; exact False.elim (h rfl)
              | n + 4 =>
                intro _
                exact Nat.testBit_lt_two_pow (by
                  calc 8 < 16 := by decide
                    _ = 2 ^ 4 := by decide
                    _ ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            simp [h8_bit]
        simp [hnlt4, hand]

/-- Hardware `bucket_mask_to_capacity` (`if buckets < 9 then buckets - 1 else ((buckets >> 3) << 3) - (buckets >> 3)`)
    matches `Pure.fullCapacity (2 ^ k)` for all `2 ≤ k ≤ 30`. -/
theorem hw_fullCapacity_pow2 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    (if ConditionHolds .CC (subPState b 9#64) then b - 1#64
     else (((b >>> 3) <<< 3) - (b >>> 3))) =
      BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)) := by
  intro b
  have ⟨hb4, hb_max⟩ := pow2_bounds_of_inv hk2 hk30
  have hb_nat : b.toNat = 2 ^ k := by
    dsimp only [b]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcc : ConditionHolds .CC (subPState b 9#64) = decide (b < 9#64) := by simp
  rw [hcc]
  by_cases hk3 : k ≤ 3
  · have hb_le8 : 2 ^ k ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
    have hlt9 : b < 9#64 := by rw [BitVec.lt_def, hb_nat]; change 2 ^ k < 9; omega
    simp only [hlt9, decide_true, ↓reduceIte]
    unfold Pure.fullCapacity
    have hne0 : 2 ^ k ≠ 0 := by omega
    simp only [hne0, hb_le8, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
    have h1 : (1#64 : BitVec 64) ≤ b := by rw [BitVec.le_def, hb_nat]; change 1 ≤ 2 ^ k; omega
    rw [BitVec.toNat_sub_of_le h1, hb_nat, h1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have hk4 : 4 ≤ k := by omega
    have hb_ge16 : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
    have hnlt9 : ¬ b < 9#64 := by rw [BitVec.lt_def, hb_nat]; change ¬ 2 ^ k < 9; omega
    simp only [hnlt9, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold Pure.fullCapacity
    have hne0 : 2 ^ k ≠ 0 := by omega
    have hnle8 : ¬ 2 ^ k ≤ 8 := by omega
    simp only [hne0, hnle8, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hlsr : (b >>> 3).toNat = 2 ^ k / 8 := by
      rw [BitVec.toNat_ushiftRight, hb_nat, Nat.shiftRight_eq_div_pow]
    have hlsl : ((b >>> 3) <<< 3).toNat = (2 ^ k / 8) * 8 := by
      rw [BitVec.toNat_shiftLeft, hlsr, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hle_sh : (b >>> 3) ≤ ((b >>> 3) <<< 3) := by
      rw [BitVec.le_def, hlsr, hlsl]; omega
    rw [BitVec.toNat_sub_of_le hle_sh, hlsl, hlsr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 2. Spatial & Invariant Helpers for Freshly Allocated Empty Tables -/

/-- Convert `ptsToUninit (ctrl - 16 * n) (16 * n)` directly into `TableBucketsPrefixOwn` for an
    all-`.empty` table (`n ≤ buckets`, `16 * n ≤ ctrl.toNat`). -/
theorem ptsToUninit_eq_empty_tableBucketsPrefixOwn (ctrl : BitVec 64) (buckets : Nat) :
    ∀ (n : Nat), n ≤ buckets → 16 * n ≤ ctrl.toNat →
      ptsToUninit (ctrl - BitVec.ofNat 64 (16 * n)) (16 * n) =
        TableBucketsPrefixOwn ctrl (List.replicate buckets Pure.BucketEntry.empty) n
  | 0, _, _ => by
    simp [TableBucketsPrefixOwn]
  | n + 1, hnb, hn => by
    have hctrl64 : ctrl.toNat < 2 ^ 64 := ctrl.isLt
    have hn' : 16 * n ≤ ctrl.toNat := by omega
    have hih := ptsToUninit_eq_empty_tableBucketsPrefixOwn ctrl buckets n (by omega) hn'
    dsimp only [TableBucketsPrefixOwn]
    have hget : (List.replicate buckets Pure.BucketEntry.empty)[n]?.getD .empty = .empty := by
      rw [List.getElem?_replicate]
      have hlt : n < buckets := by omega
      simp [hlt]
    rw [hget, ← hih]
    dsimp only [BucketSlotOwn]
    have haddr1 : bucketSlotAddr ctrl n = ctrl - BitVec.ofNat 64 (16 * (n + 1)) := rfl
    have haddr2 :
        (ctrl - BitVec.ofNat 64 (16 * (n + 1))) + BitVec.ofNat 64 16 =
          ctrl - BitVec.ofNat 64 (16 * n) := by
      apply BitVec.eq_of_toNat_eq
      have hsub1 : (BitVec.ofNat 64 (16 * (n + 1))).toNat = 16 * (n + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hsub0 : (BitVec.ofNat 64 (16 * n)).toNat = 16 * n :=
        Nat.mod_eq_of_lt (by omega)
      have hle1 : BitVec.ofNat 64 (16 * (n + 1)) ≤ ctrl := by
        rw [BitVec.le_def, hsub1]; exact hn
      have hle0 : BitVec.ofNat 64 (16 * n) ≤ ctrl := by
        rw [BitVec.le_def, hsub0]; exact hn'
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le hle1, BitVec.toNat_sub_of_le hle0,
        hsub1, hsub0]
      change (ctrl.toNat - 16 * (n + 1) + 16) % 2 ^ 64 = ctrl.toNat - 16 * n
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [haddr1, sepConj_comm,
      ptsToUninit_remerge_eq (outCap := 16 * (n + 1)) (by omega) haddr2 (by omega)]

/-- Split `ptsToUninit ptr (17 * buckets + 8)` (`ctrl = ptr + 16 * buckets`) into
    `TableBucketsOwn ctrl (List.replicate buckets .empty) ∗ ptsToUninit ctrl (buckets + 8)`. -/
theorem split_fresh_table_uninit (ptr : BitVec 64) (buckets : Nat)
    (hbnd64 : ptr.toNat + Pure.tableAllocBytes buckets ≤ 2 ^ 64) :
    let ctrl := ptr + BitVec.ofNat 64 (16 * buckets)
    ptsToUninit ptr (Pure.tableAllocBytes buckets) =
      (TableBucketsOwn ctrl (List.replicate buckets Pure.BucketEntry.empty) ∗
        ptsToUninit ctrl (buckets + 8)) := by
  intro ctrl
  unfold Pure.tableAllocBytes at hbnd64 ⊢
  have hctrl_nat : ctrl.toNat = ptr.toNat + 16 * buckets := by
    dsimp only [ctrl]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hptr_eq : ctrl - BitVec.ofNat 64 (16 * buckets) = ptr :=
    BitVec.add_sub_cancel ptr (BitVec.ofNat 64 (16 * buckets))
  have hsum : 17 * buckets + 8 = 16 * buckets + (buckets + 8) := by omega
  rw [hsum, ptsToUninit_add (by omega)]
  dsimp only [TableBucketsOwn]
  rw [List.length_replicate, ← hptr_eq,
    ptsToUninit_eq_empty_tableBucketsPrefixOwn ctrl buckets buckets (Nat.le_refl _) (by omega),
    hptr_eq]

private theorem replicate_add_eq {α : Type _} :
    ∀ (a b : Nat) (x : α), List.replicate (a + b) x = List.replicate a x ++ List.replicate b x
  | 0, b, _ => by simp
  | a + 1, b, x => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append,
      replicate_add_eq a b x]

/-- `List.replicate (2^k + 8) TAG_EMPTY` equals `mirrorCtrlBytes` of an all-`.empty` table. -/
theorem replicate_tagEmpty_eq_mirrorCtrlBytes {k : Nat} (hk2 : 2 ≤ k) :
    List.replicate (2 ^ k + 8) Pure.TAG_EMPTY =
      Pure.mirrorCtrlBytes
        (List.replicate (2 ^ k) Pure.BucketEntry.empty).length
        ((List.replicate (2 ^ k) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte) := by
  have hmap :
      (List.replicate (2 ^ k) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte =
        List.replicate (2 ^ k) Pure.TAG_EMPTY := by
    rw [List.map_replicate]; rfl
  rw [List.length_replicate, hmap]
  rcases pow2_ge4_cases hk2 with h4 | h8
  · rw [h4]; decide
  · unfold Pure.mirrorCtrlBytes
    have hne4 : 2 ^ k ≠ 4 := by omega
    simp only [hne4, ↓reduceIte]
    rw [List.take_replicate, Nat.min_eq_left h8, ← replicate_add_eq]

private theorem filterMap_key_replicate_empty :
    ∀ n : Nat, (List.replicate n Pure.BucketEntry.empty).filterMap Pure.BucketEntry.key? = []
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    exact filterMap_key_replicate_empty n

theorem swissTableInv_replicate_empty {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.SwissTableInv (List.replicate (2 ^ k) Pure.BucketEntry.empty)
      (Pure.fullCapacity (2 ^ k)) 0 := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · simp [List.countP_replicate, Pure.BucketEntry.isFull]
  · simp [List.countP_replicate, Pure.BucketEntry.isDeleted]
  · rw [filterMap_key_replicate_empty]; exact List.Pairwise.nil
  · intro idx key val hget
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

theorem refinesAssocMap_replicate_empty (n : Nat) :
    Pure.RefinesAssocMap (List.replicate n Pure.BucketEntry.empty) [] := by
  refine ⟨List.Pairwise.nil, ?_, fun k v => ⟨fun h => by simp [Pure.assocLookup] at h, ?_⟩⟩
  · simp [List.countP_replicate, Pure.BucketEntry.isFull]
  · rintro ⟨idx, hget⟩
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

/-- Convert two adjacent 16-byte `STP` header writes into `rawMapHdrOwn mapPtr .full h`. -/
theorem ptsTo16_pair_eq_rawMapHdrOwn (mapPtr : BitVec 64) (h : RawMapHdr) :
    (ptsTo mapPtr .full (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) ∗
      ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items)) =
      rawMapHdrOwn mapPtr .full h := by
  dsimp only [rawMapHdrOwn, ptsToU64]
  have hl1 : (leBytes64 h.ctrl).length = 8 := by simp
  have hl2 : (leBytes64 h.growthLeft).length = 8 := by simp
  rw [ptsTo_append (by simp), ptsTo_append (by simp), hl1, hl2]
  have h2 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, sepConj_assoc]

/-! ## 3. V2 Call Specs, Live-Veneer Bridge, & Shared Allocation Tail -/

private theorem fullCapacity_pow2_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.fullCapacity (2 ^ k) < 2 ^ 64 := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  unfold Pure.fullCapacity
  split
  · omega
  · split <;> omega

private theorem hbEmptyCtrlDataAtom_ptsTo' (pl : LinkPlacement) :
    RODataAtomLoaded hbEmptyCtrlDataAtom pl ⊢
      ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) := by
  have heq : hbEmptyCtrlDataAtom.bytes = List.replicate 8 Pure.TAG_EMPTY := rfl
  rw [← heq]
  exact roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl)

private def noAllocShimCallSpec : CallSpec :=
  CallSpec.fn0_void 0 (pre := emp) (post := emp)

private def rustAllocTableCallSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat) : CallSpec :=
  CallSpec.fn2 stackNeed
    (pre := fun size align =>
      ⌜IsSwissTableReq size.toNat ∧ align.toNat ≤ 16 ∧ liveTables < 2 ∧
        liveUsed + Pure.tableAllocCost size.toNat ≤ netBudget⌝ ∗
      pool netBudget liveUsed liveTables sc)
    (post := fun size _ ptr =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + size.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + size.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr size.toNat ∗ block ptr size.toNat ∗
      pool netBudget (liveUsed + Pure.tableAllocCost size.toNat) (liveTables + 1) sc)

private def memsetUninitCallSpec : CallSpec :=
  CallSpec.fn3 0
    (pre := fun dst _ n => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat)
    (post := fun dst c n ret =>
      ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝)

private abbrev hbWithCapacityCallSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed : Nat) :
    CallSpec :=
  CallSpec.sret1 (128 + mallocStackNeed)
    (pre := fun sret x0 =>
      let newEntries := List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty
      ⌜x0 = cap ∧ sret = mapPtr ∧ cap.toNat ≤ MaxWithCapacity ∧
        mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        liveUsed + liveTableCost newEntries ≤ netBudget⌝ ∗
      ptsToUninit mapPtr 32 ∗ pool netBudget liveUsed 0 sc)
    (post := fun _ _ =>
      let newEntries := List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty
      U64MapOwn block mapPtr newEntries [] ∗
      pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount newEntries) sc)

/-- VDec V2 bridge for `hbWithCapacityAtom` requiring `veneerAt = none` only on the three live
    call sites (`0xb8`, `0xc4`, `0xf4`) rather than unreachable cold-panic blocks `11` and `12`. -/
private theorem lift_hbWithCapacity_v2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl_app : HashbrownAppPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (mcs : Nat) (spec : CallSpec) (hspec_sig : spec.sig = CallSig.sret 1 (64 + mcs) .sysv)
    (hok : VDec.V2.FnV2Ok onExit
      (VDec.V2.CallCfg.ofFn pl hbWithCapacityMachCFG hbWithCapacityHints mcs .sysv)
      ctx hbWithCapacityIR spec) :
    AbiCallOk onExit (pl.atomAddr hbWithCapacityAtom.id) ctx spec.toAbiSpec .sysv := by
  let hints' : VDec.Lift.FnHints :=
    { hbWithCapacityHints with layout := { hbWithCapacityHints.layout with maxCalleeStack := mcs } }
  let cfg := VDec.V2.CallCfg.ofFn pl hbWithCapacityMachCFG hbWithCapacityHints mcs .sysv
  let pl' : LinkPlacement :=
    { pl with veneerAt := fun id off =>
        if id == hbWithCapacityAtom.id && (off == 0x100 || off == 0x114) then none
        else pl.veneerAt id off }
  have hven' : ctx ⊢ AtomVeneersLoaded hbWithCapacityAtom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    rw [show hbWithCapacityAtom = hashbrown_with_capacityAtom from rfl, hbWithCapacity_relocs_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · exact hpl_app.ven_hb_with_cap_shim
    · exact hpl_app.ven_hb_with_cap_alloc
    · exact hpl_app.ven_hb_with_cap_memset
    · simp [pl']
    · simp [pl']
  have hlive_ne : ∀ off ∈ hbWithCapacityMachCFG.liveCallOffsets, off ≠ 0x100 ∧ off ≠ 0x114 :=
    fun off hoff => by
      have hall : (hbWithCapacityMachCFG.liveCallOffsets.all fun o =>
          (o != 0x100) && (o != 0x114)) = true := by decide +kernel
      simpa [Bool.and_eq_true, bne_iff_ne] using List.all_eq_true.mp hall off hoff
  have hcallees : ∀ sp0 : BitVec 64,
      VDec.Lift.CalleeAbiEnvTailSpOn onExit hbWithCapacityAtom pl ctx mcs
        (hints'.layout.frameSize + mcs) (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
        hbWithCapacityMachCFG.symSigs (VDec.V2.v2CalleeEnv onExit cfg)
        (· ∈ hbWithCapacityMachCFG.liveCallOffsets) hbWithCapacityMachCFG.sretSyms .sysv := fun sp0 => by
    have hpl' := VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn (onExit := onExit)
      (atom := hbWithCapacityAtom) (m := hbWithCapacityMachCFG) (hints := hints') (pl := pl')
      (ctx := ctx) (mcs := mcs) (flavor := .sysv) hven' (VDec.V2.allSigsStrong_ok (by decide +kernel)) sp0
    refine { call26_ok := ?_, jump26_ok := ?_, symAddr_ok := hpl'.symAddr_ok,
             selfCall_ok := hpl'.selfCall_ok, selfTailCall_ok := hpl'.selfTailCall_ok }
    · intro off symId sigTarget target addend argCount retCount irSpec hlive hhas hsig heff hva hr hleA hleR
      have ⟨hne1, hne2⟩ := hlive_ne off hlive
      have hok' := hpl'.call26_ok off symId sigTarget target addend argCount retCount irSpec
        hlive hhas hsig heff hva hr hleA hleR
      have hct : pl'.callTargetAddend hbWithCapacityAtom.id off target addend =
          pl.callTargetAddend hbWithCapacityAtom.id off target addend := by
        cases target <;> simp [pl', LinkPlacement.callTargetAddend, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase, hne1, hne2]
      have huw : pl'.isUndefWeakTarget target = pl.isUndefWeakTarget target := by cases target <;> rfl
      rwa [hct, huw] at hok'
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨r, hreloc, hrk, _, _⟩ _ _
      have hmem := (relocSiteAt_some hreloc).1
      rw [show hbWithCapacityAtom = hashbrown_with_capacityAtom from rfl, hbWithCapacity_relocs_eq] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hrk
  let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
    { pre := fun args => ⌜VDec.V2.ArgsMatchSig spec.sig args⌝ ∗ ctx ∗
        spec.pre (VDec.V2.abiValsOfVals args)
      post := fun args rv =>
        if cfg.validRets rv then spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv)
        else ∃ₛ R : SepProp, R }
  let bridgeAbi : AbiSpec :=
    { stackNeed := spec.sig.stackNeed
      pre := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
      post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
  have hdec' : VDec.Lift.checkFnDecompiledGotAt hbWithCapacityAtom hbWithCapacityMachCFG hints'
      hbWithCapacityIR .sysv = true :=
    VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
      (by simpa [hints'] using VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs hbWithCapacity_decompiled) rfl
  have hread : ∀ rb0 : MachineRegs,
      VDec.V2.abiValsOfVals [.i64 rb0.x8, .i64 rb0.x0] = spec.sig.readArgs rb0 := fun _ => by
    rw [hspec_sig]; rfl
  have hrets : ∀ rb' : MachineRegs, VDec.V2.abiValsOfVals [] = spec.sig.readRets rb' := fun _ => by
    rw [hspec_sig]; rfl
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' hbWithCapacityHints.blockIns[0] irSpec bridgeAbi .sysv :=
    { stackEq := by rw [show bridgeAbi.stackNeed = spec.sig.stackNeed from rfl, hspec_sig]; rfl
      pre_ok := fun rb0 =>
        Entails.trans
          (pure_sepConj_intro_left (⟨rfl, rfl, trivial⟩ :
              VDec.Lift.valsMatchEntryLocs rb0 hbWithCapacityHints.blockIns[0].ssaLocs
                [.i64 rb0.x8, .i64 rb0.x0]) <| by
            simp only [bridgeAbi, irSpec, hread rb0]
            exact pure_sepConj_intro_left (by rw [hspec_sig]; exact ⟨trivial, trivial, trivial⟩) Entails.rfl)
          (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0
            hbWithCapacityHints.blockIns[0].ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a) [.i64 rb0.x8, .i64 rb0.x0])
      post_ok := fun rb0 rb' args retVals _ hvm hret => by
        rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
        · cases hvm
        · cases v0 <;> simp [VDec.Lift.valsMatchEntryLocs, hbWithCapacityHints] at hvm
        · cases v0 with
          | i64 _ =>
            cases v1 with
            | i64 _ =>
              rcases hvm with ⟨rfl, rfl, _⟩
              cases retVals with
              | nil =>
                have hv : cfg.validRets [] = true := rfl
                dsimp only [irSpec, bridgeAbi]; rw [hv]; simp only [↓reduceIte]
                rw [show rb0.readReg64 (.gpr 8#5) = rb0.x8 from rfl,
                  show rb0.readReg64 (.gpr 0#5) = rb0.x0 from rfl, hread rb0, hrets rb']
                exact Entails.rfl
              | cons _ _ => cases hret
            | _ => simp [VDec.Lift.valsMatchEntryLocs, hbWithCapacityHints] at hvm
          | _ => simp [VDec.Lift.valsMatchEntryLocs, hbWithCapacityHints] at hvm
        · cases v0 <;> cases v1 <;> simp [VDec.Lift.valsMatchEntryLocs, hbWithCapacityHints] at hvm }
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith (VDec.IR.AllocaBaseBoundsOk []) hbWithCapacityIR
        (VDec.V2.v2CalleeEnv onExit cfg) (irSpec sp0) := fun _ allocaBase args hab => by
    simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
    refine VDec.IR.IRReaches.pure_left fun hmatch =>
      VDec.IR.IRReaches.mono_posts (fun rv => ?_)
        (fun _ => by simp only [hbWithCapacityIR, VDec.IR.allocasUninit, sepConj_emp]; exact Entails.rfl)
        (VDec.V2.wpBlock_sound (hok allocaBase args hab hmatch))
    simp only [hbWithCapacityIR, VDec.IR.allocasUninit, sepConj_emp]
    cases cfg.validRets rv
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact sepExists_intro (fun R : SepProp => R) _
    · simp only [↓reduceIte]; exact Entails.rfl
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => VDec.IR.AllocaBaseBoundsOk [])
    hbWithCapacityAtom hbWithCapacityMachCFG hints' hbWithCapacityIR
    (fun _ => VDec.V2.v2CalleeEnv onExit cfg) irSpec bridgeAbi hbWithCapacityHints.blockIns[0]
    hcode (fun _ ht => by cases ht) hdec' hbWithCapacity_all64 rfl hcallees hbridge
    (fun _ _ _ _ _ _ _ hi => by cases hi) hirOk (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [show hbWithCapacityMachCFG.entryOff = 0 from rfl,
    show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
  rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
  exact Entails.rfl

/-- Shared epilogue (Block 13): stores the 32-byte `RawMapHdr` `(ctrl, mask, growthLeft, 0)` into
    `ptsToUninit mapPtr 32` and returns `[]`. -/
private theorem hb_with_capacity_store_hdr_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    (mapPtr ctrl mask growthLeft : BitVec 64) :
    let h : RawMapHdr := { ctrl := ctrl, bucketMask := mask, growthLeft := growthLeft, items := 0#64 }
    (ptsToUninit mapPtr 32 ∗ (rawMapHdrOwn mapPtr .full h -∗ post [])) ⊢
      VDec.V2.wpBlock onExit cfg hbWithCapacityIR allocaBase post
        13 [.i64 mapPtr, .i64 ctrl, .i64 mask, .i64 growthLeft] tailPost := by
  intro h
  ipm enter as [hmap, hcont]
  ipm have [hu0, hu1] by ptsToUninit_add (addr := mapPtr) (m := 16) (n := 16) (by decide)
  wp_steps
  wp_ret_raw
  ipm goal apply hyp hcont
  ipm ctx unfold [rawMapHdrOwn, ptsToU64]
  dsimp only [h]
  ipm frame!

/-- Shared allocation tail (Blocks 7 → 8 → 9 → 10 → 13) for `buckets = 2 ^ k` (`2 ≤ k ≤ 13`). -/
private theorem hb_with_capacity_alloc_tail_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    (mapPtr : BitVec 64) (k netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hk2 : 2 ≤ k) (hk13 : k ≤ 13)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hbudget :
      liveUsed + liveTableCost (List.replicate (2 ^ k) Pure.BucketEntry.empty) ≤ netBudget) :
    let cfg := VDec.V2.CallCfg.ofFn pl hbWithCapacityMachCFG hbWithCapacityHints
      (64 + m.mallocStackNeed) .sysv
    let newEntries := List.replicate (2 ^ k) Pure.BucketEntry.empty
    let outPost : SepProp :=
      U64MapOwn m.Block mapPtr newEntries [] ∗
      ta.Pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount newEntries) sc
    (ctx ∗ ptsToUninit mapPtr 32 ∗ ta.Pool netBudget liveUsed 0 sc) ⊢
      VDec.V2.wpBlock onExit cfg hbWithCapacityIR allocaBase
        (fun _ => outPost ∗ emp) 7 [.i64 (BitVec.ofNat 64 (2 ^ k)), .i64 mapPtr] (fun _ => outPost) := by
  intro cfg newEntries outPost
  have hk30 : k ≤ 30 := by omega
  have ⟨hb4, _⟩ := pow2_bounds_of_inv hk2 hk30
  have hb_le8192 : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
  let buckets := 2 ^ k
  let bBv := BitVec.ofNat 64 buckets
  let req := Pure.tableAllocBytes buckets
  have hb_nat : bBv.toNat = buckets := by
    dsimp only [bBv, buckets]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlsl4_nat : (bBv <<< 4).toNat = 16 * buckets := by
    rw [BitVec.toNat_shiftLeft, hb_nat, Nat.shiftLeft_eq]
    change (buckets * 16) % 2 ^ 64 = 16 * buckets
    omega
  have hadd8_nat : (bBv + 8#64).toNat = buckets + 8 := by
    rw [BitVec.toNat_add, hb_nat]
    change (buckets + 8) % 2 ^ 64 = buckets + 8
    exact Nat.mod_eq_of_lt (by omega)
  have hreq_nat : ((bBv + 8#64) + (bBv <<< 4)).toNat = req := by
    rw [BitVec.toNat_add, hadd8_nat, hlsl4_nat]
    dsimp only [req]; unfold Pure.tableAllocBytes
    change (buckets + 8 + 16 * buckets) % 2 ^ 64 = 17 * buckets + 8
    omega
  have hnonempty : newEntries.isEmpty = false := by
    dsimp only [newEntries]
    cases hrep : List.replicate (2 ^ k) Pure.BucketEntry.empty with
    | nil =>
      have hlen := congrArg List.length hrep
      rw [List.length_replicate] at hlen
      simp at hlen
    | cons _ _ => rfl
  have hcost_eq : liveTableCost newEntries = Pure.tableAllocCost req := by
    dsimp only [newEntries, req, buckets]
    simp [liveTableCost]
  have hcnt_eq : liveTableCount newEntries = 1 := by
    dsimp only [newEntries]
    simp [liveTableCount]
  -- Prepare V2 callee specs
  have hnoallocV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustNoAllocShimSym) noAllocShimCallSpec :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (rust_no_alloc_shim_in_ctx hpl_app hshim_noalloc)
  have hallocV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustAllocSym)
      (rustAllocTableCallSpec ta.Pool m.Block netBudget liveUsed 0 sc m.mallocStackNeed) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (rust_alloc_table_ok m ta netBudget liveUsed 0 sc hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx)
  have hmemsetV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") memsetUninitCallSpec :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      hmemset
  have hsym0 : cfg.symAddr 0 = pl.symAddr rustAllocSym := by
    simp [cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hbWithCapacityMachCFG,
      LinkPlacement.targetBase]
  have hsym1 : cfg.symAddr 1 = pl.symAddr rustNoAllocShimSym := by
    simp [cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hbWithCapacityMachCFG,
      LinkPlacement.targetBase]
  have hsym2 : cfg.symAddr 2 = pl.symAddr "memset" := by
    simp [cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hbWithCapacityMachCFG,
      LinkPlacement.targetBase]
  ipm enter as [pers hctx, [hmap, hpool]]
  -- Block 7: compute `req = (buckets + 8) + (buckets << 4)`, check add overflow
  wp_steps
  wp_branch hcs
  · exfalso
    simp only [conditionHolds_CS_addPState, decide_eq_true_eq] at hcs
    rw [hadd8_nat, hlsl4_nat] at hcs
    omega
  · -- Block 8: check `req > 0x7ffffffffffffff8`
    wp_steps
    wp_branch hhi
    · exfalso
      simp only [conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def] at hhi
      rw [hreq_nat] at hhi
      dsimp only [req, Pure.tableAllocBytes] at hhi
      simp only [BitVec.toNat_ofNat] at hhi
      omega
    · -- Block 9: call `__rust_no_alloc_shim_is_unstable_v2()` then `__rust_alloc(req, 8)`
      wp_steps
      ipm have pers hnoallocSpec consuming hctx by hsym1 ▸ hnoallocV2
      wp_call noAllocShimCallSpec
      ipm ctx clear [hnoallocSpec]
      ipm ctx unfold [noAllocShimCallSpec, CallSpec.fn0_void]
      ipm goal split left []
      · ipm frame!
      ipm intro _
      wp_steps
      have hw8 : BitVec.zeroExtend 64 8#32 = 8#64 := rfl
      ipm have pers hallocSpec consuming hctx by hsym0 ▸ hallocV2
      wp_call (rustAllocTableCallSpec ta.Pool m.Block netBudget liveUsed 0 sc m.mallocStackNeed)
      · dsimp only [rustAllocTableCallSpec, CallSpec.fn2, CallSig.c]; omega
      ipm ctx clear [hallocSpec]
      ipm ctx unfold [rustAllocTableCallSpec, CallSpec.fn2, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
      ipm goal split left [hpool]
      · ipm goal split
        · rw [hw8, hreq_nat]
          exact ⟨⟨k, hk2, hk30, rfl⟩, by decide, by decide, hcost_eq ▸ hbudget⟩
        · ipm frame [hpool]
      ipm intro rv0, hAllocPost
      ipm have [pure hptr_pure, htbl_uninit, hblk, hpool'] from hyp hAllocPost
      rcases hptr_pure with ⟨hptr_ne, hptr_al, hptr_uva, hptr_u64⟩
      rw [hreq_nat] at hptr_uva hptr_u64 ⊢
      -- Check `ptr == 0` -> Block 12 (unreachable)
      wp_branch hcbz
      · exfalso
        exact hptr_ne (eq_of_beq hcbz)
      · -- Block 10: split `ptsToUninit ptr req`, call `memset(ctrl, 0xff, buckets + 8)`, jump Block 13
        wp_steps
        let ptr := rv0
        let ctrl := ptr + BitVec.ofNat 64 (16 * buckets)
        let newMask := BitVec.ofNat 64 (buckets - 1)
        let newGl := BitVec.ofNat 64 (Pure.fullCapacity buckets)
        have hlsl4_eq : (bBv <<< 4) = BitVec.ofNat 64 (16 * buckets) := by
          apply BitVec.eq_of_toNat_eq
          rw [hlsl4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hptr_u64_exp : ptr.toNat + (17 * buckets + 8) ≤ 2 ^ 64 := hptr_u64
        have hctrl_nat : ctrl.toNat = ptr.toNat + 16 * buckets := by
          dsimp only [ctrl]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hctrl_bnd : ctrl.toNat + (buckets + 8) ≤ 2 ^ 64 := by omega
        have hsplit : ptsToUninit ptr req =
            (TableBucketsOwn ctrl (List.replicate buckets Pure.BucketEntry.empty) ∗
              ptsToUninit ctrl (buckets + 8)) :=
          split_fresh_table_uninit ptr buckets hptr_u64
        ipm have [hbuckets, hctrl_uninit] consuming htbl_uninit by Entails.of_eq hsplit
        rw [hlsl4_eq]
        have hlen_nat : (bBv + 8#64).toNat = buckets + 8 := hadd8_nat
        ipm have pers hmemsetSpec consuming hctx by hsym2 ▸ hmemsetV2
        wp_call memsetUninitCallSpec
        ipm ctx clear [hmemsetSpec]
        ipm ctx unfold [memsetUninitCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
        rw [hlen_nat]
        ipm goal split left [hctrl_uninit]
        · ipm goal split
          · exact hctrl_bnd
          · ipm frame [hctrl_uninit]
        ipm intro _, hMemPost
        ipm have [hctrl_full, _] from hyp hMemPost
        wp_steps
        wp_jump
        -- Block 13: store header `(ctrl, newMask, newGl, 0)` and finish!
        have hsub1_eq : bBv - 1#64 = newMask := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (1#64 : BitVec 64) ≤ bBv := by rw [BitVec.le_def, hb_nat]; change 1 ≤ buckets; omega
          dsimp only [newMask]
          rw [BitVec.toNat_sub_of_le h1, hb_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hgl_eq :
            (if ConditionHolds .CC (subPState bBv 9#64) = true
             then bBv - 1#64
             else ((bBv >>> 3) <<< 3) - (bBv >>> 3)) = newGl := by
          simpa [bBv, buckets, newGl] using hw_fullCapacity_pow2 hk2 hk30
        rw [hgl_eq, hsub1_eq]
        ipm goal apply by hb_with_capacity_store_hdr_wp mapPtr ctrl newMask newGl
        ipm frame [hmap]
        ipm intro hhdr
        -- Assemble `U64MapOwn` + `ta.Pool`
        let hNew : RawMapHdr :=
          { ctrl := ctrl, bucketMask := newMask, growthLeft := newGl, items := 0#64 }
        have hff8 : BitVec.truncate 8 (BitVec.zeroExtend 64 255#32) = Pure.TAG_EMPTY := rfl
        have hmir_eq :
            List.replicate (buckets + 8) (BitVec.truncate 8 (BitVec.zeroExtend 64 255#32)) =
              Pure.mirrorCtrlBytes newEntries.length (newEntries.map Pure.BucketEntry.ctrlByte) := by
          rw [hff8]
          exact replicate_tagEmpty_eq_mirrorCtrlBytes hk2
        have halloc_base : ctrl - BitVec.ofNat 64 (16 * newEntries.length) = ptr := by
          dsimp only [newEntries, ctrl, buckets]
          rw [List.length_replicate]
          exact BitVec.add_sub_cancel ptr (BitVec.ofNat 64 (16 * 2 ^ k))
        have hgl_nat : newGl.toNat = Pure.fullCapacity buckets := by
          dsimp only [newGl, buckets]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fullCapacity_pow2_lt_u64 hk2 hk30)]
        have hinv_new : Pure.SwissTableInv newEntries hNew.growthLeft.toNat hNew.items.toNat := by
          dsimp only [newEntries, hNew, buckets]
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [hgl_nat, h0]
          exact swissTableInv_replicate_empty hk2 hk30
        rw [hmir_eq, sepConj_emp]
        dsimp only [outPost]
        rw [hcost_eq, hcnt_eq]
        ipm goal split left [hhdr, hblk, hbuckets, hctrl_full]
        · ipm ctx unfold [U64MapOwn, TableBackingOwn]
          ipm goal exists hNew
          rw [hnonempty]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm goal split
          · exact ⟨hmap_ne, hmap_al, hmap_bnd, hinv_new, refinesAssocMap_replicate_empty buckets⟩
          · ipm frame [hhdr]
            dsimp only [hNew]
            rw [halloc_base, List.length_replicate]
            ipm goal split
            · exact ⟨rfl, by rw [hgl_nat], rfl, hptr_ne, hptr_al, hctrl_nat, hptr_uva, hptr_u64⟩
            · ipm frame!
        · ipm frame!

/-! ## 4. Top-Level `hashbrown_with_capacity` Proofs (`hb_with_capacity_atom_ok`, `hb_with_capacity_ok`) -/

/-- Atom-level proof of `hbWithCapacityAtom`. -/
theorem hb_with_capacity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hbWithCapacityAtom.id) ctx
      (hbWithCapacitySpec ta.Pool m.Block mapPtr cap netBudget liveUsed sc m.mallocStackNeed) := by
  refine lift_hbWithCapacity_v2 hpl_app hcode (64 + m.mallocStackNeed)
    (hbWithCapacityCallSpec ta.Pool m.Block mapPtr cap netBudget liveUsed sc m.mallocStackNeed)
    (by dsimp only [hbWithCapacityCallSpec, CallSpec.sret1]; congr 1; omega) ?_
  v2_start as [#hctx [%hpre hmap hpool]]
  rcases hpre with ⟨hx0, hx8, hcap_max, hmap_ne, hmap_al, hmap_bnd, hbudget⟩
  subst a0 a1
  -- Block 0: branch on `cap == 0`
  wp_steps
  wp_branch hcbz0
  · -- `cap = 0`: Block 3 -> Block 13 (`ctrl = hbEmptyCtrlDataAtom`, `mask = 0`, `gl = 0`, `items = 0`)
    have hcap0 : cap = 0#64 := eq_of_beq hcbz0
    have hbuckets0 : Pure.capacityToBuckets cap.toNat = 0 := by rw [hcap0]; rfl
    ipm have pers hemptyCtrl consuming hctx by Entails.trans hempty (hbEmptyCtrlDataAtom_ptsTo' pl)
    wp_steps
    wp_jump
    simp only [hbWithCapacityMachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero,
      BitVec.add_zero]
    rw [show hashbrown_verified_cst8AtomId = hbEmptyCtrlDataAtom.id from rfl]
    ipm goal apply by hb_with_capacity_store_hdr_wp mapPtr (pl.atomAddr hbEmptyCtrlDataAtom.id) 0#64 0#64
    ipm frame [hmap]
    ipm intro hhdr
    rw [hbuckets0, sepConj_emp]
    let h0 : RawMapHdr :=
      { ctrl := pl.atomAddr hbEmptyCtrlDataAtom.id
        bucketMask := 0#64
        growthLeft := 0#64
        items := 0#64 }
    ipm goal split left [hhdr]
    · ipm ctx unfold [U64MapOwn, TableBackingOwn]
      ipm goal exists h0
      simp only [List.replicate_zero, List.isEmpty_nil, ↓reduceIte]
      ipm goal split
      · exact ⟨hmap_ne, hmap_al, hmap_bnd, Or.inl ⟨rfl, rfl, rfl⟩, refinesAssocMap_replicate_empty 0⟩
      · ipm frame [hhdr]
        ipm goal split
        · exact ⟨trivial, rfl, rfl, rfl, hpl_app.empty_ctrl_nonnull,
            hpl_app.empty_ctrl_align, hpl_app.empty_ctrl_bound⟩
        · ipm frame!
    · simp only [List.replicate_zero, liveTableCost, liveTableCount, List.isEmpty_nil, ↓reduceIte,
        Nat.add_zero]
      ipm frame!
  · -- `1 ≤ cap ≤ 4096`: Block 1
    have hcap_ne0 : cap ≠ 0#64 := fun hz => by simp [hz] at hcbz0
    have hcap_ge1 : 1 ≤ cap.toNat := by
      by_cases h0 : cap.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcap_ne0
      · omega
    have hmax_val : MaxWithCapacity = 4096 := rfl
    wp_steps
    wp_branch hge15
    · -- `15 ≤ cap ≤ 4096`: Block 4 -> Block 5 -> Block 6 -> Block 7
      have hcap15 : 15 ≤ cap.toNat := by
        simp only [conditionHolds_CS_subPState, decide_eq_true_eq, BitVec.le_def] at hge15
        exact hge15
      wp_steps
      wp_branch hlsr61
      · exfalso
        have hz : (cap >>> 61) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          change cap.toNat / 2 ^ 61 = 0
          omega
        simp [hz] at hlsr61
      · obtain ⟨k, hk5, hk13, hcap_eq, hclz_eq⟩ :=
          hw_capacityToBuckets_ge15 cap (m := 13) (by decide) (by decide) hcap15 (by omega)
        wp_steps
        have hmagic_eq :
            ((((((0x2493#64 &&& 0xffffffff0000ffff#64) ||| 0x92490000#64) &&&
                  0xffff0000ffffffff#64) ||| 0x492400000000#64) &&&
                0xffffffffffff#64) ||| 0x2492000000000000#64 : BitVec 64) =
              0x2492492492492493#64 := rfl
        have hclz_raw :
            0xffffffffffffffff#64 >>>
              ((BitVec.ofNat 64
                (countLeadingZeros
                  (((((((cap <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
                    (((cap <<< 3) -
                      ((((cap <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) -
                    1#64))).toNat % 64) =
              BitVec.ofNat 64 (2 ^ k - 1) := by
          simpa [shift64] using hclz_eq
        rw [hmagic_eq, hclz_raw]
        wp_branch hhi_mask
        · exfalso
          simp only [conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def,
            BitVec.toNat_ofNat] at hhi_mask
          have : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
          omega
        · wp_steps
          wp_jump
          have hadd1 : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
            apply BitVec.eq_of_toNat_eq
            have hk_le : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
            have hk_ge : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk5
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            change ((2 ^ k - 1) % 2 ^ 64 + 1) % 2 ^ 64 = (2 ^ k) % 2 ^ 64
            omega
          rw [hadd1]
          rw [hcap_eq] at hbudget ⊢
          ipm goal apply by hb_with_capacity_alloc_tail_wp m ta mapPtr k netBudget liveUsed sc
            hpl_rs hpl_app hshim_noalloc hshim_alloc hrdl_alloc hm_ctx hmemset
            (by omega) hk13 hmap_ne hmap_al hmap_bnd hbudget
          ipm frame!
    · -- `1 ≤ cap < 15`: Block 2 -> Block 7
      have hcap_lt15 : cap.toNat < 15 := by
        simp only [conditionHolds_CS_subPState, decide_eq_false_iff_not, BitVec.le_def] at hge15
        change ¬ 15 ≤ cap.toNat at hge15
        omega
      obtain ⟨k, hk2, hk4, hcap_eq, hlt15_eq⟩ :=
        hw_capacityToBuckets_lt15 cap hcap_ge1 hcap_lt15
      wp_steps
      wp_jump
      have hw4 : BitVec.zeroExtend 64 4#32 = 4#64 := rfl
      have hcsel_eq :
          (if ConditionHolds .CC (VDec.IR.Val.flags (subPState cap 4#64)).asFlags = true
           then BitVec.zeroExtend 64 4#32
           else (cap &&& 8#64) + 8#64) = BitVec.ofNat 64 (2 ^ k) := by
        dsimp only [VDec.IR.Val.asFlags]
        rw [hw4]
        exact hlt15_eq
      rw [hcsel_eq]
      rw [hcap_eq] at hbudget ⊢
      ipm goal apply by hb_with_capacity_alloc_tail_wp m ta mapPtr k netBudget liveUsed sc
        hpl_rs hpl_app hshim_noalloc hshim_alloc hrdl_alloc hm_ctx hmemset
        hk2 (by omega) hmap_ne hmap_al hmap_bnd hbudget
      ipm frame!

/-- Public symbol-level proof of `hashbrown_with_capacity` matching
    `HashbrownMapOps.with_capacity_ok`. -/
@[fn_spec "hashbrown_with_capacity"]
theorem hb_with_capacity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr "hashbrown_with_capacity") ctx
      (hbWithCapacitySpec ta.Pool m.Block mapPtr cap netBudget liveUsed sc m.mallocStackNeed) := by
  rw [hpl_app.sym_hb_with_cap]
  exact hb_with_capacity_atom_ok m ta mapPtr cap netBudget liveUsed sc
    hpl_rs hpl_app hcode hempty hshim_noalloc hshim_alloc hrdl_alloc hm_ctx hmemset

end CaseStudies.Hashbrown.Proofs.V2

end