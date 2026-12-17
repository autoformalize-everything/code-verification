/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.Drop
import CaseStudies.Hashbrown.Generated.V4.HbWithCapacityV4
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Proofs.V4.V4Simd
import ProofLib.Pure.Bytes

/-!
# `hashbrown_with_capacity` Machine Proof (`CaseStudies.Hashbrown.Proofs.V4.WithCapacity`)

Proves `hb_with_capacity_ok` (`HashbrownMapOps.with_capacity_ok`) over `hbWithCapacityAtom`
(`0x225fb8..0x2260f4`, 320 B) via ProofLib V4 `Shallow` (`hbWithCapacity_l2`,
`hbWithCapacity_lowerSoundWith`, `reaches_materialize_flatSlab`,
`reaches_of_regionLiftTerm_noTpidrWith`, `interp_mmap_origin`, `wpOps_store_world`, `v4_frame`),
together with reusable pure/spatial backing-allocation initialization lemmas (`div7_magic_u64`,
`countLeadingZeros_of_pow2_range`, `hw_capacityToBuckets_ge15`,
`ptsToUninit_eq_empty_tableBucketsPrefixOwn`, `split_fresh_table_uninit`,
`replicate_tagEmpty_eq_mirrorCtrlBytes`, `swissTableInv_replicate_empty`,
`ptsTo16_pair_eq_rawMapHdrOwn`) shared with `RehashInPlace` and `ReserveRehash`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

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

end CaseStudies.Hashbrown.Proofs.V4

end

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow CaseStudies.Hashbrown.Generated.V4.HbWithCapacityV4

private abbrev atomIpm : IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep

/-! ## 3. Shallow `WorldState` Helpers, Pre-Reduced Blocks, & Callee Specs -/

private theorem fullCapacity_pow2_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.fullCapacity (2 ^ k) < 2 ^ 64 := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  unfold Pure.fullCapacity
  split
  · omega
  · split <;> omega

private theorem countLeadingZeros_loop_eq_clz64 (bv : BitVec 64) :
    ∀ k : Nat, Arm64.countLeadingZeros.loop bv k = Pure.clz64.loop bv k
  | 0 => rfl
  | k' + 1 => by
    unfold Arm64.countLeadingZeros.loop Pure.clz64.loop
    split
    · rfl
    · exact countLeadingZeros_loop_eq_clz64 bv k'

private theorem bvClz_eq_countLeadingZeros (bv : BitVec 64) :
    bvClz bv = Arm64.countLeadingZeros bv := by
  rw [bvClz_eq_clz64]
  exact (countLeadingZeros_loop_eq_clz64 bv 64).symm

private theorem mulhU_w64_eq (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b =
      (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) := by
  dsimp only [evalBinOp, W.bits]
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hmul : a.toNat * b.toNat < 2 ^ 128 := by
    have h1 : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    simpa using h1
  simp only [BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hmul]

private theorem hbEmptyCtrlDataAtom_ptsTo' (pl : LinkPlacement) :
    RODataAtomLoaded hbEmptyCtrlDataAtom pl ⊢
      ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) := by
  have heq : hbEmptyCtrlDataAtom.bytes = List.replicate 8 Pure.TAG_EMPTY := rfl
  rw [← heq]
  exact roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl)

private theorem spliceBytes_four_w64 {bs0 : Bytes} (h32 : bs0.length = 32)
    (w0 w1 w2 w3 : BitVec 64) :
    spliceBytes (spliceBytes (spliceBytes (spliceBytes bs0 0 8 (leBytes64 w0))
      8 8 (leBytes64 w1)) 16 8 (leBytes64 w2)) 24 8 (leBytes64 w3) =
      rawMapHdrBytes { ctrl := w0, bucketMask := w1, growthLeft := w2, items := w3 } := by
  have hl : ∀ v : BitVec 64, (leBytes64 v).length = 8 := by simp
  have h1 : spliceBytes bs0 0 8 (leBytes64 w0) = leBytes64 w0 ++ bs0.drop 8 := by
    unfold spliceBytes; simp
  have h2 : spliceBytes (leBytes64 w0 ++ bs0.drop 8) 8 8 (leBytes64 w1) =
      (leBytes64 w0 ++ leBytes64 w1) ++ bs0.drop 16 := by
    unfold spliceBytes
    rw [List.take_left' (hl w0), List.drop_append, List.drop_eq_nil_of_le (by rw [hl]; omega),
      hl, List.nil_append, List.drop_drop, List.append_assoc]
  have h3 : spliceBytes ((leBytes64 w0 ++ leBytes64 w1) ++ bs0.drop 16) 16 8 (leBytes64 w2) =
      ((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ bs0.drop 24 := by
    have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp
    unfold spliceBytes
    rw [List.take_left' h16, List.drop_append, List.drop_eq_nil_of_le (by rw [h16]; omega),
      h16, List.nil_append, List.drop_drop, List.append_assoc]
  have h4 : spliceBytes (((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ bs0.drop 24) 24 8 (leBytes64 w3) =
      (((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ leBytes64 w3) ++ bs0.drop 32 := by
    have h24 : ((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2).length = 24 := by simp
    unfold spliceBytes
    rw [List.take_left' h24, List.drop_append, List.drop_eq_nil_of_le (by rw [h24]; omega),
      h24, List.nil_append, List.drop_drop, List.append_assoc]
  rw [h1, h2, h3, h4, List.drop_eq_nil_of_le (by omega), List.append_nil]
  unfold rawMapHdrBytes
  simp only [List.append_assoc]

private theorem wc_ret_ent {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {retVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret retVars) env') :=
  h

private theorem wc_br_ent {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt argVars) env') :=
  h

private theorem wc_condBr_ent {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {b : Bool} {tArgs eArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : envGet env cond = .bool b)
    (hT : b = true → P ⊢ jump tBlk (envGetList env tArgs))
    (hF : b = false → P ⊢ jump eBlk (envGetList env eArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.condBr cond tBlk tArgs eBlk eArgs) env') := by
  dsimp only [wpOps]
  rw [wpTerm_condBr_erased_eq, hc]
  cases b
  · exact hF rfl
  · exact hT rfl

private theorem wc_call_args {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env argVals : List Val} {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp}
    (hArgs : envGetList env argVars = argVals) (hCall : arm64V4Arch.hasCall envCtx sym cc spec)
    (hPre : P ⊢ (spec.pre argVals ∗ F))
    (hCont : ∀ rets : List Val, (spec.post argVals rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  wpOps_call_rule_args arm64V4Arch .erased envCtx cfg ab onExit hArgs hCall hPre hCont

local macro "wc_ret" : tactic =>
  `(tactic| (apply wc_ret_ent; dsimp only [envGetList, List.map]))

local macro "wc_br" : tactic =>
  `(tactic| (apply wc_br_ent; dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]))

local macro "wc_condBr" : tactic =>
  `(tactic| ((refine wc_condBr_ent rfl ?_ ?_) <;>
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]))

/-! ### Pre-reduced `hbWithCapacity_l2` blocks (`decide +kernel`) -/

private theorem hbWithCapacity_l2_blk0 : hbWithCapacity_l2.blocks[0]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [4, 0]]
      term := .condBr 0 3 [2] 1 [5, 2] } := by decide +kernel
private theorem hbWithCapacity_l2_blk1 : hbWithCapacity_l2.blocks[1]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 15#64) [], .pure (.cmp .uge .w64) [2, 0]]
      term := .condBr 0 4 [3, 2] 2 [3, 2] } := by decide +kernel
private theorem hbWithCapacity_l2_blk2 : hbWithCapacity_l2.blocks[2]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 8#64) [], .pure (.bin .and .w64) [2, 0], .pure (.const .w64 4#64) [],
              .pure (.const .w64 4#64) [], .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [3, 0],
              .pure (.cmp .ult .w64) [7, 3], .pure (.select (.int .w64)) [0, 3, 1]]
      term := .br 7 [8, 0] } := by decide +kernel
private theorem hbWithCapacity_l2_blk3 : hbWithCapacity_l2.blocks[3]? = some
    { params := [.int .w64]
      ops := [.pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [], .pure (.symAddr 0 0) []]
      term := .br 13 [3, 1, 2, 0] } := by decide +kernel
private theorem hbWithCapacity_l2_blk4 : hbWithCapacity_l2.blocks[4]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 61#64) [], .pure (.bin .lshr .w64) [2, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]]
      term := .condBr 0 11 [] 5 [5, 4] } := by decide +kernel
private theorem hbWithCapacity_l2_blk5 : hbWithCapacity_l2.blocks[5]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 0x2493#64) [], .pure (.const .w64 3#64) [], .pure (.bin .shl .w64) [3, 0],
              .pure (.const .w64 0x9249#64) [], .pure (.insertBits .w64 16 16) [3, 0],
              .pure (.const .w64 0x4924#64) [], .pure (.insertBits .w64 32 16) [1, 0],
              .pure (.const .w64 0x2492#64) [], .pure (.insertBits .w64 48 16) [1, 0],
              .pure (.bin .mulhU .w64) [6, 0], .pure (.bin .sub .w64) [7, 0], .pure (.const .w64 1#64) [],
              .pure (.bin .lshr .w64) [1, 0], .pure (.bin .add .w64) [3, 0],
              .pure (.const .w64 0xffffffffffffffff#64) [], .pure (.const .w64 2#64) [],
              .pure (.bin .lshr .w64) [2, 0], .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [1, 0],
              .pure (.un .clz .w64) [0], .pure (.bin .lshr .w64) [5, 0],
              .pure (.const .w64 0x0ffffffffffffffe#64) [], .pure (.cmp .ugt .w64) [1, 0]]
      term := .condBr 0 11 [] 6 [2, 23] } := by decide +kernel
private theorem hbWithCapacity_l2_blk6 : hbWithCapacity_l2.blocks[6]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [2, 0]]
      term := .br 7 [2, 0] } := by decide +kernel
private theorem hbWithCapacity_l2_blk7 : hbWithCapacity_l2.blocks[7]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 4#64) [], .pure (.bin .shl .w64) [1, 0], .pure (.const .w64 8#64) [],
              .pure (.bin .add .w64) [3, 0], .pure (.bin .add .w64) [0, 2], .pure (.ovf .addU .w64) [1, 3]]
      term := .condBr 0 11 [] 8 [7, 1, 6, 4, 2] } := by decide +kernel
private theorem hbWithCapacity_l2_blk8 : hbWithCapacity_l2.blocks[8]? = some
    { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
      ops := [.pure (.const .w64 0x7ffffffffffffff8#64) [], .pure (.cmp .ugt .w64) [4, 0]]
      term := .condBr 0 11 [] 9 [6, 5, 4, 3, 2] } := by decide +kernel
private theorem hbWithCapacity_l2_blk9 : hbWithCapacity_l2.blocks[9]? = some
    { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
      ops := [.call 1 1 [], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 4],
              .pure (.const .w32 8#32) [], .pure (.const .w64 8#64) [], .call 2 2 [2, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
      term := .condBr 0 12 [] 10 [2, 11, 9, 8, 7] } := by decide +kernel
private theorem hbWithCapacity_l2_blk10 : hbWithCapacity_l2.blocks[10]? = some
    { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
      ops := [.pure (.const .w64 3#64) [], .pure (.bin .lshr .w64) [3, 0], .pure (.bin .add .w64) [6, 3],
              .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [6, 0], .pure (.const .w64 9#64) [],
              .pure (.bin .sub .w64) [8, 0], .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
              .pure (.cmp .eq .w64) [11, 3], .pure (.cmp .uge .w64) [12, 4], .pure (.ovf .subS .w64) [13, 5],
              .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 10], .pure (.const .w32 255#32) [],
              .pure (.const .w64 255#64) [], .pure (.const .w64 3#64) [], .pure (.bin .shl .w64) [15, 0],
              .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 19], .pure (.bin .sub .w64) [2, 18],
              .pure (.cmp .ult .w64) [23, 15], .pure (.select (.int .w64)) [0, 17, 1], .call 3 3 [20, 7, 3]]
      term := .br 13 [27, 19, 1, 21] } := by decide +kernel
private theorem hbWithCapacity_l2_blk13 : hbWithCapacity_l2.blocks[13]? = some
    { params := [.int .w64, .int .w64, .int .w64, .int .w64]
      ops := [.store .w64 3 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [4, 0],
              .store .w64 0 4, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [6, 0],
              .pure (.const .w64 0#64) [], .store .w64 1 6, .pure (.const .w64 8#64) [],
              .pure (.bin .add .w64) [2, 0], .store .w64 0 2]
      term := .ret [] } := by decide +kernel

private def noAllocShimV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args => ⌜args = []⌝
  post := fun _ rets => ⌜rets = []⌝

private def rustAllocTableV4Spec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (netBudget liveUsed : Nat) (sc : Bool) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    ∃ₛ size align : BitVec 64,
      ⌜args = [.int .w64 size, .int .w64 align] ∧
        IsSwissTableReq size.toNat ∧ align.toNat ≤ 16 ∧ 0 < 2 ∧
        liveUsed + Pure.tableAllocCost size.toNat ≤ netBudget⌝ ∗
      pool netBudget liveUsed 0 sc
  post := fun args rets =>
    ∃ₛ size align ptr : BitVec 64,
      ⌜args = [.int .w64 size, .int .w64 align] ∧
        rets = [.int .w64 ptr] ∧
        ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + size.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + size.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr size.toNat ∗ block ptr size.toNat ∗
      pool netBudget (liveUsed + Pure.tableAllocCost size.toNat) 1 sc

private def memsetUninitV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    ∃ₛ dst c n : BitVec 64,
      ⌜args = [.int .w64 dst, .int .w64 c, .int .w64 n] ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat
  post := fun args rets =>
    ∃ₛ dst c n ret : BitVec 64,
      ⌜args = [.int .w64 dst, .int .w64 c, .int .w64 n] ∧
        rets = [.int .w64 ret] ∧ ret = dst⌝ ∗
      ptsTo dst .full (List.replicate n.toNat (c.truncate 8))

private def wcEnvCtx (pl : LinkPlacement) (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp) (netBudget liveUsed : Nat) (sc : Bool) : Arm64EnvCtx where
  symAddr := fun _ => pl.resolveTarget (.atom { unit := "hashbrown_verified", idx := 12 } 0) 0
  calls := fun sym ccId spec =>
    (sym = 1 ∧ ccId = 1 ∧ spec = noAllocShimV4Spec) ∨
    (sym = 2 ∧ ccId = 2 ∧ spec = rustAllocTableV4Spec pool block netBudget liveUsed sc) ∨
    (sym = 3 ∧ ccId = 3 ∧ spec = memsetUninitV4Spec)
  callsInd := fun _ _ _ => False

/-- Store a 64-bit word into `.mut` Origin 0 (`mapPtr`, 32 B) via `wpOps_store_world`, preserving
    `WellSized` and `origins`. -/
private theorem wc_store_hdr64 {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState SepProp} {F : SepProp} {mapPtr v : BitVec 64} {off : Nat}
    (ho0 : w.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩))
    (hAddr : (envGet env addrVar).as64 = mapPtr + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w64 v)
    (hmap_nw : mapPtr.toNat + 32 ≤ 2 ^ 64) (hOff : off + 8 ≤ 32) (hWs : w.mem.WellSized)
    (hCont :
      let st' := w.mem.writeSlice ⟨0, off, 8⟩ (Val.encodeLE .w64 (.int .w64 v))
      st'.origins = w.mem.origins → st'.WellSized →
      (interpWorld (L := atomIpm) sepPropState (w.withMem st') ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (interpWorld (L := atomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_world (addr := mapPtr + BitVec.ofNat 64 off) (s := ⟨0, off, 8⟩) hAddr
    ⟨⟨.mut, ⟨mapPtr, 32⟩⟩, ho0, rfl, hmap_nw, by dsimp only; omega⟩
    ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, ho0, hmap_nw, by dsimp only; omega, rfl⟩ hWs ?_
  rw [hVal]
  exact hCont rfl (wellSized_writeSlice hWs rfl fun o ho => by rw [ho0] at ho; cases ho; dsimp only; omega)

/-- Shared Shallow epilogue (`b13`): writes the 32-byte `RawMapHdr` `(ctrl, mask, growthLeft, 0)`
    into `.mut` Origin 0 of `w` via `wpOps_store_world` while framing Origin 1 (`o1`: `.rodata` on
    `cap = 0`, or newly `mmap`-promoted `newCtrl` on `cap > 0`) by `rfl` via `v4_frame`. -/
private theorem hb_with_capacity_store_hdr_wp {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop} {F : SepProp}
    (w : WorldState SepProp) (mapPtr ctrl mask growthLeft : BitVec 64) (o1 : Origin)
    (hOrig : w.mem.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some o1])
    (hWs : w.mem.WellSized)
    (hmap_nw : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hCont : (rawMapHdrOwn mapPtr .full
        { ctrl := ctrl, bucketMask := mask, growthLeft := growthLeft, items := 0#64 } ∗
        ptsTo o1.ext.base o1.kind.dq (w.mem.bytes 1) ∗ w.user ∗ F) ⊢
      post []) :
    (interpWorld (L := atomIpm) sepPropState w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbWithCapacity_l2 ab
        post tailPost onExit 13
        [.int .w64 mapPtr, .int .w64 mask, .int .w64 growthLeft, .int .w64 ctrl] := by
  have ho0 : w.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := by rw [hOrig]; rfl
  have hlen0 : (w.mem.bytes 0).length = 32 := hWs 0 ⟨.mut, ⟨mapPtr, 32⟩⟩ ho0
  wp_erased_enter with hbWithCapacity_l2_blk13
  refine wc_store_hdr64 (off := 0) (v := ctrl) ho0 (by simp [envGet, Val.as64]) rfl hmap_nw (by omega) hWs
    fun _ hWs1 => ?_
  wp_erased_pure
  refine wc_store_hdr64 (off := 8) (v := mask) (by dsimp only [WorldState.withMem]; v4_origin_rw; exact ho0)
    rfl rfl hmap_nw (by omega) hWs1 fun _ hWs2 => ?_
  wp_erased_pure
  refine wc_store_hdr64 (off := 16) (v := growthLeft) (by dsimp only [WorldState.withMem]; v4_origin_rw; exact ho0)
    rfl rfl hmap_nw (by omega) hWs2 fun _ hWs3 => ?_
  wp_erased_pure
  refine wc_store_hdr64 (off := 24) (v := 0#64) (by dsimp only [WorldState.withMem]; v4_origin_rw; exact ho0)
    (by change (mapPtr + 16#64) + 8#64 = mapPtr + 24#64; rw [BitVec.add_assoc]; rfl) rfl hmap_nw (by omega) hWs3
    fun _ _ => ?_
  wc_ret
  let memFin :=
    ((((w.mem.writeSlice ⟨0, 0, 8⟩ (Val.encodeLE .w64 (.int .w64 ctrl))).writeSlice
      ⟨0, 8, 8⟩ (Val.encodeLE .w64 (.int .w64 mask))).writeSlice
      ⟨0, 16, 8⟩ (Val.encodeLE .w64 (.int .w64 growthLeft))).writeSlice
      ⟨0, 24, 8⟩ (Val.encodeLE .w64 (.int .w64 0#64)))
  have hFin0 : memFin.bytes 0 =
      rawMapHdrBytes { ctrl := ctrl, bucketMask := mask, growthLeft := growthLeft, items := 0#64 } := by
    dsimp only [memFin, MemState.writeSlice, MemState.writeOrigin]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact spliceBytes_four_w64 hlen0 ctrl mask growthLeft 0#64
  have hFin1 : memFin.bytes 1 = w.mem.bytes 1 := by
    dsimp only [memFin]; v4_frame
  have hInterpFin : interp (L := atomIpm) memFin =
      (rawMapHdrOwn mapPtr .full
        { ctrl := ctrl, bucketMask := mask, growthLeft := growthLeft, items := 0#64 } ∗
       ptsTo o1.ext.base o1.kind.dq (w.mem.bytes 1)) := by
    have hOrigFin : memFin.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some o1] := hOrig
    unfold interp; rw [hOrigFin]
    change (ptsTo mapPtr .full (memFin.bytes 0) ∗ (ptsTo o1.ext.base o1.kind.dq (memFin.bytes 1) ∗ emp)) = _
    rw [sepConj_emp, hFin0, hFin1, rawMapHdrOwn_eq_ptsTo]
  change ((interp (L := atomIpm) memFin ∗ w.user) ∗ F) ⊢ post []
  rw [hInterpFin]; refine Entails.trans ?_ hCont; sep_perm

/-- Shared Shallow allocation tail (`b7 → b8 → b9 → b10 → b13`) for `buckets = 2 ^ k` (`2 ≤ k ≤ 13`):
    frames Origin 0 (`mapPtr` 32B) across `rust_no_alloc_shim`, `rust_alloc`, and `memset`, promotes
    the freshly `memset`-initialized `newCtrl` buffer into `w.mem` as `.mut` Origin 1 via
    `interp_mmap_origin`, and writes the 32B `RawMapHdr` into Origin 0 via `hb_with_capacity_store_hdr_wp`. -/
private theorem hb_with_capacity_alloc_tail_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {F : SepProp}
    {post tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr : BitVec 64) (bs0 : Bytes) (k netBudget liveUsed : Nat) (sc : Bool)
    (hbs0 : bs0.length = 32) (hk2 : 2 ≤ k) (hk13 : k ≤ 13)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hbudget : liveUsed + liveTableCost (List.replicate (2 ^ k) Pure.BucketEntry.empty) ≤ netBudget)
    (hRet :
      let newEntries := List.replicate (2 ^ k) Pure.BucketEntry.empty
      (U64MapOwn m.Block mapPtr newEntries [] ∗
       ta.Pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount newEntries) sc ∗ F) ⊢
      post []) :
    let envCtx := wcEnvCtx pl ta.Pool m.Block netBudget liveUsed sc
    let w0 : WorldState SepProp :=
      ⟨mkMem1 ⟨.mut, ⟨mapPtr, 32⟩⟩ bs0, ta.Pool netBudget liveUsed 0 sc⟩
    (interpWorld (L := atomIpm) sepPropState w0 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbWithCapacity_l2 ab
        post tailPost (fun out _ => onExit out) 7
        [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 (2 ^ k))] := by
  intro envCtx w0
  have hk30 : k ≤ 30 := by omega
  have ⟨hb4, _⟩ := pow2_bounds_of_inv hk2 hk30
  have hb_le8192 : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
  let buckets := 2 ^ k
  let bBv := BitVec.ofNat 64 buckets
  let req := Pure.tableAllocBytes buckets
  let newEntries := List.replicate buckets Pure.BucketEntry.empty
  have hb_nat : bBv.toNat = buckets := by
    dsimp only [bBv, buckets]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlsl4_nat : (bBv <<< 4).toNat = 16 * buckets := by
    rw [BitVec.toNat_shiftLeft, hb_nat, Nat.shiftLeft_eq]
    change (buckets * 16) % 2 ^ 64 = 16 * buckets; omega
  have hadd8_nat : (bBv + 8#64).toNat = buckets + 8 := by
    rw [BitVec.toNat_add, hb_nat]
    change (buckets + 8) % 2 ^ 64 = buckets + 8; exact Nat.mod_eq_of_lt (by omega)
  have hreq_nat : ((bBv + 8#64) + (bBv <<< 4)).toNat = req := by
    rw [BitVec.toNat_add, hadd8_nat, hlsl4_nat]
    dsimp only [req]; unfold Pure.tableAllocBytes
    change (buckets + 8 + 16 * buckets) % 2 ^ 64 = 17 * buckets + 8; omega
  have hnonempty : newEntries.isEmpty = false := by
    dsimp only [newEntries]
    cases hrep : List.replicate buckets Pure.BucketEntry.empty with
    | nil =>
      have hlen := congrArg List.length hrep
      rw [List.length_replicate] at hlen; dsimp only [buckets] at hlen; simp at hlen
    | cons _ _ => rfl
  have hcost_eq : liveTableCost newEntries = Pure.tableAllocCost req := by
    dsimp only [newEntries, req, buckets]; simp [liveTableCost]
  have hcnt_eq : liveTableCount newEntries = 1 := by
    unfold liveTableCount; rw [hnonempty]; rfl
  have hws0 : w0.mem.WellSized := wellSized_mkMem1 hbs0
  -- Block 7: compute `req = (buckets + 8) + (buckets << 4)`, check addU overflow
  wp_erased_enter with hbWithCapacity_l2_blk7
  wp_erased_pure
  wc_condBr
  · intro hovf; exfalso
    have hge : 2 ^ 64 ≤ (bBv + 8#64).toNat + (bBv <<< 4).toNat := of_decide_eq_true hovf
    rw [hadd8_nat, hlsl4_nat] at hge; omega
  · intro _
    -- Block 8: check `req > 0x7ffffffffffffff8`
    wp_erased_enter with hbWithCapacity_l2_blk8
    wp_erased_pure
    wc_condBr
    · intro hhi; exfalso
      have hgt := BitVec.lt_def.mp (of_decide_eq_true hhi)
      change (0x7ffffffffffffff8#64 : BitVec 64).toNat < ((bBv + 8#64) + (bBv <<< 4)).toNat at hgt
      rw [hreq_nat] at hgt; dsimp only [req, Pure.tableAllocBytes] at hgt
      have cmax : (0x7ffffffffffffff8#64 : BitVec 64).toNat = 0x7ffffffffffffff8 := rfl; omega
    · intro _
      -- Block 9: call `__rust_no_alloc_shim_is_unstable_v2()` then `__rust_alloc(req, 8)`
      wp_erased_enter with hbWithCapacity_l2_blk9
      refine wc_call_args (spec := noAllocShimV4Spec) (argVals := [])
        (F := interpWorld (L := atomIpm) sepPropState w0 ∗ F) rfl
        (show arm64V4Arch.hasCall envCtx 1 1 noAllocShimV4Spec from Or.inl ⟨rfl, rfl, rfl⟩)
        (pure_sepConj_intro_left rfl (Entails.refl _)) fun rets1 => ?_
      refine pure_sepConj_elim_left fun hrets1 => ?_
      subst hrets1; dsimp only [List.reverse, List.reverseAux, List.nil_append]
      wp_erased_pure
      have hor_req : (0#64 : BitVec 64) ||| ((bBv + 8#64) + (bBv <<< 4)) =
          (bBv + 8#64) + (bBv <<< 4) := by simp
      refine wc_call_args
        (spec := rustAllocTableV4Spec ta.Pool m.Block netBudget liveUsed sc)
        (argVals := [.int .w64 ((bBv + 8#64) + (bBv <<< 4)), .int .w64 8#64])
        (F := interp (L := atomIpm) w0.mem ∗ F)
        (by change [Val.int .w64 ((0#64 : BitVec 64) ||| _), Val.int .w64 8#64] = _; rw [hor_req])
        (show arm64V4Arch.hasCall envCtx 2 2 (rustAllocTableV4Spec ta.Pool m.Block netBudget liveUsed sc) from
          Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ fun rets2 => ?_
      · dsimp only [rustAllocTableV4Spec]; rw [interpWorld_atom_eq, sepPropState_interp]
        ipm enter as [[hmem, hpool], hF]
        ipm goal split left [hpool]
        · ipm goal exists ((bBv + 8#64) + (bBv <<< 4)), 8#64
          ipm goal split left []
          · ipm goal pure; rw [hreq_nat]
            exact ⟨rfl, ⟨k, hk2, hk30, rfl⟩, by decide, by decide, hcost_eq ▸ hbudget⟩
          · ipm frame
        · ipm frame
      dsimp only [rustAllocTableV4Spec]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun size => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun align => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun ptr => ?_
      refine Entails.trans (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hargs2, hrets2, hptr_ne, hptr_al, hptr_uva, hptr_u64⟩ => ?_
      subst hrets2
      have hsize_eq : size = (bBv + 8#64) + (bBv <<< 4) := by
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs2; exact hargs2.1.symm
      subst hsize_eq; rw [hreq_nat] at hptr_uva hptr_u64 ⊢
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      wp_erased_pure
      wc_condBr
      · intro hcbz; exact absurd (beq_iff_eq.mp hcbz) hptr_ne
      · intro _
        -- Block 10: split `ptsToUninit ptr req`, call `memset(ctrl, 0xff, buckets + 8)`, promote
        -- `newCtrl` into `w.mem` via `interp_mmap_origin`, then jump `b13`
        wp_erased_enter with hbWithCapacity_l2_blk10
        wp_erased_pure
        let ctrl := ptr + BitVec.ofNat 64 (16 * buckets)
        let newMask := BitVec.ofNat 64 (buckets - 1)
        let newGl := BitVec.ofNat 64 (Pure.fullCapacity buckets)
        have hlsl4_eq : bBv <<< 4 = BitVec.ofNat 64 (16 * buckets) := by
          apply BitVec.eq_of_toNat_eq; rw [hlsl4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hptr_u64_exp : ptr.toNat + (17 * buckets + 8) ≤ 2 ^ 64 := hptr_u64
        have hctrl_nat : ctrl.toNat = ptr.toNat + 16 * buckets := by
          dsimp only [ctrl]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hctrl_bnd : ctrl.toNat + (buckets + 8) ≤ 2 ^ 64 := by omega
        have hsplit : ptsToUninit ptr req =
            (TableBucketsOwn ctrl newEntries ∗ ptsToUninit ctrl (buckets + 8)) :=
          split_fresh_table_uninit ptr buckets hptr_u64
        have hor_b8 : (0#64 : BitVec 64) ||| (bBv + 8#64) = bBv + 8#64 := by simp
        rw [hsplit]
        refine wc_call_args (spec := memsetUninitV4Spec)
          (argVals := [.int .w64 ctrl, .int .w64 255#64, .int .w64 (bBv + 8#64)])
          (F := interp (L := atomIpm) w0.mem ∗ TableBucketsOwn ctrl newEntries ∗
                m.Block ptr req ∗ ta.Pool netBudget (liveUsed + Pure.tableAllocCost req) 1 sc ∗ F)
          (by
            change [Val.int .w64 (ptr + (bBv <<< 4)),
                    Val.int .w64 255#64, Val.int .w64 ((0#64 : BitVec 64) ||| (bBv + 8#64))] = _
            rw [hlsl4_eq, hor_b8])
          (show arm64V4Arch.hasCall envCtx 3 3 memsetUninitV4Spec from
            Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ?_ fun rets3 => ?_
        · dsimp only [memsetUninitV4Spec]
          ipm enter as [[hBkt, hCtrlU], hBlk, hPool, hMem, hF]
          ipm goal split left [hCtrlU]
          · ipm goal exists ctrl, 255#64, (bBv + 8#64)
            rw [hadd8_nat]
            ipm goal split left []; · ipm goal pure; exact ⟨rfl, hctrl_bnd⟩
            · ipm frame
          · ipm frame
        dsimp only [memsetUninitV4Spec]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun dst => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun c => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun n => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun ret => ?_
        refine Entails.trans (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hargs3, hrets3, _⟩ => ?_
        subst hrets3
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs3
        rcases hargs3 with ⟨h1, h2, h3⟩
        rw [← h1, ← h2, ← h3, hadd8_nat]
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        wc_br
        have hsub1_eq : bBv - 1#64 = newMask := by
          apply BitVec.eq_of_toNat_eq
          have h1le : (1#64 : BitVec 64) ≤ bBv := by rw [BitVec.le_def, hb_nat]; change 1 ≤ buckets; omega
          dsimp only [newMask]
          rw [BitVec.toNat_sub_of_le h1le, hb_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hgl_eq :
            (if bBv.ult 9#64 = true then bBv - 1#64
             else ((bBv >>> 3) <<< 3) - (bBv >>> 3)) = newGl := by
          have h := hw_fullCapacity_pow2 hk2 hk30
          have hult : bBv.ult 9#64 = ConditionHolds .CC (subPState bBv 9#64) :=
            Bool.eq_iff_iff.mpr (by simp [BitVec.ult_iff_lt])
          dsimp only [bBv, buckets, newGl] at hult ⊢
          rw [hult]; exact h
        rw [hgl_eq, hsub1_eq, hlsl4_eq]
        -- Promote freshly `memset`-initialized `newCtrl` into `w.mem` as `.mut` Origin 1 via `interp_mmap_origin`!
        let ctrlBs := List.replicate (buckets + 8) Pure.TAG_EMPTY
        have hff8 : BitVec.truncate 8 (255#64 : BitVec 64) = Pure.TAG_EMPTY := rfl
        rw [hff8]
        let st1 := (w0.mem.alloc ⟨.mut, ⟨ctrl, ctrlBs.length⟩⟩ ctrlBs).1
        have hws1 : st1.WellSized := wellSized_mmap_origin hws0 .mut ctrl ctrlBs
        have hOrig1 : st1.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨ctrl, ctrlBs.length⟩⟩] := rfl
        have hB1 : st1.bytes 1 = ctrlBs := by
          dsimp only [st1, w0, mkMem1, MemState.alloc]; simp
        let w1 : WorldState SepProp :=
          ⟨st1, TableBucketsOwn ctrl newEntries ∗ m.Block ptr req ∗
                ta.Pool netBudget (liveUsed + Pure.tableAllocCost req) 1 sc⟩
        refine Entails.trans (Q := interpWorld (L := atomIpm) sepPropState w1 ∗ F) ?_ ?_
        · rw [interpWorld_atom_eq, sepPropState_interp]
          refine Entails.trans
            (Q := (interp (L := atomIpm) w0.mem ∗ ptsTo ctrl .full ctrlBs) ∗
                  (TableBucketsOwn ctrl newEntries ∗ m.Block ptr req ∗
                   ta.Pool netBudget (liveUsed + Pure.tableAllocCost req) 1 sc ∗ F))
            (by sep_perm) ?_
          refine Entails.trans
            (sepConj_mono_left _ (interp_mmap_origin (L := atomIpm) w0.mem .mut ctrl ctrlBs)) ?_
          dsimp only [w1, st1]; sep_perm
        refine hb_with_capacity_store_hdr_wp w1 mapPtr ctrl newMask newGl
          ⟨.mut, ⟨ctrl, ctrlBs.length⟩⟩ hOrig1 hws1 hmap_bnd ?_
        dsimp only [w1, Kind.dq]; rw [hB1]
        let hNew : RawMapHdr :=
          { ctrl := ctrl, bucketMask := newMask, growthLeft := newGl, items := 0#64 }
        have hmir_eq : ctrlBs =
            Pure.mirrorCtrlBytes newEntries.length (newEntries.map Pure.BucketEntry.ctrlByte) :=
          replicate_tagEmpty_eq_mirrorCtrlBytes hk2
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
        refine Entails.trans ?_ hRet
        rw [hmir_eq, hcost_eq, hcnt_eq]
        ipm enter as [hhdr, hctrl_full, [hbuckets, hblk, hpool'], hF]
        ipm goal split left [hhdr, hblk, hbuckets, hctrl_full]
        · ipm ctx unfold [U64MapOwn, TableBackingOwn]
          ipm goal exists hNew
          rw [hnonempty]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm goal split left []
          · ipm goal pure
            exact ⟨hmap_ne, hmap_al, hmap_bnd, hinv_new, refinesAssocMap_replicate_empty buckets⟩
          · ipm frame [hhdr]
            dsimp only [hNew]
            rw [halloc_base, List.length_replicate]
            ipm goal split left []
            · ipm goal pure
              exact ⟨rfl, by rw [hgl_nat], rfl, hptr_ne, hptr_al, hctrl_nat, hptr_uva, hptr_u64⟩
            · ipm frame
        · ipm frame

/-! ## 4. Top-Level `hashbrown_with_capacity` Proofs (`hb_with_capacity_atom_ok`, `hb_with_capacity_ok`) -/

/-- Atom-level proof of `hbWithCapacityAtom`. -/
public theorem hb_with_capacity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  let envCtx : arm64V4Arch.EnvCtx := wcEnvCtx pl ta.Pool m.Block netBudget liveUsed sc
  let calleeStack : Arm64AtomCalleeDesc → Nat :=
    fun d => if d.sym == 2 then m.mallocStackNeed else 0
  have hVen : ctx ⊢ AtomVeneersLoaded hbWithCapacityAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have hoff : ∀ r ∈ hbWithCapacityAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        r.offset = 0xb8 ∨ r.offset = 0xc4 ∨ r.offset = 0xf4 ∨
        r.offset = 0x100 ∨ r.offset = 0x114 := by decide
    rcases hoff r hr hkind with h | h | h | h | h
    · rw [h]; exact hpl_app.ven_hb_with_cap_shim
    · rw [h]; exact hpl_app.ven_hb_with_cap_alloc
    · rw [h]; exact hpl_app.ven_hb_with_cap_memset
    · rw [h]; exact hpl_app.ven_hb_with_cap_ovf
    · rw [h]; exact hpl_app.ven_hb_with_cap_err
  have hStackLe : ∀ d ∈ hbWithCapacity_hints.callees, calleeStack d ≤ m.mallocStackNeed := by
    have hAll : ∀ x ∈ hbWithCapacity_hints.callees, x.sym = 1 ∨ x.sym = 2 ∨ x.sym = 3 := by
      decide +kernel
    intro d hd; rcases hAll d hd with h | h | h <;> simp [calleeStack, h]
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hbWithCapacity_hints.callees → hbWithCapacity_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec)) := by
    have hAll : ∀ x ∈ hbWithCapacity_hints.callees,
        x = { sym := 1, target := .sym rustNoAllocShimSym false, addend := 0, ccId := 1,
              stackNeed := 0, flavor := .sysv, preserveDRegs := [] } ∨
        x = { sym := 2, target := .sym rustAllocSym false, addend := 0, ccId := 2,
              stackNeed := 64, flavor := .sysv, preserveDRegs := [] } ∨
        x = { sym := 3, target := .sym "memset" false, addend := 0, ccId := 3,
              stackNeed := 32, flavor := .sysv, preserveDRegs := [] } := by decide +kernel
    have hSymRes : ∀ s : String, pl.resolveTarget (.sym s false) 0 = pl.symAddr s := fun s => by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
    intro desc calleeCc sig spec hDesc hLookup hSig hCall
    rcases hAll desc hDesc with rfl | rfl | rfl
    · rcases hCall with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbWithCapacity_ccEntries[1]!).2 :=
          (Option.some.inj ((show hbWithCapacity_ccTable.lookup 1 = some (hbWithCapacity_ccEntries[1]!).2 by decide +kernel).symm.trans hLookup)).symm
        subst hCc
        exact fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl 0) (fun _ => affine_elim _)
          (fun _ _ => pure_intro rfl) (rust_no_alloc_shim_in_ctx hpl_app hshim_noalloc)
      · cases h
      · cases h
    · rcases hCall with ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
      · cases h
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbWithCapacity_ccEntries[2]!).2 :=
          (Option.some.inj ((show hbWithCapacity_ccTable.lookup 2 = some (hbWithCapacity_ccEntries[2]!).2 by decide +kernel).symm.trans hLookup)).symm
        subst hCc
        refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) ?_ ?_
          (rust_alloc_table_ok m ta netBudget liveUsed 0 sc hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx)
        · intro rb; dsimp only [rustAllocTableV4Spec, rustAllocTablePoolSpec]
          refine sepExists_elim fun _ => sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨hargs, h1, h2, h3, h4⟩ => ?_
          change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _ at hargs
          simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
          rcases hargs with ⟨rfl, rfl⟩; exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (Entails.refl _)
        · intro rb rb'; dsimp only [rustAllocTableV4Spec, rustAllocTablePoolSpec]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ rb.x0)
          refine Entails.trans ?_ (sepExists_intro _ rb.x1)
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
          exact pure_sepConj_intro_left ⟨rfl, rfl, h1, h2, h3, h4⟩ (Entails.refl _)
      · cases h
    · rcases hCall with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · cases h
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbWithCapacity_ccEntries[3]!).2 :=
          (Option.some.inj ((show hbWithCapacity_ccTable.lookup 3 = some (hbWithCapacity_ccEntries[3]!).2 by decide +kernel).symm.trans hLookup)).symm
        subst hCc
        refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl 0) ?_ ?_ hmemset
        · intro rb; dsimp only [memsetUninitV4Spec, MuslRust.memsetUninitSpec]
          refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
            pure_sepConj_elim_left fun ⟨hargs, hbnd⟩ => ?_
          change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _ at hargs
          simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
          rcases hargs with ⟨rfl, rfl, rfl⟩; exact pure_sepConj_intro_left hbnd (Entails.refl _)
        · intro rb rb'; dsimp only [memsetUninitV4Spec, MuslRust.memsetUninitSpec]
          refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)))
            (by sep_perm) (pure_sepConj_elim_left fun hret => ?_)
          refine Entails.trans ?_ (sepExists_intro _ rb.x0)
          refine Entails.trans ?_ (sepExists_intro _ rb.x1)
          refine Entails.trans ?_ (sepExists_intro _ rb.x2)
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
          exact pure_sepConj_intro_left ⟨rfl, rfl, hret⟩ (Entails.refl _)
  have hSyms : ∀ desc ∈ hbWithCapacity_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
    intro desc hd
    have hAll : ∀ x ∈ hbWithCapacity_hints.syms,
        x = { sym := 0, target := .atom { unit := "hashbrown_verified", idx := 12 } 0, addend := 0 } := by
      decide +kernel
    rw [hAll desc hd]; rfl
  have hLower := hbWithCapacity_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed calleeStack
    hcode hVen hStackLe hCalls hSyms
  have hFrameSize : hbWithCapacity_hints.frameSize = 64 := rfl
  have hAllocNil : hbWithCapacity_l2.allocas = [] := rfl
  have hArgsEq : ∀ rb : MachineRegs,
      readCallConvArgs hbWithCapacity_cc rb = [.int .w64 rb.x0, .int .w64 rb.x8] := fun _ => rfl
  rw [AbiCallOk.def_iff]
  intro rb capStk hsp hcapStk
  let newEntries := List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty
  let outPost : SepProp :=
    U64MapOwn m.Block mapPtr newEntries [] ∗
    ta.Pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount newEntries) sc
  dsimp only [hbWithCapacitySpec] at hcapStk ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = cap ∧ rb.x8 = mapPtr ∧ cap.toNat ≤ MaxWithCapacity ∧
            mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
            liveUsed + liveTableCost newEntries ≤ netBudget⌝ ∗
           (ptsToUninit mapPtr 32 ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
            ta.Pool netBudget liveUsed 0 sc)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx8, hcap_max, hmap_ne, hmap_al, hmap_bnd, hbudget⟩ => ?_
  -- Materialize `ptsToUninit mapPtr 32` into a `FlatSlab` (`FlatFallback`) for `.mut` Origin 0!
  refine reaches_materialize_flatSlab mapPtr 32 hmap_bnd fun s hsBase hsLen => ?_
  have hsBytesLen : s.toBytes.length = 32 := by rw [FlatSlab.toBytes_length, hsLen]
  have hsPts : s.interp (L := atomIpm) = ptsTo mapPtr .full s.toBytes := by
    rw [← hsBase]; rfl
  by_cases hcap0 : cap = 0#64
  · -- `cap = 0`: Origin 0 = 32B `.mut` `mapPtr`, Origin 1 = 8B `.immut .discarded` `.rodata` ctrl
    have hbuckets0 : Pure.capacityToBuckets cap.toNat = 0 := by rw [hcap0]; rfl
    let emptyCtrl := pl.atomAddr hbEmptyCtrlDataAtom.id
    let o1 : Origin := ⟨.immut .discarded, ⟨emptyCtrl, 8⟩⟩
    let w0 : WorldState SepProp :=
      ⟨mkMem2 ⟨.mut, ⟨mapPtr, 32⟩⟩ s.toBytes o1 (List.replicate 8 Pure.TAG_EMPTY),
       ta.Pool netBudget liveUsed 0 sc⟩
    have hws0 : w0.mem.WellSized := wellSized_mkMem2 hsBytesLen (by simp [o1])
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
             (s.interp (L := atomIpm) ∗
              ptsTo emptyCtrl .discarded (List.replicate 8 Pure.TAG_EMPTY) ∗
              ta.Pool netBudget liveUsed 0 sc))
      (by
        have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
        have hro : ctx ⊢ ptsTo emptyCtrl .discarded (List.replicate 8 Pure.TAG_EMPTY) :=
          Entails.trans hempty (hbEmptyCtrlDataAtom_ptsTo' pl)
        ipm enter as [hs, [pers hctx, hregs, hstk, hpool]]
        ipm have pers hctrl0 consuming hctx by hro
        ipm frame) ?_
    refine reaches_of_regionLiftTerm_noTpidrWith (stSpec := sepPropState)
      (rv := { entry := 0, bodyBlocks := [0, 3, 13], exits := [] })
      (pre := fun _ args w => args = [.int .w64 cap, .int .w64 mapPtr] ∧ w = w0)
      (exitPost := fun _ _ _ => False)
      rfl rfl hsp (by rw [hFrameSize]; omega) hLower
      (fun ab _ => by
        rw [hAllocNil, allocaRes_nil, sepConj_emp]
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨by rw [hArgsEq, hx0, hx8], rfl⟩ ?_
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, hsPts]
        dsimp only [w0, o1, Kind.dq]; sep_perm)
      fun ab _ args w F ⟨hargs, hw⟩ _ => ?_
    subst hargs; subst hw
    wp_erased_enter with hbWithCapacity_l2_blk0
    wp_erased_pure
    have hor_map : (0#64 : BitVec 64) ||| mapPtr = mapPtr := by simp
    rw [hor_map]
    wc_condBr
    · intro _
      wp_erased_enter with hbWithCapacity_l2_blk3
      wp_erased_pure
      wc_br
      have hctrl_addr : arm64V4Arch.symAddr envCtx 0 = emptyCtrl := by
        dsimp only [arm64V4Arch, envCtx, wcEnvCtx, emptyCtrl]
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show ({ unit := "hashbrown_verified", idx := 12 } : AtomId) = hbEmptyCtrlDataAtom.id from rfl,
          BitVec.add_zero]
      rw [hctrl_addr]
      refine hb_with_capacity_store_hdr_wp w0 mapPtr emptyCtrl 0#64 0#64 o1 rfl hws0 hmap_bnd ?_
      rw [hAllocNil, allocaRes_nil, emp_sepConj]
      refine Entails.trans ?_ (bupd_intro _)
      refine retPost_intro fun rb' _ => ?_
      dsimp only [outPost, newEntries, w0, o1, Kind.dq, mkMem2]
      rw [hbuckets0]
      let h0 : RawMapHdr :=
        { ctrl := emptyCtrl, bucketMask := 0#64, growthLeft := 0#64, items := 0#64 }
      ipm enter as [hhdr, hctrl, hpool, _]
      ipm goal split left [hhdr, hctrl]
      · ipm ctx unfold [U64MapOwn, TableBackingOwn]
        ipm goal exists h0
        simp only [List.replicate_zero, List.isEmpty_nil, ↓reduceIte]
        ipm goal split left []
        · ipm goal pure
          exact ⟨hmap_ne, hmap_al, hmap_bnd, Or.inl ⟨rfl, rfl, rfl⟩, refinesAssocMap_replicate_empty 0⟩
        · ipm frame [hhdr]
          ipm goal split left []
          · ipm goal pure
            exact ⟨trivial, rfl, rfl, rfl, hpl_app.empty_ctrl_nonnull,
              hpl_app.empty_ctrl_align, hpl_app.empty_ctrl_bound⟩
          · ipm frame
      · simp only [List.replicate_zero, liveTableCost, liveTableCount, List.isEmpty_nil, ↓reduceIte,
          Nat.add_zero]
        ipm frame
    · intro hne; exact absurd (beq_iff_eq.mpr hcap0) (by rw [hne]; decide)
  · -- `1 ≤ cap ≤ 4096`: Origin 0 = 32B `.mut` `mapPtr` (promoted to 2 origins after `memset`!)
    have hcap_ge1 : 1 ≤ cap.toNat := by
      by_cases h0 : cap.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcap0
      · omega
    have hmax_val : MaxWithCapacity = 4096 := rfl
    let w0 : WorldState SepProp :=
      ⟨mkMem1 ⟨.mut, ⟨mapPtr, 32⟩⟩ s.toBytes, ta.Pool netBudget liveUsed 0 sc⟩
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
             (s.interp (L := atomIpm) ∗ ta.Pool netBudget liveUsed 0 sc))
      (by sep_perm) ?_
    refine reaches_of_regionLiftTerm_noTpidrWith (stSpec := sepPropState)
      (rv := { entry := 0, bodyBlocks := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13], exits := [] })
      (pre := fun _ args w => args = [.int .w64 cap, .int .w64 mapPtr] ∧ w = w0)
      (exitPost := fun _ _ _ => False)
      rfl rfl hsp (by rw [hFrameSize]; omega) hLower
      (fun ab _ => by
        rw [hAllocNil, allocaRes_nil, sepConj_emp]
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨by rw [hArgsEq, hx0, hx8], rfl⟩ ?_
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, hsPts]
        dsimp only [w0, Kind.dq]; exact Entails.refl _)
      fun ab _ args w F ⟨hargs, hw⟩ _ => ?_
    subst hargs; subst hw
    wp_erased_enter with hbWithCapacity_l2_blk0
    wp_erased_pure
    have hor_map : (0#64 : BitVec 64) ||| mapPtr = mapPtr := by simp
    rw [hor_map]
    wc_condBr
    · intro hcbz0; exact absurd (beq_iff_eq.mp hcbz0) hcap0
    · intro _
      wp_erased_enter with hbWithCapacity_l2_blk1
      wp_erased_pure
      wc_condBr
      · -- `15 ≤ cap ≤ 4096`: `b4 → b5 → b6 → b7`
        intro hge15
        have hcap15 : 15 ≤ cap.toNat := by
          have h := BitVec.le_def.mp (of_decide_eq_true hge15)
          have c15 : (15#64 : BitVec 64).toNat = 15 := rfl; omega
        wp_erased_enter with hbWithCapacity_l2_blk4
        wp_erased_pure
        wc_condBr
        · intro hlsr61; exfalso
          have hz : cap >>> 61 = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            change cap.toNat / 2 ^ 61 = 0; omega
          rw [hz] at hlsr61; exact absurd hlsr61 (by decide)
        · intro _
          obtain ⟨k, hk5, hk13, hcap_eq, hclz_eq⟩ :=
            hw_capacityToBuckets_ge15 cap (m := 13) (by decide) (by decide) hcap15 (by omega)
          wp_erased_enter with hbWithCapacity_l2_blk5
          wp_erased_pure
          have hmagic_eq :
              bvInsertBits 48 16 (bvInsertBits 32 16 (bvInsertBits 16 16 0x2493#64 0x9249#64) 0x4924#64)
                0x2492#64 = 0x2492492492492493#64 := by decide
          rw [hmagic_eq, mulhU_w64_eq]
          have hclz_raw :
              (0xffffffffffffffff#64 : BitVec 64) >>>
                ((evalUnOp .clz .w64
                  (((((((cap <<< 3).zeroExtend 128 *
                        (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
                      (((cap <<< 3) -
                        ((((cap <<< 3).zeroExtend 128 *
                          (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) - 1#64)).toNat % 64) =
                BitVec.ofNat 64 (2 ^ k - 1) := by
            dsimp only [evalUnOp, W.bits]
            rw [bvClz_eq_countLeadingZeros]
            simpa [shift64] using hclz_eq
          rw [hclz_raw]
          wc_condBr
          · intro hhi_mask; exfalso
            have hgt := BitVec.lt_def.mp (of_decide_eq_true hhi_mask)
            have cmax : (0x0ffffffffffffffe#64 : BitVec 64).toNat = 0x0ffffffffffffffe := rfl
            have hpow : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
            rw [cmax, BitVec.toNat_ofNat] at hgt
            change 0x0ffffffffffffffe < (2 ^ k - 1) % 2 ^ 64 at hgt; omega
          · intro _
            wp_erased_enter with hbWithCapacity_l2_blk6
            wp_erased_pure
            wc_br
            have hadd1 : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
              apply BitVec.eq_of_toNat_eq
              have hk_le : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
              have hk_ge : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk5
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              change ((2 ^ k - 1) % 2 ^ 64 + 1) % 2 ^ 64 = (2 ^ k) % 2 ^ 64; omega
            rw [hadd1]
            dsimp only [outPost, newEntries] at hbudget ⊢; rw [hcap_eq] at hbudget ⊢
            exact hb_with_capacity_alloc_tail_wp m ta mapPtr s.toBytes k netBudget liveUsed sc
              hsBytesLen (by omega) hk13 hmap_ne hmap_al hmap_bnd hbudget (by
                rw [hAllocNil, allocaRes_nil, emp_sepConj]
                exact Entails.trans (by sep_perm) (Entails.trans (retPost_intro fun _ _ =>
                  Entails.trans (sepConj_elim_left _ F) (Entails.refl _)) (bupd_intro _)))
      · -- `1 ≤ cap < 15`: `b2 → b7`
        intro hge15
        have hcap_lt15 : cap.toNat < 15 := by
          have hn : ¬ (15#64 : BitVec 64) ≤ cap := fun hle =>
            absurd (BitVec.ule_iff_le.mpr hle) (by rw [hge15]; decide)
          rw [BitVec.le_def] at hn; have c15 : (15#64 : BitVec 64).toNat = 15 := rfl; omega
        obtain ⟨k, hk2, hk4, hcap_eq, hlt15_eq⟩ :=
          hw_capacityToBuckets_lt15 cap hcap_ge1 hcap_lt15
        wp_erased_enter with hbWithCapacity_l2_blk2
        wp_erased_pure
        wc_br
        have hcsel_eq :
            (if cap.ult 4#64 = true then 4#64 else (cap &&& 8#64) + 8#64) =
              BitVec.ofNat 64 (2 ^ k) := by
          have hult : cap.ult 4#64 = ConditionHolds .CC (subPState cap 4#64) :=
            Bool.eq_iff_iff.mpr (by simp [BitVec.ult_iff_lt])
          rw [hult]; exact hlt15_eq
        rw [hcsel_eq]
        dsimp only [outPost, newEntries] at hbudget ⊢; rw [hcap_eq] at hbudget ⊢
        exact hb_with_capacity_alloc_tail_wp m ta mapPtr s.toBytes k netBudget liveUsed sc
          hsBytesLen hk2 (by omega) hmap_ne hmap_al hmap_bnd hbudget (by
            rw [hAllocNil, allocaRes_nil, emp_sepConj]
            exact Entails.trans (by sep_perm) (Entails.trans (retPost_intro fun _ _ =>
              Entails.trans (sepConj_elim_left _ F) (Entails.refl _)) (bupd_intro _)))

/-- Public symbol-level proof of `hashbrown_with_capacity` matching
    `HashbrownMapOps.with_capacity_ok`. -/
@[fn_spec "hashbrown_with_capacity"]
public theorem hb_with_capacity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

end CaseStudies.Hashbrown.Proofs.V4