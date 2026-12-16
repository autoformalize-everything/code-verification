/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignumModel
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulDigitsV4

/-!
# `Big32x40::mul_digits` Verification (`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulDigits`)

ProofLib V4 (`wpBlockTerm`) proof of `core::num::imp::bignum::Big32x40::mul_digits` covering both
`self.size < other.len` and `self.size ≥ other.len` paths.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.FloatV4

/-- `Big32x40::mul_digits(self, other)` ABI contract (`stackNeed := 176`). -/
@[expose] def big32x40MulDigitsSpec (ptr otherPtr : BitVec 64) (dq : Dfrac) (v : Nat)
    (other : List (BitVec 32)) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧
      rb.x1 = otherPtr ∧
      rb.x2 = BitVec.ofNat 64 other.length ∧
      BigCanon other ∧
      other.length ≤ 40 ∧
      otherPtr.toNat + 4 * other.length ≤ 2 ^ 64 ∧
      v * bigVal other < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v ∗
    ptsTo otherPtr dq (u32ListBytes other)
  post := fun _ rb' =>
    ⌜rb'.x0 = ptr⌝ ∗
    Big32x40Own ptr (v * bigVal other) ∗
    ptsTo otherPtr dq (u32ListBytes other)

@[simp] theorem big32x40MulDigitsSpec_frameX16 (ptr otherPtr : BitVec 64) (dq : Dfrac) (v : Nat)
    (other : List (BitVec 32)) :
    (big32x40MulDigitsSpec ptr otherPtr dq v other).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem big32x40MulDigitsSpec_frameX30 (ptr otherPtr : BitVec 64) (dq : Dfrac) (v : Nat)
    (other : List (BitVec 32)) :
    (big32x40MulDigitsSpec ptr otherPtr dq v other).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right Nat.zero_lt_two h

private theorem bv64_add_sub1 {a b c : Nat} (h : a + b = c + 1) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b - 1#64 = BitVec.ofNat 64 c := by
  rw [bv64_ofNat_add, h, ← bv64_ofNat_add1]
  bv_omega

private theorem bv64_carry_addr (base : BitVec 64) {a b c d : Nat} (h : a + b + c = d + 1) :
    (base - 4#64 + ((BitVec.ofNat 64 a + BitVec.ofNat 64 b) <<< 2)) + (BitVec.ofNat 64 c <<< 2) =
      base + BitVec.ofNat 64 (4 * d) := by
  rw [bv64_ofNat_add, bv64_ofNat_shl2, bv64_ofNat_shl2]
  have h1 : (base - 4#64 + BitVec.ofNat 64 (4 * (a + b))) + BitVec.ofNat 64 (4 * c) =
      base + (BitVec.ofNat 64 (4 * (a + b) + 4 * c) - 4#64) := by
    rw [← bv64_ofNat_add]; bv_omega
  have h2 : 4 * (a + b) + 4 * c = 4 * d + 4 := by omega
  rw [h1, h2, ← bv64_ofNat_add4]; bv_omega

private theorem bv64_add_left_cancel {a b c : BitVec 64} (h : a + b = a + c) : b = c := by
  bv_omega

private theorem bv64_ult_ofNat_false {a b : Nat} (hle : a ≤ b) (hb : b ≤ 40) :
    (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a) = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_ne_4mul_step {j n : Nat} (hj : j + 1 < n) (hn : n ≤ 40) :
    BitVec.ofNat 64 (4 * n) ≠ BitVec.ofNat 64 (4 * j) + 4#64 := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add]
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at ht
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem bv64_eq_4mul_step {j n : Nat} (hj : j + 1 = n) :
    BitVec.ofNat 64 (4 * j) + 4#64 = BitVec.ofNat 64 (4 * n) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add]
  apply congrArg (BitVec.ofNat 64); omega

/-- Pure step arithmetic for the inner multiply-accumulate loop of `Big32x40::mul_digits`. -/
private theorem mul_inner_step_arith (acc : List (BitVec 32)) (idx : Nat) (hidx : idx < acc.length)
    (b d carry : BitVec 32) :
    let sum64 : BitVec 64 := (carry.zeroExtend 64 + (acc[idx]'hidx).zeroExtend 64) + b.zeroExtend 64 * d.zeroExtend 64
    let lo32 : BitVec 32 := sum64.truncate 32
    let hi32 : BitVec 32 := (sum64 >>> 32).truncate 32
    sum64 >>> 32 = hi32.zeroExtend 64 ∧
    bigVal (acc.set idx lo32) + hi32.toNat * 2 ^ (32 * (idx + 1)) =
      bigVal acc + carry.toNat * 2 ^ (32 * idx) + b.toNat * d.toNat * 2 ^ (32 * idx) := by
  intro sum64 lo32 hi32
  have har := umaddl_step_arith b d carry (acc[idx]'hidx)
  have hhi_zext : sum64 >>> 32 = hi32.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [hi32]
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt har.2, Nat.mod_eq_of_lt (by omega)]
  have hhi_toNat : hi32.toNat = (sum64 >>> 32).toNat := by
    dsimp only [hi32]
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt har.2]
  refine ⟨hhi_zext, ?_⟩
  have hs := bigVal_set acc (idx := idx) hidx lo32
  have hpow : 2 ^ (32 * (idx + 1)) = 2 ^ 32 * 2 ^ (32 * idx) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : lo32.toNat * 2 ^ (32 * idx) + hi32.toNat * 2 ^ (32 * (idx + 1)) =
      (b.toNat * d.toNat + carry.toNat + (acc[idx]'hidx).toNat) * 2 ^ (32 * idx) := by
    rw [hpow, hhi_toNat]
    have : hi32.toNat * (2 ^ 32 * 2 ^ (32 * idx)) = (hi32.toNat * 2 ^ 32) * 2 ^ (32 * idx) := by ac_rfl
    rw [← hhi_toNat, this, ← Nat.add_mul, hhi_toNat]
    exact congrArg (· * 2 ^ (32 * idx)) har.1
  rw [Nat.add_mul, Nat.add_mul] at h1
  omega

/-- Pure value-combination lemma for one inductive step of the `mul_digits` inner loop. -/
private theorem mul_inner_val_combine {bs acc acc1 acc' : List (BitVec 32)}
    {i j : Nat} (hj : j < bs.length) {d carry hi32 carry' : BitVec 32}
    (hstep : bigVal acc1 + hi32.toNat * 2 ^ (32 * (i + j + 1)) =
      bigVal acc + carry.toNat * 2 ^ (32 * (i + j)) + (bs[j]'hj).toNat * d.toNat * 2 ^ (32 * (i + j)))
    (hrest : bigVal acc' + carry'.toNat * 2 ^ (32 * (i + bs.length)) =
      bigVal acc1 + hi32.toNat * 2 ^ (32 * (i + (j + 1))) +
      d.toNat * bigVal (bs.drop (j + 1)) * 2 ^ (32 * (i + (j + 1)))) :
    bigVal acc' + carry'.toNat * 2 ^ (32 * (i + bs.length)) =
      bigVal acc + carry.toNat * 2 ^ (32 * (i + j)) +
      d.toNat * bigVal (bs.drop j) * 2 ^ (32 * (i + j)) := by
  have hdrop : bigVal (bs.drop j) = (bs[j]'hj).toNat + 2 ^ 32 * bigVal (bs.drop (j + 1)) := by
    rw [List.drop_eq_getElem_cons hj, bigVal_cons]
  have hij1 : i + (j + 1) = i + j + 1 := by omega
  rw [hij1] at hrest
  have hpow : 2 ^ (32 * (i + j + 1)) = 2 ^ 32 * 2 ^ (32 * (i + j)) := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  rw [hrest, hdrop]
  rw [Nat.mul_add d.toNat, Nat.add_mul]
  have h1 : d.toNat * (2 ^ 32 * bigVal (bs.drop (j + 1))) * 2 ^ (32 * (i + j)) =
      d.toNat * bigVal (bs.drop (j + 1)) * 2 ^ (32 * (i + j + 1)) := by
    rw [hpow]; ac_rfl
  have h2 : d.toNat * (bs[j]'hj).toNat = (bs[j]'hj).toNat * d.toNat := Nat.mul_comm _ _
  rw [h1, h2]; omega

/-- Shared schoolbook multiply-accumulate invariant step for a nonzero outer limb `a[i]`. -/
private theorem schoolbook_outer_step {a b acc accMid : List (BitVec 32)}
    {i sz : Nat} {carry : BitVec 64}
    (_ha_canon : BigCanon a) (hb_canon : BigCanon b)
    (hi : i < a.length) (hb_pos : 1 ≤ b.length)
    (hacc_len : acc.length = 40) (hmid_len : accMid.length = 40)
    (hsz_le : sz ≤ 40) (hacc_canon : BigCanon (acc.take sz))
    (hacc_zero : ∀ t (_ht1 : sz ≤ t) (ht2 : t < 40), acc[t]'(by omega) = 0#32)
    (hacc_val : bigVal acc = bigVal (a.take i) * bigVal b)
    (hprod_fit : bigVal a * bigVal b < 2 ^ 1280)
    (hai_ne : a[i]'hi ≠ 0#32)
    (hmid_val : bigVal accMid + carry.toNat * 2 ^ (32 * (i + b.length)) =
      bigVal acc + (a[i]'hi).toNat * bigVal b * 2 ^ (32 * i))
    (hmid_hi_eq : ∀ t (_ht1 : i + b.length ≤ t) (ht2 : t < 40), accMid[t]'(by omega) = acc[t]'(by omega))
    (hcarry_lt : carry.toNat < 2 ^ 32) :
    let prodNext := bigVal (a.take (i + 1)) * bigVal b
    sz ≤ i + b.length ∧
    i + b.length ≤ 40 ∧
    (carry = 0#64 →
      bigVal accMid = prodNext ∧
      BigCanon (accMid.take (i + b.length)) ∧
      (∀ t (_ht1 : i + b.length ≤ t) (ht2 : t < 40), accMid[t]'(by omega) = 0#32)) ∧
    (carry ≠ 0#64 →
      i + b.length < 40 ∧
      let accNew := accMid.set (i + b.length) (carry.truncate 32)
      bigVal accNew = prodNext ∧
      BigCanon (accNew.take (i + b.length + 1)) ∧
      (∀ t (_ht1 : i + b.length + 1 ≤ t) (ht2 : t < 40), accNew[t]'(by simp [accNew, hmid_len]; omega) = 0#32)) := by
  have hb_ne : b ≠ [] := by intro h; simp [h] at hb_pos
  have hb_ge : 2 ^ (32 * (b.length - 1)) ≤ bigVal b := bigCanon_val_ge_pow hb_canon hb_ne
  have hai_pos : 1 ≤ (a[i]'hi).toNat := by
    have : (a[i]'hi).toNat ≠ 0 := fun h => hai_ne (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have hprod_eq : bigVal (a.take (i + 1)) * bigVal b =
      bigVal acc + (a[i]'hi).toNat * bigVal b * 2 ^ (32 * i) := by
    rw [bigVal_take_succ a hi, Nat.add_mul, hacc_val]
    congr 1; ac_rfl
  have htake_le : bigVal (a.take (i + 1)) ≤ bigVal a := by
    have hsp : a = a.take (i + 1) ++ a.drop (i + 1) := (List.take_append_drop (i + 1) a).symm
    have hsplit : bigVal a = bigVal (a.take (i + 1)) + 2 ^ (32 * (a.take (i + 1)).length) * bigVal (a.drop (i + 1)) := by
      conv => lhs; rw [hsp]
      rw [bigVal_append]
    omega
  have hprod_lt : bigVal (a.take (i + 1)) * bigVal b < 2 ^ 1280 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ htake_le) hprod_fit
  have hsz_le_ib : sz ≤ i + b.length := by
    by_cases hle : sz ≤ i + b.length
    · exact hle
    · have hsz_pos : 1 ≤ sz := by omega
      have htk_ne : acc.take sz ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take, hacc_len] at this; omega
      have hge := bigCanon_val_ge_pow hacc_canon htk_ne
      rw [List.length_take, Nat.min_eq_left (by omega)] at hge
      rw [← bigVal_eq_take_of_zeros (by omega) (by simpa [hacc_len] using hacc_zero), hacc_val] at hge
      have hlt_a : bigVal (a.take i) < 2 ^ (32 * i) := by
        have := bigVal_lt_pow (a.take i)
        rwa [List.length_take, Nat.min_eq_left (by omega)] at this
      have hlt_b : bigVal b < 2 ^ (32 * b.length) := bigVal_lt_pow b
      have hlt_mul : bigVal (a.take i) * bigVal b < 2 ^ (32 * (i + b.length)) := by
        have h1 : bigVal (a.take i) * bigVal b < 2 ^ (32 * i) * 2 ^ (32 * b.length) :=
          Nat.mul_lt_mul'' hlt_a hlt_b
        rwa [← Nat.pow_add, ← Nat.mul_add] at h1
      have hpow_le : 2 ^ (32 * (i + b.length)) ≤ 2 ^ (32 * (sz - 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hib_le40 : i + b.length ≤ 40 := by
    have hge_term : 2 ^ (32 * (i + b.length - 1)) ≤ (a[i]'hi).toNat * bigVal b * 2 ^ (32 * i) := by
      have h1 : 1 * 2 ^ (32 * (b.length - 1)) ≤ (a[i]'hi).toNat * bigVal b :=
        Nat.mul_le_mul hai_pos hb_ge
      rw [Nat.one_mul] at h1
      have h2 := Nat.mul_le_mul_right (2 ^ (32 * i)) h1
      rw [← Nat.pow_add] at h2
      have heq : 32 * (b.length - 1) + 32 * i = 32 * (i + b.length - 1) := by omega
      rwa [heq] at h2
    have hlt_pow : 2 ^ (32 * (i + b.length - 1)) < 2 ^ 1280 := by omega
    by_cases hle : i + b.length ≤ 40
    · exact hle
    · have hge_exp : 1280 ≤ 32 * (i + b.length - 1) := by
        have h1 : 40 ≤ i + b.length - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hle))
        exact Nat.mul_le_mul_left 32 h1
      exact absurd hlt_pow (Nat.not_lt.mpr (pow2_le_pow2 (a := 1280) hge_exp))
  have hmid_zero : ∀ t (ht1 : i + b.length ≤ t) (ht2 : t < 40), accMid[t]'(by omega) = 0#32 := by
    intro t ht1 ht2
    rw [hmid_hi_eq t ht1 ht2]
    exact hacc_zero t (by omega) ht2
  refine ⟨hsz_le_ib, hib_le40, ?_, ?_⟩
  · intro hc0
    have hv : bigVal accMid = bigVal (a.take (i + 1)) * bigVal b := by
      rw [hc0, BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero] at hmid_val
      rw [hprod_eq]; exact hmid_val
    have hge_val : 2 ^ (32 * (i + b.length - 1)) ≤ bigVal accMid := by
      rw [hv, hprod_eq]
      have h1 : 1 * 2 ^ (32 * (b.length - 1)) ≤ (a[i]'hi).toNat * bigVal b :=
        Nat.mul_le_mul hai_pos hb_ge
      rw [Nat.one_mul] at h1
      have h2 := Nat.mul_le_mul_right (2 ^ (32 * i)) h1
      rw [← Nat.pow_add, show 32 * (b.length - 1) + 32 * i = 32 * (i + b.length - 1) by omega] at h2
      omega
    exact ⟨hv, bigCanon_take_of_ge_pow (by omega) (by omega) (by simpa [hmid_len] using hmid_zero) hge_val,
           hmid_zero⟩
  · intro hcne
    have hcpos : 1 ≤ carry.toNat := by
      have : carry.toNat ≠ 0 := fun h => hcne (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hib_lt40 : i + b.length < 40 := by
      have hge_c : 2 ^ (32 * (i + b.length)) ≤ carry.toNat * 2 ^ (32 * (i + b.length)) := by
        simpa using Nat.mul_le_mul_right (2 ^ (32 * (i + b.length))) hcpos
      have hlt_pow : 2 ^ (32 * (i + b.length)) < 2 ^ 1280 := by omega
      by_cases hlt : i + b.length < 40
      · exact hlt
      · have hge_exp : 1280 ≤ 32 * (i + b.length) := Nat.mul_le_mul_left 32 (Nat.le_of_not_lt hlt)
        exact absurd hlt_pow (Nat.not_lt.mpr (pow2_le_pow2 (a := 1280) hge_exp))
    refine ⟨hib_lt40, ?_⟩
    dsimp only
    have htrunc_toNat : (carry.truncate 32).toNat = carry.toNat := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcarry_lt]
    have hmid_old0 : accMid[i + b.length]'(by omega) = 0#32 := hmid_zero (i + b.length) (Nat.le_refl _) hib_lt40
    have hset_val : bigVal (accMid.set (i + b.length) (carry.truncate 32)) =
        bigVal (a.take (i + 1)) * bigVal b := by
      have hs := bigVal_set accMid (idx := i + b.length) (by omega) (carry.truncate 32)
      rw [hmid_old0, BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero, htrunc_toNat] at hs
      rw [hs, hprod_eq]; exact hmid_val
    have hnew_zero : ∀ t (ht1 : i + b.length + 1 ≤ t) (ht2 : t < 40),
        (accMid.set (i + b.length) (carry.truncate 32))[t]'(by simp [hmid_len]; omega) = 0#32 := by
      intro t ht1 ht2
      rw [List.getElem_set_ne (by omega)]
      exact hmid_zero t (by omega) ht2
    have hge_val : 2 ^ (32 * (i + b.length + 1 - 1)) ≤
        bigVal (accMid.set (i + b.length) (carry.truncate 32)) := by
      rw [hset_val, hprod_eq, ← hmid_val]
      have h1 : 1 * 2 ^ (32 * (i + b.length)) ≤ carry.toNat * 2 ^ (32 * (i + b.length)) :=
        Nat.mul_le_mul_right _ hcpos
      simp only [Nat.one_mul, Nat.add_sub_cancel] at h1 ⊢; omega
    exact ⟨hset_val,
           bigCanon_take_of_ge_pow (by omega) (by simp [hmid_len]; omega)
             (by simpa [hmid_len] using hnew_zero) hge_val,
           hnew_zero⟩

/-! ## Spatial 160-Byte Split/Join Helpers -/

private theorem ptsToUninit_160_split10 (p : BitVec 64) :
    ptsToUninit p 160 =
      ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗
      ptsToUninit (p + 0x20#64) 16 ∗ ptsToUninit (p + 0x30#64) 16 ∗
      ptsToUninit (p + 0x40#64) 16 ∗ ptsToUninit (p + 0x50#64) 16 ∗
      ptsToUninit (p + 0x60#64) 16 ∗ ptsToUninit (p + 0x70#64) 16 ∗
      ptsToUninit (p + 0x80#64) 16 ∗ ptsToUninit (p + 0x90#64) 16 := by
  have h1 : ptsToUninit p 160 = ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 144 :=
    ptsToUninit_split p 16 144 (by omega)
  have h2 : ptsToUninit (p + 0x10#64) 144 = ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 128 := by
    have := ptsToUninit_split (p + 0x10#64) 16 128 (by omega)
    simpa [show p + 0x10#64 + 16#64 = p + 0x20#64 by bv_omega] using this
  have h3 : ptsToUninit (p + 0x20#64) 128 = ptsToUninit (p + 0x20#64) 16 ∗ ptsToUninit (p + 0x30#64) 112 := by
    have := ptsToUninit_split (p + 0x20#64) 16 112 (by omega)
    simpa [show p + 0x20#64 + 16#64 = p + 0x30#64 by bv_omega] using this
  have h4 : ptsToUninit (p + 0x30#64) 112 = ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 96 := by
    have := ptsToUninit_split (p + 0x30#64) 16 96 (by omega)
    simpa [show p + 0x30#64 + 16#64 = p + 0x40#64 by bv_omega] using this
  have h5 : ptsToUninit (p + 0x40#64) 96 = ptsToUninit (p + 0x40#64) 16 ∗ ptsToUninit (p + 0x50#64) 80 := by
    have := ptsToUninit_split (p + 0x40#64) 16 80 (by omega)
    simpa [show p + 0x40#64 + 16#64 = p + 0x50#64 by bv_omega] using this
  have h6 : ptsToUninit (p + 0x50#64) 80 = ptsToUninit (p + 0x50#64) 16 ∗ ptsToUninit (p + 0x60#64) 64 := by
    have := ptsToUninit_split (p + 0x50#64) 16 64 (by omega)
    simpa [show p + 0x50#64 + 16#64 = p + 0x60#64 by bv_omega] using this
  have h7 : ptsToUninit (p + 0x60#64) 64 = ptsToUninit (p + 0x60#64) 16 ∗ ptsToUninit (p + 0x70#64) 48 := by
    have := ptsToUninit_split (p + 0x60#64) 16 48 (by omega)
    simpa [show p + 0x60#64 + 16#64 = p + 0x70#64 by bv_omega] using this
  have h8 : ptsToUninit (p + 0x70#64) 48 = ptsToUninit (p + 0x70#64) 16 ∗ ptsToUninit (p + 0x80#64) 32 := by
    have := ptsToUninit_split (p + 0x70#64) 16 32 (by omega)
    simpa [show p + 0x70#64 + 16#64 = p + 0x80#64 by bv_omega] using this
  have h9 : ptsToUninit (p + 0x80#64) 32 = ptsToUninit (p + 0x80#64) 16 ∗ ptsToUninit (p + 0x90#64) 16 := by
    have := ptsToUninit_split (p + 0x80#64) 16 16 (by omega)
    simpa [show p + 0x80#64 + 16#64 = p + 0x90#64 by bv_omega] using this
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ptsTo_160_split10 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 160) :
    ptsTo p .full bs =
      ptsTo p .full (bs.take 16) ∗
      ptsTo (p + 0x10#64) .full ((bs.drop 16).take 16) ∗
      ptsTo (p + 0x20#64) .full ((bs.drop 32).take 16) ∗
      ptsTo (p + 0x30#64) .full ((bs.drop 48).take 16) ∗
      ptsTo (p + 0x40#64) .full ((bs.drop 64).take 16) ∗
      ptsTo (p + 0x50#64) .full ((bs.drop 80).take 16) ∗
      ptsTo (p + 0x60#64) .full ((bs.drop 96).take 16) ∗
      ptsTo (p + 0x70#64) .full ((bs.drop 112).take 16) ∗
      ptsTo (p + 0x80#64) .full ((bs.drop 128).take 16) ∗
      ptsTo (p + 0x90#64) .full (bs.drop 144) := by
  have hstep : ∀ (q : BitVec 64) (xs : List (BitVec 8)) (m : Nat),
      xs.length = 16 + m → 16 + m ≤ 2 ^ 64 →
      ptsTo q .full xs = ptsTo q .full (xs.take 16) ∗ ptsTo (q + 0x10#64) .full (xs.drop 16) := by
    intro q xs m hxl hmb
    have hsp : xs = xs.take 16 ++ xs.drop 16 := (List.take_append_drop 16 xs).symm
    have hl1 : (xs.take 16).length = 16 := by rw [List.length_take]; omega
    have hl2 : (xs.drop 16).length = m := by rw [List.length_drop]; omega
    conv => lhs; rw [hsp]
    rw [ptsTo_append (by rw [hl1, hl2]; exact hmb), hl1]
  have h1 := hstep p bs 144 (by omega) (by omega)
  have h2 := hstep (p + 0x10#64) (bs.drop 16) 128 (by simp [hlen]) (by omega)
  have h3 := hstep (p + 0x20#64) (bs.drop 32) 112 (by simp [hlen]) (by omega)
  have h4 := hstep (p + 0x30#64) (bs.drop 48) 96 (by simp [hlen]) (by omega)
  have h5 := hstep (p + 0x40#64) (bs.drop 64) 80 (by simp [hlen]) (by omega)
  have h6 := hstep (p + 0x50#64) (bs.drop 80) 64 (by simp [hlen]) (by omega)
  have h7 := hstep (p + 0x60#64) (bs.drop 96) 48 (by simp [hlen]) (by omega)
  have h8 := hstep (p + 0x70#64) (bs.drop 112) 32 (by simp [hlen]) (by omega)
  have h9 := hstep (p + 0x80#64) (bs.drop 128) 16 (by simp [hlen]) (by omega)
  simp only [List.drop_drop, show p + 0x10#64 + 0x10#64 = p + 0x20#64 by bv_omega,
    show p + 0x20#64 + 0x10#64 = p + 0x30#64 by bv_omega,
    show p + 0x30#64 + 0x10#64 = p + 0x40#64 by bv_omega,
    show p + 0x40#64 + 0x10#64 = p + 0x50#64 by bv_omega,
    show p + 0x50#64 + 0x10#64 = p + 0x60#64 by bv_omega,
    show p + 0x60#64 + 0x10#64 = p + 0x70#64 by bv_omega,
    show p + 0x70#64 + 0x10#64 = p + 0x80#64 by bv_omega,
    show p + 0x80#64 + 0x10#64 = p + 0x90#64 by bv_omega] at h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem u32ListBytes_replicate40_zero_take16 (k : Nat) (hk : k ≤ 9) :
    ((u32ListBytes (List.replicate 40 0#32)).drop (16 * k)).take 16 = Arm64.leBytes128 0#128 := by
  have h : ∀ m : Fin 10,
      ((u32ListBytes (List.replicate 40 0#32)).drop (16 * m.val)).take 16 = Arm64.leBytes128 0#128 := by
    decide
  exact h ⟨k, by omega⟩

private theorem u32ListBytes_replicate40_zero_drop144 :
    (u32ListBytes (List.replicate 40 0#32)).drop 144 = Arm64.leBytes128 0#128 := by
  decide

private theorem encodeLE_decodeLE_w128 (bs : List (BitVec 8)) (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs := by
  unfold Val.encodeLE Val.decodeLE
  simpa [List.take_of_length_le (by omega : bs.length ≤ 16)] using
    AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)

/-! ## ProofLib V4 Block-by-Block Proof of `Big32x40::mul_digits` -/

private theorem big_mul_digits_epilogue_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {oldArr acc : List (BitVec 32)} {oldSz : BitVec 64} {resSz : Nat}
    {F : SepProp}
    (hptr_bnd : ptr.toNat + 168 ≤ 2 ^ 64)
    (hold : oldArr.length = 40) (hacc : acc.length = 40)
    (hres_le : resSz ≤ 40) (hacc_canon : BigCanon (acc.take resSz))
    (hacc_zero : ∀ t (_ht1 : resSz ≤ t) (ht2 : t < 40), acc[t]'(by omega) = 0#32)
    (hpost : (|==> (ptsToUninit (ab 0) 160 ∗
        (Big32x40Own ptr (bigVal acc) ∗ F))) ⊢
        post [.int .w64 ptr]) :
    (ptsTo (ab 0) .full (u32ListBytes acc) ∗
     ptsTo ptr .full (u32ListBytes oldArr) ∗
     ptsToU64 (ptr + 0xa0#64) .full oldSz ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulDigits_l2 ab post tailPost onExit 28
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 resSz)] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 28 _ _ rfl _ ?_
  have hacc_b : (u32ListBytes acc).length = 160 := by rw [u32ListBytes_length, hacc]
  have hold_b : (u32ListBytes oldArr).length = 160 := by rw [u32ListBytes_length, hold]
  have hab_sp := ptsTo_160_split10 (ab 0) (u32ListBytes acc) hacc_b
  have hptr_sp := ptsTo_160_split10 ptr (u32ListBytes oldArr) hold_b
  have hptr_sp' := ptsTo_160_split10 ptr (u32ListBytes acc) hacc_b
  have hlen16 : ∀ (bs : List (BitVec 8)) (off : Nat), bs.length = 160 → off ≤ 144 →
      ((bs.drop off).take 16).length = 16 := by
    intro bs off hl ho; rw [List.length_take, List.length_drop]; omega
  have hlen144 : ∀ (bs : List (BitVec 8)), bs.length = 160 → (bs.drop 144).length = 16 := by
    intro bs hl; rw [List.length_drop]; omega
  -- Helper for 16-byte addresses
  have ha1 : ab 0 + 0x60#64 + 0x10#64 = ab 0 + 0x70#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : ptr + 0x60#64 + 0x10#64 = ptr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : ab 0 + 0x80#64 + 0x10#64 = ab 0 + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : ptr + 0x80#64 + 0x10#64 = ptr + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : ab 0 + 0x20#64 + 0x10#64 = ab 0 + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : ptr + 0x20#64 + 0x10#64 = ptr + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have ha7 : ab 0 + 0x40#64 + 0x10#64 = ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have ha8 : ptr + 0x40#64 + 0x10#64 = ptr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have ha9 : ab 0 + 0#64 = ab 0 := BitVec.add_zero _
  have ha10 : ab 0 + 0#64 + 0x10#64 = ab 0 + 0x10#64 := by rw [BitVec.add_zero]
  rw [hab_sp, hptr_sp]
  -- Pair 1: 0x60, 0x70
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x60#64) .full (((u32ListBytes acc).drop 96).take 16) rfl (hlen16 _ 96 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x70#64) .full (((u32ListBytes acc).drop 112).take 16) ha1 (hlen16 _ 112 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x60#64) (((u32ListBytes oldArr).drop 96).take 16) rfl (hlen16 _ 96 hold_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x70#64) (((u32ListBytes oldArr).drop 112).take 16) ha2 (hlen16 _ 112 hold_b (by omega)) ?_)
  -- Pair 2: 0x80, 0x90
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x80#64) .full (((u32ListBytes acc).drop 128).take 16) rfl (hlen16 _ 128 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x90#64) .full ((u32ListBytes acc).drop 144) ha3 (hlen144 _ hacc_b) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x80#64) (((u32ListBytes oldArr).drop 128).take 16) rfl (hlen16 _ 128 hold_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x90#64) ((u32ListBytes oldArr).drop 144) ha4 (hlen144 _ hold_b) ?_)
  -- Pair 3: 0x20, 0x30
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x20#64) .full (((u32ListBytes acc).drop 32).take 16) rfl (hlen16 _ 32 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x30#64) .full (((u32ListBytes acc).drop 48).take 16) ha5 (hlen16 _ 48 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x20#64) (((u32ListBytes oldArr).drop 32).take 16) rfl (hlen16 _ 32 hold_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x30#64) (((u32ListBytes oldArr).drop 48).take 16) ha6 (hlen16 _ 48 hold_b (by omega)) ?_)
  -- Pair 4: 0x40, 0x50
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x40#64) .full (((u32ListBytes acc).drop 64).take 16) rfl (hlen16 _ 64 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x50#64) .full (((u32ListBytes acc).drop 80).take 16) ha7 (hlen16 _ 80 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x40#64) (((u32ListBytes oldArr).drop 64).take 16) rfl (hlen16 _ 64 hold_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x50#64) (((u32ListBytes oldArr).drop 80).take 16) ha8 (hlen16 _ 80 hold_b (by omega)) ?_)
  -- Pair 5: 0x00, 0x10
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0) .full ((u32ListBytes acc).take 16) ha9 (by simp [hacc_b]) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_load_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 0x10#64) .full (((u32ListBytes acc).drop 16).take 16) ha10 (hlen16 _ 16 hacc_b (by omega)) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ ptr ((u32ListBytes oldArr).take 16) rfl (by simp [hold_b]) ?_)
  v4_skip_pure
  refine wpOps_conseq (by sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w128 _ _ _ _ _ _ (ptr + 0x10#64) (((u32ListBytes oldArr).drop 16).take 16) rfl (hlen16 _ 16 hold_b (by omega)) ?_)
  -- Store size at ptr + 0xa0
  v4_skip_pure
  refine wpOps_conseq (by unfold ptsToU64; sep_perm) (wpOps_cons_store_full_erased _ _ _ _ .w64 _ _ _ _ _ _ (ptr + 0xa0#64) (Arm64.leBytes64 oldSz) rfl (by simp [Arm64.leBytes64]) ?_)
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_
  v4_eval_simp
  -- Simplify all 10 encodeLE (decodeLE _) back to slices
  rw [encodeLE_decodeLE_w128 ((u32ListBytes acc).take 16) (by simp [hacc_b]),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 16).take 16) (hlen16 _ 16 hacc_b (by omega)),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 32).take 16) (hlen16 _ 32 hacc_b (by omega)),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 48).take 16) (hlen16 _ 48 hacc_b (by omega)),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 64).take 16) (hlen16 _ 64 hacc_b (by omega)),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 80).take 16) (hlen16 _ 80 hacc_b (by omega)),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 96).take 16) (hlen16 _ 96 hacc_b (by omega)),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 112).take 16) (hlen16 _ 112 hacc_b (by omega)),
      encodeLE_decodeLE_w128 (((u32ListBytes acc).drop 128).take 16) (hlen16 _ 128 hacc_b (by omega)),
      encodeLE_decodeLE_w128 ((u32ListBytes acc).drop 144) (hlen144 _ hacc_b),
      encodeLE_w64_int64]
  have hacc_take_eq : acc.take resSz = bigOfNat (bigVal acc) := by
    have hv := bigVal_eq_take_of_zeros (arr := acc) (sz := resSz) (by omega)
      (fun t ht1 ht2 => hacc_zero t ht1 (by omega))
    exact bigCanon_eq_of_bigVal_eq hacc_canon (bigCanon_bigOfNat _) (by rw [bigVal_bigOfNat, hv])
  have hacc_eq : acc = bigOfNat (bigVal acc) ++ List.replicate (40 - (bigOfNat (bigVal acc)).length) 0#32 := by
    have hlen_of : (bigOfNat (bigVal acc)).length = resSz := by
      rw [← hacc_take_eq, List.length_take]; omega
    apply List.ext_getElem
    · simp [hacc, hlen_of]; omega
    · intro k hk1 hk2
      by_cases hlt : k < resSz
      · rw [List.getElem_append_left (by omega)]
        have hk' : k < (acc.take resSz).length := by rw [List.length_take]; omega
        have heq : (bigOfNat (bigVal acc))[k]? = (acc.take resSz)[k]? := congrArg (·[k]?) hacc_take_eq.symm
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk', Option.some.injEq] at heq
        rw [heq, List.getElem_take]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        exact hacc_zero k (by omega) (by omega)
  have hlen_of : (bigOfNat (bigVal acc)).length = resSz := by
    rw [← hacc_take_eq, List.length_take]; omega
  refine Entails.trans ?_ hpost
  have hrejoin :
      (ptsTo (ab 0) .full ((u32ListBytes acc).take 16) ∗
       ptsTo (ab 0 + 0x10#64) .full (((u32ListBytes acc).drop 16).take 16) ∗
       ptsTo (ab 0 + 0x20#64) .full (((u32ListBytes acc).drop 32).take 16) ∗
       ptsTo (ab 0 + 0x30#64) .full (((u32ListBytes acc).drop 48).take 16) ∗
       ptsTo (ab 0 + 0x40#64) .full (((u32ListBytes acc).drop 64).take 16) ∗
       ptsTo (ab 0 + 0x50#64) .full (((u32ListBytes acc).drop 80).take 16) ∗
       ptsTo (ab 0 + 0x60#64) .full (((u32ListBytes acc).drop 96).take 16) ∗
       ptsTo (ab 0 + 0x70#64) .full (((u32ListBytes acc).drop 112).take 16) ∗
       ptsTo (ab 0 + 0x80#64) .full (((u32ListBytes acc).drop 128).take 16) ∗
       ptsTo (ab 0 + 0x90#64) .full ((u32ListBytes acc).drop 144)) ∗
      (ptsTo ptr .full ((u32ListBytes acc).take 16) ∗
       ptsTo (ptr + 0x10#64) .full (((u32ListBytes acc).drop 16).take 16) ∗
       ptsTo (ptr + 0x20#64) .full (((u32ListBytes acc).drop 32).take 16) ∗
       ptsTo (ptr + 0x30#64) .full (((u32ListBytes acc).drop 48).take 16) ∗
       ptsTo (ptr + 0x40#64) .full (((u32ListBytes acc).drop 64).take 16) ∗
       ptsTo (ptr + 0x50#64) .full (((u32ListBytes acc).drop 80).take 16) ∗
       ptsTo (ptr + 0x60#64) .full (((u32ListBytes acc).drop 96).take 16) ∗
       ptsTo (ptr + 0x70#64) .full (((u32ListBytes acc).drop 112).take 16) ∗
       ptsTo (ptr + 0x80#64) .full (((u32ListBytes acc).drop 128).take 16) ∗
       ptsTo (ptr + 0x90#64) .full ((u32ListBytes acc).drop 144)) ∗
      ptsTo (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 resSz)) ∗ F ⊢
      |==> (ptsToUninit (ab 0) 160 ∗ (Big32x40Own ptr (bigVal acc) ∗ F)) := by
    rw [← hab_sp, ← hptr_sp']
    have huninit : ptsTo (ab 0) .full (u32ListBytes acc) ⊢ |==> ptsToUninit (ab 0) 160 := by
      have h := ptsTo_uninit_of_full (ab 0) (u32ListBytes acc)
      rwa [hacc_b] at h
    have hbig : ptsTo ptr .full (u32ListBytes acc) ∗
        ptsTo (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 resSz)) ⊢
        Big32x40Own ptr (bigVal acc) := by
      unfold Big32x40Own ptsToU64
      rw [← hacc_eq, hlen_of]
      refine Entails.trans (by sep_perm :
        ptsTo ptr .full (u32ListBytes acc) ∗ ptsTo (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 resSz)) ⊢
        emp ∗ (ptsTo ptr .full (u32ListBytes acc) ∗ ptsTo (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 resSz)))) ?_
      exact sepConj_mono (pure_intro ⟨hptr_bnd, by omega⟩) Entails.rfl
    refine Entails.trans (sepConj_mono huninit (Entails.trans (by sep_perm) (sepConj_mono hbig Entails.rfl))) ?_
    exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  exact Entails.trans (by sep_perm) hrejoin

/-- Branch 1 inner loop (`blk 7` ↔ `blk 8` → `blk 9`): multiplies `other[j..]` by `d` into `acc[i+j..]`. -/
private theorem big_mul_digits_b1_inner_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr otherPtr : BitVec 64} {dq : Dfrac} {other : List (BitVec 32)} {F : SepProp}
    {x9 x10 x11 x13 x14 x15 x16 x18 : BitVec 64} {d : BitVec 32} {i : Nat}
    (hother_le : other.length ≤ 40) (hi_len : i + other.length ≤ 40)
    (rem j : Nat) (hrem : rem + j = other.length) (hrem_pos : 1 ≤ rem)
    (acc : List (BitVec 32)) (hacc : acc.length = 40)
    (carry : BitVec 32)
    (hcont : ∀ (acc' : List (BitVec 32)) (carry' : BitVec 32),
      (hacc' : acc'.length = 40) →
      bigVal acc' + carry'.toNat * 2 ^ (32 * (i + other.length)) =
        bigVal acc + carry.toNat * 2 ^ (32 * (i + j)) +
        d.toNat * bigVal (other.drop j) * 2 ^ (32 * (i + j)) →
      (∀ t (_ht1 : i + other.length ≤ t) (ht2 : t < 40), acc'[t]'(by omega) = acc[t]'(by omega)) →
      (ptsTo (ab 0) .full (u32ListBytes acc') ∗ ptsTo otherPtr dq (u32ListBytes other) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulDigits_l2 ab post tailPost onExit 9
          [.int .w64 ptr, .int .w64 otherPtr, .int .w64 (BitVec.ofNat 64 other.length),
           .int .w64 (carry'.zeroExtend 64), .int .w64 x9, .int .w64 x10, .int .w64 x11,
           .int .w64 (BitVec.ofNat 64 (4 * other.length)), .int .w64 x13, .int .w64 x14,
           .int .w64 x15, .int .w64 x16, .int .w64 x18]) :
    (ptsTo (ab 0) .full (u32ListBytes acc) ∗ ptsTo otherPtr dq (u32ListBytes other) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulDigits_l2 ab post tailPost onExit 7
      [.int .w64 ptr, .int .w64 otherPtr, .int .w64 (BitVec.ofNat 64 other.length),
       .int .w64 (d.zeroExtend 64), .int .w64 (carry.zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 (4 * j)), .int .w64 (BitVec.ofNat 64 (i + j)),
       .int .w64 x9, .int .w64 x10, .int .w64 x11,
       .int .w64 (BitVec.ofNat 64 (4 * other.length)), .int .w64 x13, .int .w64 x14,
       .int .w64 x15, .int .w64 x16, .int .w64 (ab 0 + BitVec.ofNat 64 (4 * i)), .int .w64 x18] := by
  induction rem generalizing j acc carry with
  | zero => omega
  | succ rem' ih =>
    have hj_lt : j < other.length := by omega
    have hij_lt : i + j < 40 := by omega
    -- blk 7: check i + j < 40 -> blk 8
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have hge40 : (0x28#64 : BitVec 64).ule (BitVec.ofNat 64 (i + j)) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hge40 rfl ?_; v4_norm_args
    -- blk 8: load acc[i+j], load other[j], umaddl, store acc[i+j], loop or exit
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
    v4_skip_pure
    have hab_addr : (ab 0 + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 (4 * j) =
        ab 0 + BitVec.ofNat 64 (4 * (i + j)) := by
      rw [BitVec.add_assoc, bv64_ofNat_add]; congr 2; omega
    refine wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ (ab 0) .full (u32ListBytes acc) (4 * (i + j))
      (Arm64.leBytes32 (acc[i + j]'(by omega))) hab_addr (by simp only [MemW.bytes, u32ListBytes_length, hacc]; omega)
      (readSlice_u32_limb (by omega)) ?_
    rw [decodeLE_w32_leBytes32]
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ otherPtr dq (u32ListBytes other) (4 * j)
      (Arm64.leBytes32 (other[j]'hj_lt)) rfl (by simp only [MemW.bytes, u32ListBytes_length]; omega)
      (readSlice_u32_limb hj_lt) ?_)
    rw [decodeLE_w32_leBytes32]
    v4_skip_pure
    have hsum_eq :
        (carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) +
          (other[j]'hj_lt).zeroExtend 64 * ((d.zeroExtend 64).truncate 32).zeroExtend 64 =
        (carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) +
          (other[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64 := by
      rw [bv32_zext64_trunc32]
    have har := mul_inner_step_arith acc (i + j) (by omega) (other[j]'hj_lt) d carry
    dsimp only at har
    let sum64 : BitVec 64 := (carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) + (other[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64
    let lo32 : BitVec 32 := sum64.truncate 32
    let hi32 : BitVec 32 := (sum64 >>> 32).truncate 32
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ (ab 0) (u32ListBytes acc) (4 * (i + j))
      hab_addr (by simp only [MemW.bytes, u32ListBytes_length, hacc]; omega) ?_)
    v4_eval_simp
    rw [encodeLE_w32_int32, hsum_eq, writeSlice_u32_limb (by omega) lo32]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have hsh : sum64 >>> 32 = hi32.zeroExtend 64 := har.1
    cases rem' with
    | zero =>
      have heq_end := bv64_eq_4mul_step (j := j) (n := other.length) (by omega)
      have hne_f : (BitVec.ofNat 64 (4 * other.length) != BitVec.ofNat 64 (4 * j) + 4#64) = false := by
        rw [heq_end]; simp
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne_f rfl ?_; v4_norm_args
      rw [show ((carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) + (other[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64) >>> 32 = hi32.zeroExtend 64 from hsh]
      have hdrop_one : other.drop j = [other[j]'hj_lt] := by
        rw [List.drop_eq_getElem_cons hj_lt, List.drop_of_length_le (by omega)]
      have hval_done : bigVal (acc.set (i + j) lo32) + hi32.toNat * 2 ^ (32 * (i + other.length)) =
          bigVal acc + carry.toNat * 2 ^ (32 * (i + j)) +
          d.toNat * bigVal (other.drop j) * 2 ^ (32 * (i + j)) := by
        rw [hdrop_one, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
            show i + other.length = i + j + 1 by omega, Nat.mul_comm d.toNat]
        exact har.2
      exact wpBlockTerm_conseq (by sep_perm) (hcont (acc.set (i + j) lo32) hi32 (by simp [hacc]) hval_done
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]))
    | succ rem'' =>
      have hne_t : (BitVec.ofNat 64 (4 * other.length) != BitVec.ofNat 64 (4 * j) + 4#64) = true :=
        bne_iff_ne.mpr (bv64_ne_4mul_step (by omega) hother_le)
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne_t rfl ?_; v4_norm_args
      rw [show ((carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) + (other[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64) >>> 32 = hi32.zeroExtend 64 from hsh]
      have h4j : BitVec.ofNat 64 (4 * j) + 4#64 = BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add, show 4 * j + 4 = 4 * (j + 1) by omega]
      have hij1 : BitVec.ofNat 64 (i + j) + 1#64 = BitVec.ofNat 64 (i + (j + 1)) := by
        rw [bv64_ofNat_add1, show i + j + 1 = i + (j + 1) by omega]
      rw [h4j, hij1]
      refine wpBlockTerm_conseq (by sep_perm) (ih (j + 1) (by omega) (by omega) (acc.set (i + j) lo32) (by simp [hacc]) hi32 ?_)
      intro acc' carry' hacc' hval' hhi'
      refine hcont acc' carry' hacc' (mul_inner_val_combine hj_lt har.2 hval') ?_
      intro t ht1 ht2
      rw [hhi' t ht1 ht2, List.getElem_set_ne (by omega)]

/-- Branch 1 outer loop (`blk 4` → `blk 5` → `blk 6..12` → `blk 3` → `blk 4` | `blk 28`). -/
private theorem big_mul_digits_b1_outer_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr otherPtr : BitVec 64} {dq : Dfrac} {ds oldArr other : List (BitVec 32)} {oldSz : BitVec 64}
    (hptr_bnd : ptr.toNat + 168 ≤ 2 ^ 64)
    (hds_canon : BigCanon ds) (hds_le : ds.length ≤ 40) (hold : oldArr.length = 40)
    (hds_pref : ∀ k (hk : k < ds.length), oldArr[k]'(by omega) = ds[k]'hk)
    (hother_canon : BigCanon other) (hother_pos : 1 ≤ other.length) (hother_le : other.length ≤ 40)
    (hprod_fit : bigVal ds * bigVal other < 2 ^ 1280)
    (hpost : ∀ acc : List (BitVec 32), acc.length = 40 → bigVal acc = bigVal ds * bigVal other →
      (|==> (ptsToUninit (ab 0) 160 ∗
        (Big32x40Own ptr (bigVal acc) ∗ ptsTo otherPtr dq (u32ListBytes other)))) ⊢
        post [.int .w64 ptr])
    (rem i0 k sz : Nat) (hrem : rem + i0 + k = ds.length)
    (acc : List (BitVec 32)) (hacc : acc.length = 40) (hsz_le : sz ≤ 40)
    (hacc_canon : BigCanon (acc.take sz))
    (hacc_zero : ∀ t (_ht1 : sz ≤ t) (ht2 : t < 40), acc[t]'(by omega) = 0#32)
    (hacc_val : bigVal acc = bigVal (ds.take (i0 + k)) * bigVal other) :
    (ptsTo (ab 0) .full (u32ListBytes acc) ∗
     ptsTo ptr .full (u32ListBytes oldArr) ∗
     ptsToU64 (ptr + 0xa0#64) .full oldSz ∗
     ptsTo otherPtr dq (u32ListBytes other)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulDigits_l2 ab post tailPost onExit 4
      [.int .w64 ptr, .int .w64 otherPtr, .int .w64 (BitVec.ofNat 64 other.length),
       .int .w64 (BitVec.ofNat 64 (i0 + k)),
       .int .w64 (BitVec.ofNat 64 i0), .int .w64 (BitVec.ofNat 64 sz),
       .int .w64 (ptr + BitVec.ofNat 64 (4 * ds.length)),
       .int .w64 (BitVec.ofNat 64 (4 * other.length)),
       .int .w64 (BitVec.ofNat 64 (other.length - 1)),
       .int .w64 (ab 0 - 4#64),
       .int .w64 (ptr + BitVec.ofNat 64 (4 * (i0 + k))),
       .int .w64 (BitVec.ofNat 64 k),
       .int .w64 (ab 0 - 4#64 + BitVec.ofNat 64 (4 * (i0 + k))),
       .int .w64 (ptr + BitVec.ofNat 64 (4 * i0))] := by
  induction rem generalizing i0 k sz acc with
  | zero =>
    have hik : i0 + k = ds.length := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, val_asBool_bool]; rw [hik]; simp) rfl ?_; v4_norm_args
    have hval_full : bigVal acc = bigVal ds * bigVal other := by
      rw [hacc_val, hik, List.take_of_length_le (Nat.le_refl _)]
    exact big_mul_digits_epilogue_wp hptr_bnd hold hacc hsz_le hacc_canon hacc_zero (hpost acc hacc hval_full)
  | succ rem' ih =>
    let i := i0 + k
    have hi_lt : i < ds.length := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have hne : (ptr + BitVec.ofNat 64 (4 * i) == ptr + BitVec.ofNat 64 (4 * ds.length)) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h
      have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * ds.length) := bv64_add_left_cancel h
      have ht := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
      omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne rfl ?_; v4_norm_args
    -- blk 5: load ds[i]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
    v4_skip_pure
    have hds_addr : ptr + BitVec.ofNat 64 (4 * i0) + (BitVec.ofNat 64 k <<< 2) =
        ptr + BitVec.ofNat 64 (4 * i) := by
      rw [bv64_ofNat_shl2, BitVec.add_assoc, bv64_ofNat_add]; congr 2; omega
    refine wpOps_conseq (by sep_perm) (wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ ptr .full (u32ListBytes oldArr) (4 * i)
      (Arm64.leBytes32 (oldArr[i]'(by omega))) hds_addr (by simp only [MemW.bytes, u32ListBytes_length, hold]; omega)
      (readSlice_u32_limb (by omega)) ?_)
    rw [decodeLE_w32_leBytes32, hds_pref i hi_lt]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    by_cases hdi : ds[i]'hi_lt = 0#32
    · -- Zero limb: loop back to blk 4 with k + 1
      have hbeq : (ds[i]'hi_lt == 0#32) = true := beq_iff_eq.mpr hdi
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hbeq rfl ?_; v4_norm_args
      have hval_next : bigVal acc = bigVal (ds.take (i0 + (k + 1))) * bigVal other := by
        rw [show i0 + (k + 1) = i + 1 by omega, bigVal_take_succ ds hi_lt, hdi, BitVec.toNat_zero,
            Nat.zero_mul, Nat.add_zero]
        exact hacc_val
      have ha_x4 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i0 + (k + 1)) := by
        rw [bv64_ofNat_add1, show i + 1 = i0 + (k + 1) by omega]
      have ha_x15 : ptr + BitVec.ofNat 64 (4 * i) + 4#64 = ptr + BitVec.ofNat 64 (4 * (i0 + (k + 1))) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add,
            show 4 * i + 4 = 4 * (i0 + (k + 1)) by omega]
      have ha_x16 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [bv64_ofNat_add1]
      have ha_x17 : ab 0 - 4#64 + BitVec.ofNat 64 (4 * i) + 4#64 = ab 0 - 4#64 + BitVec.ofNat 64 (4 * (i0 + (k + 1))) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add,
            show 4 * i + 4 = 4 * (i0 + (k + 1)) by omega]
      rw [ha_x4, ha_x15, ha_x16, ha_x17]
      exact wpBlockTerm_conseq (by sep_perm) (ih i0 (k + 1) sz (by omega) acc hacc hsz_le hacc_canon hacc_zero hval_next)
    · -- Nonzero limb: blk 6 -> b1_inner -> blk 9 -> (blk 10 -> blk 11)? -> blk 12 -> blk 3 -> blk 4
      have hbeq : (ds[i]'hi_lt == 0#32) = false := beq_false_of_ne hdi
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hbeq rfl ?_; v4_norm_args
      -- First prove `i + other.length ≤ 40` from `hprod_fit`
      have hi_other_le : i + other.length ≤ 40 := by
        have hother_ne : other ≠ [] := by intro h; simp [h] at hother_pos
        have hge_o := bigCanon_val_ge_pow hother_canon hother_ne
        have hdi_pos : 1 ≤ (ds[i]'hi_lt).toNat := by
          have : (ds[i]'hi_lt).toNat ≠ 0 := fun h => hdi (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        have hge_d : (ds[i]'hi_lt).toNat * 2 ^ (32 * i) ≤ bigVal ds := by
          have hsp : ds = ds.take i ++ ds[i]'hi_lt :: ds.drop (i + 1) := by
            conv => lhs; rw [← List.take_append_drop i ds]
            congr 1; exact List.drop_eq_getElem_cons hi_lt
          have hval_sp : bigVal ds = bigVal (ds.take i) + 2 ^ (32 * i) * ((ds[i]'hi_lt).toNat + 2 ^ 32 * bigVal (ds.drop (i + 1))) := by
            conv => lhs; rw [hsp]
            rw [bigVal_append, List.length_take, Nat.min_eq_left (by omega), bigVal_cons]
          have : (ds[i]'hi_lt).toNat * 2 ^ (32 * i) = 2 ^ (32 * i) * (ds[i]'hi_lt).toNat := Nat.mul_comm _ _
          rw [hval_sp, this, Nat.mul_add (2 ^ (32 * i))]
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        have hge_p : 2 ^ (32 * (i + other.length - 1)) ≤ bigVal ds * bigVal other := by
          have h1 : 1 * 2 ^ (32 * i) ≤ bigVal ds := Nat.le_trans (Nat.mul_le_mul_right _ hdi_pos) hge_d
          rw [Nat.one_mul] at h1
          have h2 := Nat.mul_le_mul h1 hge_o
          rw [← Nat.pow_add, show 32 * i + 32 * (other.length - 1) = 32 * (i + other.length - 1) by omega] at h2
          exact h2
        by_cases hle : i + other.length ≤ 40
        · exact hle
        · have h1280 : 1280 ≤ 32 * (i + other.length - 1) := by clear hprod_fit; omega
          exact absurd (Nat.le_trans (Nat.pow_le_pow_right (n := 2) Nat.zero_lt_two h1280) hge_p) (Nat.not_le.mpr hprod_fit)
      -- blk 6 -> blk 7
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      have hx17_eq : ab 0 - 4#64 + BitVec.ofNat 64 (4 * i) + 4#64 = ab 0 + BitVec.ofNat 64 (4 * i) :=
        bv64_sub4_add_add4 (ab 0) (BitVec.ofNat 64 (4 * i))
      have hx18_eq : BitVec.ofNat 64 i0 + (BitVec.ofNat 64 k + 1#64) = BitVec.ofNat 64 (i + 1) := by
        rw [bv64_ofNat_add1, bv64_ofNat_add, show i0 + (k + 1) = i + 1 by omega]
      have hx8_eq : (0#64 : BitVec 64) ||| BitVec.ofNat 64 i = BitVec.ofNat 64 i := BitVec.zero_or
      have hx15_eq : ptr + BitVec.ofNat 64 (4 * i) + 4#64 = ptr + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add,
            show 4 * i + 4 = 4 * (i + 1) by omega]
      rw [hx17_eq, hx18_eq, hx8_eq, hx15_eq, bv64_ofNat_add1]
      -- Invoke inner loop at blk 7
      refine wpBlockTerm_conseq (by sep_perm)
        (big_mul_digits_b1_inner_wp (dq := dq) (F := ptsTo ptr .full (u32ListBytes oldArr) ∗ ptsToU64 (ptr + 0xa0#64) .full oldSz)
          (i := i) hother_le hi_other_le other.length 0 (by omega) hother_pos acc hacc 0#32 ?_)
      intro accMid carry' hmid_len hmid_val hmid_hi_eq
      rw [BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero, List.drop_zero, Nat.add_zero] at hmid_val
      have hc_lt : (carry'.zeroExtend 64).toNat < 2 ^ 32 := bv32_zext64_toNat_lt carry'
      have hmid_val' : bigVal accMid + (carry'.zeroExtend 64).toNat * 2 ^ (32 * (i + other.length)) =
          bigVal acc + (ds[i]'hi_lt).toNat * bigVal other * 2 ^ (32 * i) := by
        rw [bv32_zext64_toNat_eq]; exact hmid_val
      have hout := schoolbook_outer_step hds_canon hother_canon hi_lt hother_pos
        hacc hmid_len hsz_le hacc_canon hacc_zero hacc_val hprod_fit hdi hmid_val' hmid_hi_eq hc_lt
      -- blk 9: check carry == 0
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      by_cases hc0 : carry'.zeroExtend 64 = 0#64
      · -- carry == 0 -> blk 12 -> blk 3 -> blk 4
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_iff_eq.mpr hc0) rfl ?_; v4_norm_args
        have ⟨hv', hc', hz'⟩ := hout.2.2.1 hc0
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        -- blk 3 -> blk 4
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        have hx8_12 : BitVec.ofNat 64 i0 + (0#64 ||| BitVec.ofNat 64 other.length) + BitVec.ofNat 64 (k + 1) - 1#64 =
            BitVec.ofNat 64 (i + other.length) := by
          rw [BitVec.zero_or, bv64_ofNat_add]
          exact bv64_add_sub1 (by omega)
        rw [hx8_12, bv64_ult_ofNat_false hout.1 hout.2.1,
            BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, bv64_ofNat_shl2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact wpBlockTerm_conseq (by sep_perm)
          (ih (i + 1) 0 (i + other.length) (by omega) accMid hmid_len hout.2.1 hc' hz' (by simpa [Nat.add_zero] using hv'))
      · -- carry != 0 -> blk 10 -> blk 11 -> blk 12 -> blk 3 -> blk 4
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_false_of_ne hc0) rfl ?_; v4_norm_args
        have ⟨hlt40, hv', hc', hz'⟩ := hout.2.2.2 hc0
        -- blk 10: bounds check i + other.length < 40 -> blk 11
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        have hidx_eq : BitVec.ofNat 64 (other.length - 1) + BitVec.ofNat 64 i0 + BitVec.ofNat 64 (k + 1) =
            BitVec.ofNat 64 (i + other.length) := by
          rw [bv64_ofNat_add, bv64_ofNat_add]; congr 1; omega
        have hge40 : (0x28#64 : BitVec 64).ule (BitVec.ofNat 64 (i + other.length)) = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, val_asBool_bool]; rw [hidx_eq, hge40]) rfl ?_; v4_norm_args
        -- blk 11: store carry at accMid[i + other.length] -> blk 12
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
        v4_skip_pure
        have hcarry_addr : (ab 0 - 4#64 + ((BitVec.ofNat 64 other.length + BitVec.ofNat 64 i0) <<< 2)) +
            (BitVec.ofNat 64 (k + 1) <<< 2) = ab 0 + BitVec.ofNat 64 (4 * (i + other.length)) :=
          bv64_carry_addr (ab 0) (by omega)
        refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ (ab 0) (u32ListBytes accMid) (4 * (i + other.length))
          hcarry_addr (by simp only [MemW.bytes, u32ListBytes_length, hmid_len]; omega) ?_
        v4_eval_simp
        rw [encodeLE_w32_int32, bv32_zext64_trunc32, writeSlice_u32_limb (by omega) carry']
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        -- blk 12 -> blk 3 -> blk 4
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        have hx8_12 : BitVec.ofNat 64 i0 + (BitVec.ofNat 64 other.length + 1#64) + BitVec.ofNat 64 (k + 1) - 1#64 =
            BitVec.ofNat 64 (i + other.length + 1) := by
          rw [bv64_ofNat_add1, bv64_ofNat_add]
          exact bv64_add_sub1 (by omega)
        rw [hx8_12, bv64_ult_ofNat_false (by omega) (by omega),
            BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, bv64_ofNat_shl2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have htrunc_c : (carry'.zeroExtend 64).truncate 32 = carry' := bv32_zext64_trunc32 carry'
        simp only [htrunc_c] at hv' hc' hz'
        exact wpBlockTerm_conseq (by sep_perm)
          (ih (i + 1) 0 (i + other.length + 1) (by omega) (accMid.set (i + other.length) carry')
            (by simp [hmid_len]) (by omega) hc' hz' (by simpa [Nat.add_zero] using hv'))

/-- Branch 2 inner loop (`blk 20` ↔ `blk 21` → `blk 22`): multiplies `ds[j..]` by `d` into `acc[i+j..]`. -/
private theorem big_mul_digits_b2_inner_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {ds oldArr : List (BitVec 32)} {F : SepProp}
    {x1 x10 x11 x12 x14 x15 x16 x17 : BitVec 64} {d : BitVec 32} {i : Nat}
    (hds_le : ds.length ≤ 40) (hold : oldArr.length = 40)
    (hds_pref : ∀ k (hk : k < ds.length), oldArr[k]'(by omega) = ds[k]'hk)
    (hi_len : i + ds.length ≤ 40)
    (rem j : Nat) (hrem : rem + j = ds.length) (hrem_pos : 1 ≤ rem)
    (acc : List (BitVec 32)) (hacc : acc.length = 40)
    (carry : BitVec 32)
    (hcont : ∀ (acc' : List (BitVec 32)) (carry' : BitVec 32),
      (hacc' : acc'.length = 40) →
      bigVal acc' + carry'.toNat * 2 ^ (32 * (i + ds.length)) =
        bigVal acc + carry.toNat * 2 ^ (32 * (i + j)) +
        d.toNat * bigVal (ds.drop j) * 2 ^ (32 * (i + j)) →
      (∀ t (_ht1 : i + ds.length ≤ t) (ht2 : t < 40), acc'[t]'(by omega) = acc[t]'(by omega)) →
      (ptsTo (ab 0) .full (u32ListBytes acc') ∗ ptsTo ptr .full (u32ListBytes oldArr) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulDigits_l2 ab post tailPost onExit 22
          [.int .w64 ptr, .int .w64 x1, .int .w64 (carry'.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 ds.length), .int .w64 x10, .int .w64 x11, .int .w64 x12,
           .int .w64 (BitVec.ofNat 64 (4 * ds.length)), .int .w64 x14, .int .w64 x15,
           .int .w64 x16, .int .w64 x17]) :
    (ptsTo (ab 0) .full (u32ListBytes acc) ∗ ptsTo ptr .full (u32ListBytes oldArr) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulDigits_l2 ab post tailPost onExit 20
      [.int .w64 ptr, .int .w64 x1, .int .w64 (d.zeroExtend 64),
       .int .w64 (carry.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (4 * j)),
       .int .w64 (BitVec.ofNat 64 ds.length), .int .w64 (BitVec.ofNat 64 (i + j)),
       .int .w64 x10, .int .w64 x11, .int .w64 x12,
       .int .w64 (BitVec.ofNat 64 (4 * ds.length)), .int .w64 x14, .int .w64 x15,
       .int .w64 x16, .int .w64 x17, .int .w64 (ab 0 + BitVec.ofNat 64 (4 * i))] := by
  induction rem generalizing j acc carry with
  | zero => omega
  | succ rem' ih =>
    have hj_lt : j < ds.length := by omega
    have hij_lt : i + j < 40 := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 20 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have hge40 : (0x28#64 : BitVec 64).ule (BitVec.ofNat 64 (i + j)) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hge40 rfl ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 21 _ _ rfl _ ?_
    v4_skip_pure
    have hab_addr : (ab 0 + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 (4 * j) =
        ab 0 + BitVec.ofNat 64 (4 * (i + j)) := by
      rw [BitVec.add_assoc, bv64_ofNat_add]; congr 2; omega
    refine wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ (ab 0) .full (u32ListBytes acc) (4 * (i + j))
      (Arm64.leBytes32 (acc[i + j]'(by omega))) hab_addr (by simp only [MemW.bytes, u32ListBytes_length, hacc]; omega)
      (readSlice_u32_limb (by omega)) ?_
    rw [decodeLE_w32_leBytes32]
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ ptr .full (u32ListBytes oldArr) (4 * j)
      (Arm64.leBytes32 (oldArr[j]'(by omega))) rfl (by simp only [MemW.bytes, u32ListBytes_length, hold]; omega)
      (readSlice_u32_limb (by omega)) ?_)
    rw [decodeLE_w32_leBytes32, hds_pref j hj_lt]
    v4_skip_pure
    have hsum_eq :
        (carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) +
          (ds[j]'hj_lt).zeroExtend 64 * ((d.zeroExtend 64).truncate 32).zeroExtend 64 =
        (carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) +
          (ds[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64 := by
      rw [bv32_zext64_trunc32]
    have har := mul_inner_step_arith acc (i + j) (by omega) (ds[j]'hj_lt) d carry
    dsimp only at har
    let sum64 : BitVec 64 := (carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) + (ds[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64
    let lo32 : BitVec 32 := sum64.truncate 32
    let hi32 : BitVec 32 := (sum64 >>> 32).truncate 32
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ (ab 0) (u32ListBytes acc) (4 * (i + j))
      hab_addr (by simp only [MemW.bytes, u32ListBytes_length, hacc]; omega) ?_)
    v4_eval_simp
    rw [encodeLE_w32_int32, hsum_eq, writeSlice_u32_limb (by omega) lo32]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have hsh : sum64 >>> 32 = hi32.zeroExtend 64 := har.1
    cases rem' with
    | zero =>
      have heq_end := bv64_eq_4mul_step (j := j) (n := ds.length) (by omega)
      have hne_f : (BitVec.ofNat 64 (4 * ds.length) != BitVec.ofNat 64 (4 * j) + 4#64) = false := by
        rw [heq_end]; simp
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne_f rfl ?_; v4_norm_args
      rw [show ((carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) + (ds[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64) >>> 32 = hi32.zeroExtend 64 from hsh]
      have hdrop_one : ds.drop j = [ds[j]'hj_lt] := by
        rw [List.drop_eq_getElem_cons hj_lt, List.drop_of_length_le (by omega)]
      have hval_done : bigVal (acc.set (i + j) lo32) + hi32.toNat * 2 ^ (32 * (i + ds.length)) =
          bigVal acc + carry.toNat * 2 ^ (32 * (i + j)) +
          d.toNat * bigVal (ds.drop j) * 2 ^ (32 * (i + j)) := by
        rw [hdrop_one, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
            show i + ds.length = i + j + 1 by omega, Nat.mul_comm d.toNat]
        exact har.2
      exact wpBlockTerm_conseq (by sep_perm) (hcont (acc.set (i + j) lo32) hi32 (by simp [hacc]) hval_done
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]))
    | succ rem'' =>
      have hne_t : (BitVec.ofNat 64 (4 * ds.length) != BitVec.ofNat 64 (4 * j) + 4#64) = true :=
        bne_iff_ne.mpr (bv64_ne_4mul_step (by omega) hds_le)
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne_t rfl ?_; v4_norm_args
      rw [show ((carry.zeroExtend 64 + (acc[i + j]'(by omega)).zeroExtend 64) + (ds[j]'hj_lt).zeroExtend 64 * d.zeroExtend 64) >>> 32 = hi32.zeroExtend 64 from hsh]
      have h4j : BitVec.ofNat 64 (4 * j) + 4#64 = BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add, show 4 * j + 4 = 4 * (j + 1) by omega]
      have hij1 : BitVec.ofNat 64 (i + j) + 1#64 = BitVec.ofNat 64 (i + (j + 1)) := by
        rw [bv64_ofNat_add1, show i + j + 1 = i + (j + 1) by omega]
      rw [h4j, hij1]
      refine wpBlockTerm_conseq (by sep_perm) (ih (j + 1) (by omega) (by omega) (acc.set (i + j) lo32) (by simp [hacc]) hi32 ?_)
      intro acc' carry' hacc' hval' hhi'
      refine hcont acc' carry' hacc' (mul_inner_val_combine hj_lt har.2 hval') ?_
      intro t ht1 ht2
      rw [hhi' t ht1 ht2, List.getElem_set_ne (by omega)]

/-- Branch 2 outer loop (`blk 17` → `blk 18` → `blk 19..25` → `blk 16` → `blk 17` | `blk 28`). -/
private theorem big_mul_digits_b2_outer_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr otherPtr : BitVec 64} {dq : Dfrac} {ds oldArr other : List (BitVec 32)} {oldSz : BitVec 64}
    (hptr_bnd : ptr.toNat + 168 ≤ 2 ^ 64)
    (hds_canon : BigCanon ds) (hds_pos : 1 ≤ ds.length) (hds_le : ds.length ≤ 40) (hold : oldArr.length = 40)
    (hds_pref : ∀ k (hk : k < ds.length), oldArr[k]'(by omega) = ds[k]'hk)
    (hother_canon : BigCanon other) (hother_le : other.length ≤ 40)
    (hprod_fit : bigVal ds * bigVal other < 2 ^ 1280)
    (hpost : ∀ acc : List (BitVec 32), acc.length = 40 → bigVal acc = bigVal ds * bigVal other →
      (|==> (ptsToUninit (ab 0) 160 ∗
        (Big32x40Own ptr (bigVal acc) ∗ ptsTo otherPtr dq (u32ListBytes other)))) ⊢
        post [.int .w64 ptr])
    (rem i0 k sz : Nat) (hrem : rem + i0 + k = other.length)
    (acc : List (BitVec 32)) (hacc : acc.length = 40) (hsz_le : sz ≤ 40)
    (hacc_canon : BigCanon (acc.take sz))
    (hacc_zero : ∀ t (_ht1 : sz ≤ t) (ht2 : t < 40), acc[t]'(by omega) = 0#32)
    (hacc_val : bigVal acc = bigVal (other.take (i0 + k)) * bigVal ds) :
    (ptsTo (ab 0) .full (u32ListBytes acc) ∗
     ptsTo ptr .full (u32ListBytes oldArr) ∗
     ptsToU64 (ptr + 0xa0#64) .full oldSz ∗
     ptsTo otherPtr dq (u32ListBytes other)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulDigits_l2 ab post tailPost onExit 17
      [.int .w64 ptr, .int .w64 (otherPtr + BitVec.ofNat 64 (4 * i0)),
       .int .w64 (BitVec.ofNat 64 (i0 + k)),
       .int .w64 (BitVec.ofNat 64 ds.length),
       .int .w64 (BitVec.ofNat 64 sz),
       .int .w64 (otherPtr + BitVec.ofNat 64 (4 * other.length)),
       .int .w64 (BitVec.ofNat 64 i0),
       .int .w64 (BitVec.ofNat 64 (4 * ds.length)),
       .int .w64 (BitVec.ofNat 64 (ds.length - 1)),
       .int .w64 (ab 0 - 4#64),
       .int .w64 (otherPtr + BitVec.ofNat 64 (4 * (i0 + k))),
       .int .w64 (BitVec.ofNat 64 k),
       .int .w64 (ab 0 - 4#64 + BitVec.ofNat 64 (4 * (i0 + k)))] := by
  induction rem generalizing i0 k sz acc with
  | zero =>
    have hik : i0 + k = other.length := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 17 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, val_asBool_bool]; rw [hik]; simp) rfl ?_; v4_norm_args
    have hval_full : bigVal acc = bigVal ds * bigVal other := by
      rw [hacc_val, hik, List.take_of_length_le (Nat.le_refl _), Nat.mul_comm]
    exact big_mul_digits_epilogue_wp hptr_bnd hold hacc hsz_le hacc_canon hacc_zero (hpost acc hacc hval_full)
  | succ rem' ih =>
    let i := i0 + k
    have hi_lt : i < other.length := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 17 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have hne : (otherPtr + BitVec.ofNat 64 (4 * i) == otherPtr + BitVec.ofNat 64 (4 * other.length)) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h
      have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * other.length) := bv64_add_left_cancel h
      have ht := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
      omega
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne rfl ?_; v4_norm_args
    -- blk 18: load other[i]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 18 _ _ rfl _ ?_
    v4_skip_pure
    have hoth_addr : otherPtr + BitVec.ofNat 64 (4 * i0) + (BitVec.ofNat 64 k <<< 2) =
        otherPtr + BitVec.ofNat 64 (4 * i) := by
      rw [bv64_ofNat_shl2, BitVec.add_assoc, bv64_ofNat_add]; congr 2; omega
    refine wpOps_conseq (by sep_perm) (wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ otherPtr dq (u32ListBytes other) (4 * i)
      (Arm64.leBytes32 (other[i]'hi_lt)) hoth_addr (by simp only [MemW.bytes, u32ListBytes_length]; omega)
      (readSlice_u32_limb hi_lt) ?_)
    rw [decodeLE_w32_leBytes32]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    by_cases hdi : other[i]'hi_lt = 0#32
    · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_iff_eq.mpr hdi) rfl ?_; v4_norm_args
      have hval_next : bigVal acc = bigVal (other.take (i0 + (k + 1))) * bigVal ds := by
        rw [show i0 + (k + 1) = i + 1 by omega, bigVal_take_succ other hi_lt, hdi, BitVec.toNat_zero,
            Nat.zero_mul, Nat.add_zero]
        exact hacc_val
      have ha_x3 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i0 + (k + 1)) := by
        rw [bv64_ofNat_add1, show i + 1 = i0 + (k + 1) by omega]
      have ha_x16 : otherPtr + BitVec.ofNat 64 (4 * i) + 4#64 = otherPtr + BitVec.ofNat 64 (4 * (i0 + (k + 1))) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add,
            show 4 * i + 4 = 4 * (i0 + (k + 1)) by omega]
      have ha_x17 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [bv64_ofNat_add1]
      have ha_x18 : ab 0 - 4#64 + BitVec.ofNat 64 (4 * i) + 4#64 = ab 0 - 4#64 + BitVec.ofNat 64 (4 * (i0 + (k + 1))) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add,
            show 4 * i + 4 = 4 * (i0 + (k + 1)) by omega]
      rw [ha_x3, ha_x16, ha_x17, ha_x18]
      exact wpBlockTerm_conseq (by sep_perm) (ih i0 (k + 1) sz (by omega) acc hacc hsz_le hacc_canon hacc_zero hval_next)
    · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_false_of_ne hdi) rfl ?_; v4_norm_args
      have hi_ds_le : i + ds.length ≤ 40 := by
        have hds_ne : ds ≠ [] := by intro h; simp [h] at hds_pos
        have hge_d := bigCanon_val_ge_pow hds_canon hds_ne
        have hdi_pos : 1 ≤ (other[i]'hi_lt).toNat := by
          have : (other[i]'hi_lt).toNat ≠ 0 := fun h => hdi (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        have hge_o : (other[i]'hi_lt).toNat * 2 ^ (32 * i) ≤ bigVal other := by
          have hsp : other = other.take i ++ other[i]'hi_lt :: other.drop (i + 1) := by
            conv => lhs; rw [← List.take_append_drop i other]
            congr 1; exact List.drop_eq_getElem_cons hi_lt
          have hval_sp : bigVal other = bigVal (other.take i) + 2 ^ (32 * i) * ((other[i]'hi_lt).toNat + 2 ^ 32 * bigVal (other.drop (i + 1))) := by
            conv => lhs; rw [hsp]
            rw [bigVal_append, List.length_take, Nat.min_eq_left (by omega), bigVal_cons]
          have : (other[i]'hi_lt).toNat * 2 ^ (32 * i) = 2 ^ (32 * i) * (other[i]'hi_lt).toNat := Nat.mul_comm _ _
          rw [hval_sp, this, Nat.mul_add (2 ^ (32 * i))]
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        have hge_p : 2 ^ (32 * (i + ds.length - 1)) ≤ bigVal ds * bigVal other := by
          have h1 : 1 * 2 ^ (32 * i) ≤ bigVal other := Nat.le_trans (Nat.mul_le_mul_right _ hdi_pos) hge_o
          rw [Nat.one_mul] at h1
          have h2 := Nat.mul_le_mul hge_d h1
          rw [← Nat.pow_add, show 32 * (ds.length - 1) + 32 * i = 32 * (i + ds.length - 1) by omega] at h2
          exact h2
        by_cases hle : i + ds.length ≤ 40
        · exact hle
        · have h1280 : 1280 ≤ 32 * (i + ds.length - 1) := by clear hprod_fit; omega
          exact absurd (Nat.le_trans (Nat.pow_le_pow_right (n := 2) Nat.zero_lt_two h1280) hge_p) (Nat.not_le.mpr hprod_fit)
      -- blk 19 -> blk 20
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 19 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      have hx18_eq : ab 0 - 4#64 + BitVec.ofNat 64 (4 * i) + 4#64 = ab 0 + BitVec.ofNat 64 (4 * i) :=
        bv64_sub4_add_add4 (ab 0) (BitVec.ofNat 64 (4 * i))
      have hx1_eq : BitVec.ofNat 64 i0 + (BitVec.ofNat 64 k + 1#64) = BitVec.ofNat 64 (i + 1) := by
        rw [bv64_ofNat_add1, bv64_ofNat_add, show i0 + (k + 1) = i + 1 by omega]
      have hx9_eq : (0#64 : BitVec 64) ||| BitVec.ofNat 64 i = BitVec.ofNat 64 i := BitVec.zero_or
      have hx16_eq : otherPtr + BitVec.ofNat 64 (4 * i) + 4#64 = otherPtr + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add,
            show 4 * i + 4 = 4 * (i + 1) by omega]
      rw [hx18_eq, hx1_eq, hx9_eq, hx16_eq, bv64_ofNat_add1]
      refine wpBlockTerm_conseq (by sep_perm)
        (big_mul_digits_b2_inner_wp (F := ptsTo otherPtr dq (u32ListBytes other) ∗ ptsToU64 (ptr + 0xa0#64) .full oldSz)
          (i := i) hds_le hold hds_pref hi_ds_le ds.length 0 (by omega) hds_pos acc hacc 0#32 ?_)
      intro accMid carry' hmid_len hmid_val hmid_hi_eq
      rw [BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero, List.drop_zero, Nat.add_zero] at hmid_val
      have hc_lt : (carry'.zeroExtend 64).toNat < 2 ^ 32 := bv32_zext64_toNat_lt carry'
      have hmid_val' : bigVal accMid + (carry'.zeroExtend 64).toNat * 2 ^ (32 * (i + ds.length)) =
          bigVal acc + (other[i]'hi_lt).toNat * bigVal ds * 2 ^ (32 * i) := by
        rw [bv32_zext64_toNat_eq]; exact hmid_val
      have hout := schoolbook_outer_step hother_canon hds_canon hi_lt hds_pos
        hacc hmid_len hsz_le hacc_canon hacc_zero hacc_val (by rw [Nat.mul_comm]; exact hprod_fit)
        hdi hmid_val' hmid_hi_eq hc_lt
      -- blk 22: check carry == 0
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 22 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      by_cases hc0 : carry'.zeroExtend 64 = 0#64
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_iff_eq.mpr hc0) rfl ?_; v4_norm_args
        have ⟨hv', hc', hz'⟩ := hout.2.2.1 hc0
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 25 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        have hx9_25 : BitVec.ofNat 64 i0 + (0#64 ||| BitVec.ofNat 64 ds.length) + BitVec.ofNat 64 (k + 1) - 1#64 =
            BitVec.ofNat 64 (i + ds.length) := by
          rw [BitVec.zero_or, bv64_ofNat_add]
          exact bv64_add_sub1 (by omega)
        rw [hx9_25, bv64_ult_ofNat_false hout.1 hout.2.1,
            BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, bv64_ofNat_shl2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact wpBlockTerm_conseq (by sep_perm)
          (ih (i + 1) 0 (i + ds.length) (by omega) accMid hmid_len hout.2.1 hc' hz' (by simpa [Nat.add_zero] using hv'))
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_false_of_ne hc0) rfl ?_; v4_norm_args
        have ⟨hlt40, hv', hc', hz'⟩ := hout.2.2.2 hc0
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 23 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        have hidx_eq : BitVec.ofNat 64 (ds.length - 1) + BitVec.ofNat 64 i0 + BitVec.ofNat 64 (k + 1) =
            BitVec.ofNat 64 (i + ds.length) := by
          rw [bv64_ofNat_add, bv64_ofNat_add]; congr 1; omega
        have hge40 : (0x28#64 : BitVec 64).ule (BitVec.ofNat 64 (i + ds.length)) = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, val_asBool_bool]; rw [hidx_eq, hge40]) rfl ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 24 _ _ rfl _ ?_
        v4_skip_pure
        have hcarry_addr : (ab 0 - 4#64 + ((BitVec.ofNat 64 ds.length + BitVec.ofNat 64 i0) <<< 2)) +
            (BitVec.ofNat 64 (k + 1) <<< 2) = ab 0 + BitVec.ofNat 64 (4 * (i + ds.length)) :=
          bv64_carry_addr (ab 0) (by omega)
        refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ (ab 0) (u32ListBytes accMid) (4 * (i + ds.length))
          hcarry_addr (by simp only [MemW.bytes, u32ListBytes_length, hmid_len]; omega) ?_
        v4_eval_simp
        rw [encodeLE_w32_int32, bv32_zext64_trunc32, writeSlice_u32_limb (by omega) carry']
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 25 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        have hx9_25 : BitVec.ofNat 64 i0 + (BitVec.ofNat 64 ds.length + 1#64) + BitVec.ofNat 64 (k + 1) - 1#64 =
            BitVec.ofNat 64 (i + ds.length + 1) := by
          rw [bv64_ofNat_add1, bv64_ofNat_add]
          exact bv64_add_sub1 (by omega)
        rw [hx9_25, bv64_ult_ofNat_false (by omega) (by omega),
            BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, bv64_ofNat_shl2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have htrunc_c : (carry'.zeroExtend 64).truncate 32 = carry' := bv32_zext64_trunc32 carry'
        simp only [htrunc_c] at hv' hc' hz'
        exact wpBlockTerm_conseq (by sep_perm)
          (ih (i + 1) 0 (i + ds.length + 1) (by omega) (accMid.set (i + ds.length) carry')
            (by simp [hmid_len]) (by omega) hc' hz' (by simpa [Nat.add_zero] using hv'))

private def bigMulDigitsV4Spec (ptr otherPtr : BitVec 64) (dq : Dfrac) (v : Nat)
    (other : List (BitVec 32)) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 otherPtr, .int .w64 (BitVec.ofNat 64 other.length)] ∧
      BigCanon other ∧ other.length ≤ 40 ∧
      otherPtr.toNat + 4 * other.length ≤ 2 ^ 64 ∧
      v * bigVal other < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v ∗
    ptsTo otherPtr dq (u32ListBytes other)
  post := fun _ rets =>
    ⌜rets = [.int .w64 ptr]⌝ ∗
    Big32x40Own ptr (v * bigVal other) ∗
    ptsTo otherPtr dq (u32ListBytes other)

private instance sepNoTpidr_big32x40Own (ptr : BitVec 64) (v : Nat) :
    SepNoTpidr (Big32x40Own ptr v) := by
  unfold Big32x40Own; infer_instance

private instance sepNoTpidr_bigMulDigitsV4_pre (ptr otherPtr : BitVec 64) (dq : Dfrac)
    (v : Nat) (other : List (BitVec 32)) (args : List Val) :
    SepNoTpidr ((bigMulDigitsV4Spec ptr otherPtr dq v other).pre args) := by
  unfold bigMulDigitsV4Spec; infer_instance

private instance sepNoTpidr_bigMulDigitsV4_post (ptr otherPtr : BitVec 64) (dq : Dfrac)
    (v : Nat) (other : List (BitVec 32)) (args rets : List Val) :
    SepNoTpidr ((bigMulDigitsV4Spec ptr otherPtr dq v other).post args rets) := by
  unfold bigMulDigitsV4Spec; infer_instance

/-- End-to-end `AbiCallOk` contract for `Big32x40::mul_digits`. -/
theorem big32x40_mul_digits_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hctx_code : Ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom pl)
    (ptr otherPtr : BitVec 64) (dq : Dfrac) (v : Nat) (other : List (BitVec 32)) :
    AbiCallOk onExit (pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id) Ctx
      (big32x40MulDigitsSpec ptr otherPtr dq v other) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hCodeLive : Ctx ⊢ CodeAtomLoaded
      (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom 0x260) pl :=
    Entails.trans hctx_code (codeAtomLoaded_prefix (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hVenLive : Ctx ⊢ AtomVeneersLoaded
      (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom 0x260) pl :=
    Entails.trans (Entails.trans (by sep_perm : Ctx ⊢ emp ∗ Ctx) (sepConj_elim_left _ _))
      (atomVeneersLoaded_of_noCallRelocs (by decide +kernel))
  have hLower := bigMulDigits_lower_l2 onExit pl Ctx envCtx hCodeLive hVenLive
    (by intro _ _ _ _ h; cases h) (by intro _ h; cases h)
  refine abiCallOk_of_v4_tpidr (cc := cc3_1) (stackNeed := 176)
    (v4Spec := bigMulDigitsV4Spec ptr otherPtr dq v other)
    (Nat.le_refl 176) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [big32x40MulDigitsSpec, bigMulDigitsV4Spec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hc, hl, hb, hf⟩ => ?_
    have hargs : readCallConvArgs cc3_1 rb = [Val.int .w64 ptr, Val.int .w64 otherPtr, Val.int .w64 (BitVec.ofNat 64 other.length)] := by
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _
      rw [hx0, hx1, hx2]
    refine Entails.trans (by sep_perm :
      Big32x40Own ptr v ∗ ptsTo otherPtr dq (u32ListBytes other) ⊢
      emp ∗ (Big32x40Own ptr v ∗ ptsTo otherPtr dq (u32ListBytes other))) ?_
    exact sepConj_mono (pure_intro ⟨hargs, hc, hl, hb, hf⟩) Entails.rfl
  · intro rb rb'
    dsimp only [big32x40MulDigitsSpec, bigMulDigitsV4Spec]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0 : rb'.x0 = ptr := by
      change [Val.int .w64 rb'.x0] = [Val.int .w64 ptr] at hret
      cases hret; rfl
    refine Entails.trans (by sep_perm :
      Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other) ⊢
      emp ∗ (Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other))) ?_
    exact sepConj_mono (pure_intro hx0) Entails.rfl
  · intro tp args ab
    dsimp only [bigMulDigitsV4Spec]
    refine Entails.trans (by sep_perm :
      (⌜args = [.int .w64 ptr, .int .w64 otherPtr, .int .w64 (BitVec.ofNat 64 other.length)] ∧
        BigCanon other ∧ other.length ≤ 40 ∧ otherPtr.toNat + 4 * other.length ≤ 2 ^ 64 ∧
        v * bigVal other < 2 ^ 1280⌝ ∗
        Big32x40Own ptr v ∗ ptsTo otherPtr dq (u32ListBytes other)) ∗
        allocaRes bigMulDigits_l2.allocas ab ⊢
      ⌜args = [.int .w64 ptr, .int .w64 otherPtr, .int .w64 (BitVec.ofNat 64 other.length)] ∧
        BigCanon other ∧ other.length ≤ 40 ∧ otherPtr.toNat + 4 * other.length ≤ 2 ^ 64 ∧
        v * bigVal other < 2 ^ 1280⌝ ∗
        (Big32x40Own ptr v ∗ ptsTo otherPtr dq (u32ListBytes other) ∗
         allocaRes bigMulDigits_l2.allocas ab)) ?_
    refine pure_sepConj_elim_left fun ⟨hargs, hother_canon, hother_le, hother_bnd, hprod_fit⟩ => ?_
    subst hargs
    unfold Big32x40Own
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hptr_bnd, hds_le40⟩ => ?_
    let ds := bigOfNat v
    have hds_le40' : ds.length ≤ 40 := hds_le40
    let oldArr := ds ++ List.replicate (40 - ds.length) 0#32
    have hold_len : oldArr.length = 40 := by simp [oldArr, List.length_append, List.length_replicate]; omega
    have hds_pref : ∀ k (hk : k < ds.length), oldArr[k]'(by omega) = ds[k]'hk := by
      intro k hk; simp [oldArr, List.getElem_append_left hk]
    have hprod_ds : bigVal ds * bigVal other < 2 ^ 1280 := by
      rw [show bigVal ds = v from bigVal_bigOfNat v]; exact hprod_fit
    -- Unfold wpFnTerm -> blk 0
    have halloc_eq : allocaRes bigMulDigits_l2.allocas ab =
        ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ emp :=
      allocaRes_singleton _ ab
    rw [halloc_eq]
    refine Entails.trans (by sep_perm :
      ptsTo ptr .full (u32ListBytes oldArr) ∗ ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ∗
        ptsTo otherPtr dq (u32ListBytes other) ∗ (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ emp) ⊢
      ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
        (ptsTo ptr .full (u32ListBytes oldArr) ∗ ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ∗
         ptsTo otherPtr dq (u32ListBytes other) ∗ ptsToUninit (ab 0) 160)) ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    unfold wpFnTerm
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
    refine wpOps_conseq (Entails.of_eq (by rw [ptsToUninit_160_split10 (ab 0)])) ?_
    -- Load ds.length from ptr + 0xa0
    v4_skip_pure
    refine wpOps_conseq (by unfold ptsToU64; sep_perm)
      (wpOps_cons_load_erased _ _ _ _ .w64 _ _ _ _ _ (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 ds.length)) rfl (by simp [Arm64.leBytes64]) ?_)
    rw [decodeLE_w64_leBytes64]
    -- 10 stores of 0#128 to ab 0 + 0, 16, 32, 48, 64, 80, 96, 112, 128, 144
    have ha0 : ab 0 + 0#64 = ab 0 := BitVec.add_zero _
    have ha1 : ab 0 + 0#64 + 0x10#64 = ab 0 + 0x10#64 := by rw [BitVec.add_zero]
    have ha3 : ab 0 + 0x20#64 + 0x10#64 = ab 0 + 0x30#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : ab 0 + 0x40#64 + 0x10#64 = ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have ha7 : ab 0 + 0x60#64 + 0x10#64 = ab 0 + 0x70#64 := by rw [BitVec.add_assoc]; rfl
    have ha9 : ab 0 + 0x80#64 + 0x10#64 = ab 0 + 0x90#64 := by rw [BitVec.add_assoc]; rfl
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0) ha0 ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x10#64) ha1 ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x20#64) rfl ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x30#64) ha3 ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x40#64) rfl ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x50#64) ha5 ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x60#64) rfl ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x70#64) ha7 ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x80#64) rfl ?_)
    v4_skip_pure
    refine wpOps_conseq (by sep_perm) (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 0x90#64) ha9 ?_)
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    -- Rejoin 10 zeroed 16B chunks into ptsTo (ab 0) .full (u32ListBytes acc0)
    let acc0 : List (BitVec 32) := List.replicate 40 0#32
    have hacc0_len : acc0.length = 40 := by simp [acc0]
    have hacc0_b : (u32ListBytes acc0).length = 160 := by rw [u32ListBytes_length, hacc0_len]
    have hz_join :
        ptsTo (ab 0) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x10#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x20#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x30#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x40#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x50#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x60#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x70#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x80#64) .full (Arm64.leBytes128 0#128) ∗
        ptsTo (ab 0 + 0x90#64) .full (Arm64.leBytes128 0#128) ⊢
        ptsTo (ab 0) .full (u32ListBytes acc0) := by
      rw [ptsTo_160_split10 (ab 0) (u32ListBytes acc0) hacc0_b]
      have h0 := u32ListBytes_replicate40_zero_take16 0 (by omega)
      have h1 := u32ListBytes_replicate40_zero_take16 1 (by omega)
      have h2 := u32ListBytes_replicate40_zero_take16 2 (by omega)
      have h3 := u32ListBytes_replicate40_zero_take16 3 (by omega)
      have h4 := u32ListBytes_replicate40_zero_take16 4 (by omega)
      have h5 := u32ListBytes_replicate40_zero_take16 5 (by omega)
      have h6 := u32ListBytes_replicate40_zero_take16 6 (by omega)
      have h7 := u32ListBytes_replicate40_zero_take16 7 (by omega)
      have h8 := u32ListBytes_replicate40_zero_take16 8 (by omega)
      have h9 := u32ListBytes_replicate40_zero_drop144
      simp only [Nat.mul_zero, List.drop_zero] at h0
      dsimp only [acc0]; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
      exact Entails.rfl
    have hpost_wrap : ∀ acc : List (BitVec 32), acc.length = 40 → bigVal acc = bigVal ds * bigVal other →
        (|==> (ptsToUninit (ab 0) 160 ∗
          (Big32x40Own ptr (bigVal acc) ∗ ptsTo otherPtr dq (u32ListBytes other)))) ⊢
        |==> (allocaRes bigMulDigits_l2.allocas ab ∗
          (⌜[Val.int .w64 ptr] = [Val.int .w64 ptr]⌝ ∗
           Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other))) := by
      intro acc _ hv
      rw [hv, show bigVal ds = v from bigVal_bigOfNat v, halloc_eq]
      refine bupd_mono ?_
      refine Entails.trans (by sep_perm :
        ptsToUninit (ab 0) 160 ∗ (Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other)) ⊢
        (emp ∗ ptsToUninit (ab 0) 160 ∗ emp) ∗
          (emp ∗ Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other))) ?_
      exact sepConj_mono (sepConj_mono (pure_intro hab_bnd) Entails.rfl)
        (sepConj_mono (pure_intro rfl) Entails.rfl)
    have hacc0_zero : ∀ t (_ht1 : 0 ≤ t) (ht2 : t < 40), acc0[t]'(by simp [acc0]; omega) = 0#32 := by
      intro t _ ht2; exact List.getElem_replicate ..
    have hacc0_val : bigVal acc0 = 0 := bigVal_replicate_zero 40
    by_cases hcmp : other.length ≤ ds.length
    · -- Branch 2: ds.length ≥ other.length -> blk 13
      have hge_t : (BitVec.ofNat 64 other.length).ule (BitVec.ofNat 64 ds.length) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hcmp
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hge_t rfl ?_; v4_norm_args
      -- blk 13 -> blk 14
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 13 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      have hlt41 : (0x29#64 : BitVec 64).ule (BitVec.ofNat 64 ds.length) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hlt41 rfl ?_; v4_norm_args
      -- blk 14: check ds.length == 0
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 14 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      by_cases hds0 : ds.length = 0
      · have hoth0 : other.length = 0 := by omega
        have hv0 : v = 0 := by
          have : ds = [] := List.eq_nil_of_length_eq_zero hds0
          rw [← bigVal_bigOfNat v, show bigOfNat v = ds from rfl, this, bigVal_nil]
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, val_asBool_bool]; rw [hds0]; rfl) rfl ?_; v4_norm_args
        -- blk 26 -> blk 28
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 26 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, val_asBool_bool]; rw [hoth0, show otherPtr + (0#64 <<< 2) = otherPtr by bv_omega]; simp) rfl ?_; v4_norm_args
        refine wpBlockTerm_conseq (Entails.trans (by sep_perm) (sepConj_mono hz_join (Entails.rfl : _ ⊢ _))) ?_
        exact wpBlockTerm_conseq (by unfold ptsToU64; sep_perm)
          (big_mul_digits_epilogue_wp (oldSz := BitVec.ofNat 64 ds.length) (F := ptsTo otherPtr dq (u32ListBytes other))
            hptr_bnd hold_len hacc0_len (by omega) bigCanon_nil hacc0_zero
            (hpost_wrap acc0 hacc0_len (by rw [hacc0_val, show bigVal ds = v from bigVal_bigOfNat v, hv0, Nat.zero_mul])))
      · have hds_pos : 1 ≤ ds.length := by omega
        have hne0 : (BitVec.ofNat 64 ds.length == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at ht
          rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne0 rfl ?_; v4_norm_args
        -- blk 15 -> blk 16 -> blk 17
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 15 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        rw [bv64_ofNat_shl2, bv64_ofNat_shl2,
            BitVec.zero_or, BitVec.zero_or, BitVec.add_zero,
            bv64_sub4_add_0,
            show BitVec.ofNat 64 ds.length - 1#64 = BitVec.ofNat 64 (ds.length - 1) by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_sub (by omega) (by omega)]]
        refine wpBlockTerm_conseq (Entails.trans (by sep_perm) (sepConj_mono hz_join (Entails.rfl : _ ⊢ _))) ?_
        have houter := big_mul_digits_b2_outer_wp (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := ab)
          (post := fun rets => |==> (allocaRes bigMulDigits_l2.allocas ab ∗
            (⌜rets = [Val.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other))))
          (tailPost := fun rets => |==> (allocaRes bigMulDigits_l2.allocas ab ∗
            (⌜rets = [Val.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other))))
          (onExit := fun out _ => onExit out)
          (oldSz := BitVec.ofNat 64 ds.length) (ds := ds)
          hptr_bnd (bigCanon_bigOfNat v) hds_pos hds_le40' hold_len hds_pref
          hother_canon hother_le hprod_ds hpost_wrap other.length 0 0 0 (by omega) acc0 hacc0_len (by omega)
          bigCanon_nil hacc0_zero (by simp [hacc0_val, bigVal_nil])
        rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at houter
        unfold ptsToU64 at houter
        exact wpBlockTerm_conseq (by sep_perm) houter
    · -- Branch 1: ds.length < other.length -> blk 1
      have hlt_len : ds.length < other.length := by omega
      have hother_pos : 1 ≤ other.length := by omega
      have hge_f : (BitVec.ofNat 64 other.length).ule (BitVec.ofNat 64 ds.length) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hge_f rfl ?_; v4_norm_args
      -- blk 1 -> blk 2 -> blk 3 -> blk 4
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      have hlt41 : (0x29#64 : BitVec 64).ule (BitVec.ofNat 64 ds.length) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hlt41 rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      rw [bv64_ofNat_shl2, bv64_ofNat_shl2,
          BitVec.zero_or, BitVec.zero_or, BitVec.add_zero,
          bv64_sub4_add_0,
          show BitVec.ofNat 64 other.length - 1#64 = BitVec.ofNat 64 (other.length - 1) by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_sub (by omega) (by omega)]]
      refine wpBlockTerm_conseq (Entails.trans (by sep_perm) (sepConj_mono hz_join (Entails.rfl : _ ⊢ _))) ?_
      have houter := big_mul_digits_b1_outer_wp (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := ab)
        (post := fun rets => |==> (allocaRes bigMulDigits_l2.allocas ab ∗
          (⌜rets = [Val.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other))))
        (tailPost := fun rets => |==> (allocaRes bigMulDigits_l2.allocas ab ∗
          (⌜rets = [Val.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * bigVal other) ∗ ptsTo otherPtr dq (u32ListBytes other))))
        (onExit := fun out _ => onExit out)
        (oldSz := BitVec.ofNat 64 ds.length) (ds := ds)
        hptr_bnd (bigCanon_bigOfNat v) hds_le40' hold_len hds_pref
        hother_canon hother_pos hother_le hprod_ds hpost_wrap ds.length 0 0 0 (by omega) acc0 hacc0_len (by omega)
        bigCanon_nil hacc0_zero (by simp [hacc0_val, bigVal_nil])
      rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at houter
      unfold ptsToU64 at houter
      exact wpBlockTerm_conseq (by sep_perm) houter

end VerifiedLibraries.RustStd

end
