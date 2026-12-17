/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonModel
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4

/-!
# V4 `dragon::format_shortest` Pure Helpers, Stack Layout, & Tail / `round_up` WP
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonLoops`)

Internal proof module (privately imported by `Flt2DecDragon*`): pure limb arithmetic,
1408-byte V4 `alloca 0` layout, V4 callee environment & call wrappers (`Big32x40::mul_pow2`,
`dragon::mul_pow10`, `memset`), and V4 WP proofs for the finish & `round_up` tail (`Blk131..Blk144`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust VerifiedLibraries.RustStd.FloatV4

/-! ## 1. Pure BitVec, `Big32x40`, & `round_up` Lemmas -/

theorem dragon_add_step_v4 (a b : BitVec 32) (c : BitVec 64)
    (hc : c = 0#64 ∨ c = 1#64) :
    let cIn : Bool := decide (1 ≤ (c.truncate 32 &&& 0x1#32).toNat)
    let lo : BitVec 32 := evalAdc .w32 b a cIn
    let cout : BitVec 64 := (if !evalAdcCarry .w32 b a cIn then 0#32 else 1#32).zeroExtend 64
    (cout = 0#64 ∨ cout = 1#64) ∧
    lo.toNat + cout.toNat * 2 ^ 32 = a.toNat + b.toNat + c.toNat := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  rcases hc with rfl | rfl
  · have hc0 : decide (1 ≤ ((0#64 : BitVec 64).truncate 32 &&& 0x1#32).toNat) = false := by decide
    simp only [hc0, evalAdc, evalAdcCarry, Bool.false_eq_true, ↓reduceIte, W.bits,
      BitVec.add_zero]
    by_cases hov : 2 ^ 32 ≤ b.toNat + a.toNat + 0
    · simp only [decide_eq_true hov, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inr rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · simp only [decide_eq_false hov, Bool.not_false, ↓reduceIte]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  · have hc1 : decide (1 ≤ ((1#64 : BitVec 64).truncate 32 &&& 0x1#32).toNat) = true := by decide
    simp only [hc1, evalAdc, evalAdcCarry, ↓reduceIte, W.bits]
    by_cases hov : 2 ^ 32 ≤ b.toNat + a.toNat + 1
    · simp only [decide_eq_true hov, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inr rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · simp only [decide_eq_false hov, Bool.not_false, ↓reduceIte]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega

theorem dragon_sub_step_v4 (a b : BitVec 32) (nb : BitVec 64)
    (hnb : nb = 0#64 ∨ nb = 1#64) :
    let cIn : Bool := decide (1 ≤ (nb.truncate 32 &&& 0x1#32).toNat)
    let lo : BitVec 32 := evalAdc .w32 a (~~~b) cIn
    let nbOut : BitVec 64 := (if !evalAdcCarry .w32 a (~~~b) cIn then 0#32 else 1#32).zeroExtend 64
    (nbOut = 0#64 ∨ nbOut = 1#64) ∧
    lo.toNat + b.toNat + (1 - nb.toNat) = a.toNat + (1 - nbOut.toNat) * 2 ^ 32 := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hnot : (~~~b).toNat = 2 ^ 32 - 1 - b.toNat := by bv_omega
  rcases hnb with rfl | rfl
  · have hc0 : decide (1 ≤ ((0#64 : BitVec 64).truncate 32 &&& 0x1#32).toNat) = false := by decide
    simp only [hc0, evalAdc, evalAdcCarry, Bool.false_eq_true, ↓reduceIte, W.bits,
      BitVec.add_zero]
    by_cases hov : 2 ^ 32 ≤ a.toNat + (~~~b).toNat + 0
    · simp only [decide_eq_true hov, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inr rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · simp only [decide_eq_false hov, Bool.not_false, ↓reduceIte]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  · have hc1 : decide (1 ≤ ((1#64 : BitVec 64).truncate 32 &&& 0x1#32).toNat) = true := by decide
    simp only [hc1, evalAdc, evalAdcCarry, ↓reduceIte, W.bits]
    by_cases hov : 2 ^ 32 ≤ a.toNat + (~~~b).toNat + 1
    · simp only [decide_eq_true hov, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inr rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · simp only [decide_eq_false hov, Bool.not_false, ↓reduceIte]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega

theorem dragon_mul10_step_v4 (limb : BitVec 32) (carry : BitVec 64)
    (hc : carry.toNat < 2 ^ 32) :
    let prod : BitVec 64 := carry + limb.zeroExtend 64 * 0xa#64
    (prod >>> 32).toNat < 2 ^ 32 ∧
    (prod.truncate 32).toNat + (prod >>> 32).toNat * 2 ^ 32 = limb.toNat * 10 + carry.toNat := by
  have hl : limb.toNat < 2 ^ 32 := limb.isLt
  have hlt : carry.toNat + limb.toNat * 10 < 2 ^ 64 := by omega
  have hprod : (carry + limb.zeroExtend 64 * 0xa#64).toNat = carry.toNat + limb.toNat * 10 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have h1 : limb.toNat % 2 ^ 64 = limb.toNat := Nat.mod_eq_of_lt (by omega)
    have h2 : 10 % 2 ^ 64 = 10 := by decide
    rw [h1, h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlo : ((carry + limb.zeroExtend 64 * 0xa#64).truncate 32).toNat =
      (carry.toNat + limb.toNat * 10) % 2 ^ 32 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hprod]
  have hhi : ((carry + limb.zeroExtend 64 * 0xa#64) >>> 32).toNat =
      (carry.toNat + limb.toNat * 10) / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, hprod, Nat.shiftRight_eq_div_pow]
  simp only [hlo, hhi]
  omega

theorem dragon_sub_finish {arr' : List (BitVec 32)} {mSz lhsVal rhsVal : Nat}
    {nb' : BitVec 64}
    (harr' : arr'.length = 40) (hmSz : mSz ≤ 40)
    (hnb : nb' = 0#64 ∨ nb' = 1#64) (hle : rhsVal ≤ lhsVal)
    (hval : bigVal (arr'.take mSz) + rhsVal = lhsVal + (1 - nb'.toNat) * 2 ^ (32 * mSz)) :
    nb' = 1#64 ∧ bigVal (arr'.take mSz) = lhsVal - rhsVal := by
  have hlt : bigVal (arr'.take mSz) < 2 ^ (32 * mSz) := by
    have h := bigVal_lt_pow (arr'.take mSz)
    rwa [List.length_take, Nat.min_eq_left (by omega)] at h
  rcases hnb with rfl | rfl
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, Nat.one_mul] at hval
    omega
  · refine ⟨rfl, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.sub_self,
      Nat.zero_mul, Nat.add_zero] at hval
    omega

theorem dragon_add_finish {arr' : List (BitVec 32)} {mSz lhsVal rhsVal : Nat}
    {carry' : BitVec 64}
    (harr' : arr'.length = 40) (hmSz : mSz ≤ 40)
    (_hc : carry' = 0#64 ∨ carry' = 1#64)
    (hval : bigVal (arr'.take mSz) + carry'.toNat * 2 ^ (32 * mSz) = lhsVal + rhsVal)
    (hfit : lhsVal + rhsVal < 2 ^ 1280) :
    (carry' = 0#64 → bigVal (arr'.take mSz) = lhsVal + rhsVal) ∧
    (carry' = 1#64 → mSz < 40 ∧
      bigVal ((arr'.set mSz 1#32).take (mSz + 1)) = lhsVal + rhsVal) := by
  constructor
  · intro hc0
    rw [hc0, BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero] at hval
    exact hval
  · intro hc1
    rw [hc1] at hval
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.one_mul] at hval
    have hm_lt : mSz < 40 := by
      by_cases h40 : mSz = 40
      · subst h40; rw [show 32 * 40 = 1280 from rfl] at hval; omega
      · omega
    refine ⟨hm_lt, ?_⟩
    have htk : (arr'.set mSz 1#32).take (mSz + 1) = arr'.take mSz ++ [1#32] := by
      rw [List.take_succ_eq_append_getElem (by simp [harr']; omega)]
      simp only [List.getElem_set_self]
      congr 1
      apply List.ext_getElem
      · simp [List.length_take, harr']
      · intro j hj1 hj2
        simp only [List.getElem_take]
        simp only [List.length_take, List.length_set, harr'] at hj1
        rw [List.getElem_set_ne (by omega)]
    rw [htk, bigVal_append, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
        List.length_take, Nat.min_eq_left (by omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32), Nat.mul_one]
    exact hval

theorem dragon_mul10_raw_finish {arr' : List (BitVec 32)} {sz v : Nat} {carry' : BitVec 64}
    (harr' : arr'.length = 40) (hsz : sz ≤ 40)
    (hc_lt : carry'.toNat < 2 ^ 32)
    (hval : bigVal (arr'.take sz) + carry'.toNat * 2 ^ (32 * sz) = v * 10)
    (hfit : v * 10 < 2 ^ 1280) :
    (carry' = 0#64 → bigVal (arr'.take sz) = v * 10) ∧
    (carry' ≠ 0#64 → sz < 40 ∧
      bigVal ((arr'.set sz (carry'.truncate 32)).take (sz + 1)) = v * 10) := by
  constructor
  · intro hc0
    rw [hc0, BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero] at hval
    exact hval
  · intro hne
    have hc_pos : 0 < carry'.toNat := by
      by_cases h0 : carry'.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hne
      · omega
    have hsz_lt : sz < 40 := by
      by_cases h40 : sz = 40
      · subst h40
        have h1 : 1 * 2 ^ 1280 ≤ carry'.toNat * 2 ^ 1280 := Nat.mul_le_mul_right _ hc_pos
        rw [show 32 * 40 = 1280 from rfl] at hval; omega
      · omega
    refine ⟨hsz_lt, ?_⟩
    have htk : (arr'.set sz (carry'.truncate 32)).take (sz + 1) =
        arr'.take sz ++ [carry'.truncate 32] := by
      rw [List.take_succ_eq_append_getElem (by simp [harr']; omega)]
      simp only [List.getElem_set_self]
      congr 1
      apply List.ext_getElem
      · simp [List.length_take, harr']
      · intro j hj1 hj2
        simp only [List.getElem_take]
        simp only [List.length_take, List.length_set, harr'] at hj1
        rw [List.getElem_set_ne (by omega)]
    rw [htk, bigVal_append, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
        List.length_take, Nat.min_eq_left (by omega)]
    have hct : (carry'.truncate 32).toNat = carry'.toNat := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc_lt]
    rw [hct, Nat.mul_comm (2 ^ (32 * sz))]
    exact hval

theorem bv64_4_succ_sub4 (idx : Nat) (h : idx < 40) :
    BitVec.ofNat 64 (4 * (idx + 1)) - 0x4#64 = BitVec.ofNat 64 (4 * idx) := by
  rw [show (0x4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      bv64_ofNat_sub (by omega) (by omega)]
  congr 1

theorem bv64_addr_plus_sub4 (base : BitVec 64) (off idx : Nat) (h : idx < 40) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * (idx + 1)) + 0xfffffffffffffffc#64 =
      base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * idx) := by
  have hm4 : (0xfffffffffffffffc#64 : BitVec 64) = 0#64 - 0x4#64 := rfl
  rw [BitVec.add_assoc, BitVec.add_assoc, hm4,
      show BitVec.ofNat 64 (4 * (idx + 1)) + (0#64 - 0x4#64) =
           BitVec.ofNat 64 (4 * (idx + 1)) - 0x4#64 by bv_omega,
      bv64_4_succ_sub4 idx h, ← BitVec.add_assoc]

theorem bv64_addr_m4_shift (base : BitVec 64) (off idx : Nat) (h : 4 ≤ off) :
    base + BitVec.ofNat 64 (off - 4) + BitVec.ofNat 64 (4 * (idx + 1)) =
      base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * idx) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, bv64_ofNat_add, bv64_ofNat_add]
  congr 2; omega

theorem bv64_max_ofNat {a b : Nat} (ha : a ≤ 40) (hb : b ≤ 40) :
    (if decide (BitVec.ofNat 64 b < BitVec.ofNat 64 a) then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (max a b) := by
  have ha64 : (BitVec.ofNat 64 a).toNat = a := by simp [BitVec.toNat_ofNat]; omega
  have hb64 : (BitVec.ofNat 64 b).toNat = b := by simp [BitVec.toNat_ofNat]; omega
  by_cases h : b < a
  · have hlt : (BitVec.ofNat 64 b < BitVec.ofNat 64 a) := by
      rw [BitVec.lt_def, ha64, hb64]; exact h
    simp [hlt, Nat.max_eq_left (by omega : b ≤ a)]
  · have hlt : ¬ (BitVec.ofNat 64 b < BitVec.ofNat 64 a) := by
      rw [BitVec.lt_def, ha64, hb64]; omega
    simp [hlt, Nat.max_eq_right (by omega : a ≤ b)]

theorem bv64_max_ofNat_ugt {a b : Nat} (ha : a ≤ 40) (hb : b ≤ 40) :
    (if decide ((BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 a).toNat) then BitVec.ofNat 64 a
     else BitVec.ofNat 64 b) = BitVec.ofNat 64 (max a b) := by
  have ha64 : (BitVec.ofNat 64 a).toNat = a := by simp [BitVec.toNat_ofNat]; omega
  have hb64 : (BitVec.ofNat 64 b).toNat = b := by simp [BitVec.toNat_ofNat]; omega
  rw [ha64, hb64]
  by_cases h : b < a
  · simp [h, Nat.max_eq_left (by omega : b ≤ a)]
  · simp [h, Nat.max_eq_right (by omega : a ≤ b)]

theorem getElem_bigArr_zero {limbs : List (BitVec 32)} {sz j : Nat}
    (hlen : limbs.length = sz) (hj1 : sz ≤ j) (hj2 : j < 40) :
    (limbs ++ List.replicate (40 - sz) 0#32)[j]'(by simp [hlen]; omega) = 0#32 := by
  rw [List.getElem_append_right (by omega), List.getElem_replicate]

theorem bigVal_take_eq_of_zero_hi {arr : List (BitVec 32)} {sz m : Nat}
    (harr : arr.length = 40) (hsz : sz ≤ m) (hm : m ≤ 40)
    (hzero : ∀ j, sz ≤ j → (hj : j < 40) → arr[j]'(by omega) = 0#32) :
    bigVal (arr.take m) = bigVal (arr.take sz) := by
  have hsplit : arr.take m = arr.take sz ++ List.replicate (m - sz) 0#32 := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_append, List.length_replicate, harr]; omega
    · intro j hj1 hj2
      rw [List.getElem_take]
      by_cases hlt : j < sz
      · rw [List.getElem_append_left (by simp [List.length_take, harr]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [List.length_take, harr]; omega), List.getElem_replicate]
        exact hzero j (by omega) (by simp [List.length_take, harr] at hj1; omega)
  rw [hsplit, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero]

theorem bigVal_lt_of_msb_lt {xs ys : List (BitVec 32)} {k : Nat}
    (hxs : xs.length = 40) (hys : ys.length = 40) (hk : k < 40)
    (heq_hi : ∀ j, k < j → (hj : j < 40) → xs[j]'(by omega) = ys[j]'(by omega))
    (hlt : (xs[k]'(by omega)).toNat < (ys[k]'(by omega)).toNat) :
    bigVal xs < bigVal ys := by
  have hsplit : ∀ (l : List (BitVec 32)) (hl : l.length = 40),
      bigVal l = bigVal (l.take k) + (l[k]'(by omega)).toNat * 2 ^ (32 * k) +
                 2 ^ (32 * (k + 1)) * bigVal (l.drop (k + 1)) := by
    intro l hl
    have h1 : l = l.take (k + 1) ++ l.drop (k + 1) := (List.take_append_drop (k + 1) l).symm
    have h2 : l.take (k + 1) = l.take k ++ [l[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    conv => lhs; rw [h1, h2]
    rw [bigVal_append, bigVal_append, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
        List.length_append, List.length_take, List.length_singleton,
        Nat.min_eq_left (by omega), Nat.mul_comm (2 ^ (32 * k))]
  have hdrop : xs.drop (k + 1) = ys.drop (k + 1) := by
    apply List.ext_getElem
    · simp [List.length_drop, hxs, hys]
    · intro j hj1 hj2
      simp only [List.getElem_drop]
      exact heq_hi (k + 1 + j) (by omega) (by simp [List.length_drop, hxs] at hj1; omega)
  have hlt_lo : bigVal (xs.take k) < 2 ^ (32 * k) := by
    have h := bigVal_lt_pow (xs.take k)
    rwa [List.length_take, Nat.min_eq_left (by omega)] at h
  rw [hsplit xs hxs, hsplit ys hys, hdrop]
  have hstep : (xs[k]'(by omega)).toNat * 2 ^ (32 * k) + 2 ^ (32 * k) ≤
      (ys[k]'(by omega)).toNat * 2 ^ (32 * k) := by
    have h1 : (xs[k]'(by omega)).toNat + 1 ≤ (ys[k]'(by omega)).toNat := by omega
    have h2 := Nat.mul_le_mul_right (2 ^ (32 * k)) h1
    rwa [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem leBytes128_pair_word128 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.take 16) 0) ++
    Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.drop 16) 0) = bs := by
  have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.take 16) (off := 0) (by simp [hlen])
  have h2 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hlen])
  have ht1 : List.take 16 (List.drop 0 (List.take 16 bs)) = bs.take 16 := by
    rw [List.drop_zero, List.take_take, Nat.min_self]
  have ht2 : List.take 16 (List.drop 0 (List.drop 16 bs)) = bs.drop 16 := by
    rw [List.drop_zero, List.take_of_length_le (by simp [hlen])]
  rw [h1, h2, ht1, ht2, List.take_append_drop]

theorem dragonRoundUp_all_nines (ds : List (BitVec 8)) (k : Int)
    (hall : ∀ j (hj : j < ds.length), ds[j]'hj = 0x39#8) :
    dragonRoundUp ds k = (0x31#8 :: List.replicate ds.length 0x30#8, k + 1) := by
  have haux : ∀ (rs : List (BitVec 8)), (∀ j (hj : j < rs.length), rs[j]'hj = 0x39#8) →
      dragonRoundUpAux rs = none := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro h
      have hd : d = 0x39#8 := h 0 (by simp)
      simp only [dragonRoundUpAux, hd, beq_self_eq_true, ↓reduceIte]
      rw [ih (fun j hj => h (j + 1) (by simp; omega))]; rfl
  have hrev : dragonRoundUpAux ds.reverse = none := by
    apply haux
    intro j hj
    rw [List.getElem_reverse]
    exact hall _ (by simp at hj; omega)
  simp only [dragonRoundUp, hrev]

theorem dragonRoundUp_at_non_nine (ds : List (BitVec 8)) (k : Int) (idx : Nat)
    (hidx : idx < ds.length) (hne : ds[idx]'hidx ≠ 0x39#8)
    (hhi : ∀ j, idx < j → (hj : j < ds.length) → ds[j]'hj = 0x39#8) :
    dragonRoundUp ds k =
      (ds.take idx ++ [ds[idx]'hidx + 1#8] ++ List.replicate (ds.length - idx - 1) 0x30#8, k) := by
  have hsplit : ds = ds.take idx ++ [ds[idx]'hidx] ++ List.replicate (ds.length - idx - 1) 0x39#8 := by
    apply List.ext_getElem
    · simp [List.length_take]; omega
    · intro j hj1 hj2
      by_cases h1 : j < idx
      · rw [List.getElem_append_left (by simp [List.length_take]; omega),
            List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
      · by_cases h2 : j = idx
        · subst j
          rw [List.getElem_append_left (by simp [List.length_take]; omega),
              List.getElem_append_right (by simp [List.length_take]; omega)]
          simp [List.length_take, Nat.min_eq_left (by omega : idx ≤ ds.length)]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_replicate]
          exact hhi j (by omega) hj1
  have haux_rep : ∀ (n : Nat) (d : BitVec 8) (pref : List (BitVec 8)), d ≠ 0x39#8 →
      dragonRoundUpAux (List.replicate n 0x39#8 ++ d :: pref) =
        some (List.replicate n 0x30#8 ++ (d + 1#8) :: pref) := by
    intro n d pref hd
    induction n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, dragonRoundUpAux,
                 beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
    | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, dragonRoundUpAux,
                 beq_self_eq_true, ↓reduceIte, ih, Option.map_some]
  have hrev_eq : ds.reverse =
      List.replicate (ds.length - idx - 1) 0x39#8 ++ ds[idx]'hidx :: (ds.take idx).reverse := by
    conv => lhs; rw [hsplit]
    simp [List.reverse_append, List.reverse_replicate]
  unfold dragonRoundUp
  rw [hrev_eq, haux_rep (ds.length - idx - 1) (ds[idx]'hidx) (ds.take idx).reverse hne]
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

/-! ## 2. `Big32x40` Ownership & 1408-Byte Stack Frame Layout (`ab 0`) -/

theorem dragon_raw_open_eq {ptr : BitVec 64} {limbs : List (BitVec 32)} {sz : Nat}
    (hlen : limbs.length = sz) (hsz : sz ≤ 40) :
    ptsTo ptr .full (u32ListBytes (limbs ++ List.replicate (40 - sz) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 sz) =
    ptsTo ptr .full (bigBufBytes (limbs ++ List.replicate (40 - sz) 0#32) (BitVec.ofNat 64 sz)) := by
  unfold bigBufBytes ptsToU64
  have harr : (limbs ++ List.replicate (40 - sz) 0#32).length = 40 := by
    simp [List.length_append, List.length_replicate, hlen]; omega
  have h1 := ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := u32ListBytes (limbs ++ List.replicate (40 - sz) 0#32))
    (bs2 := Arm64.leBytes64 (BitVec.ofNat 64 sz))
    (by rw [u32ListBytes_length, harr]; simp [Arm64.leBytes64])
  rw [u32ListBytes_length, harr] at h1
  have h160 : BitVec.ofNat 64 (4 * 40) = 0xa0#64 := rfl
  rw [h160] at h1
  exact h1.symm

theorem dragon_rw_to_raw {ptr : BitVec 64} {arr : List (BitVec 32)} {sz : Nat}
    (hptr_bnd : ptr.toNat + 168 ≤ 2 ^ 64) (harr : arr.length = 40) (hsz : sz ≤ 40)
    (hzero : ∀ j, sz ≤ j → (hj : j < 40) → arr[j]'(by omega) = 0#32) :
    ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 sz)) ⊢
      Big32x40RawOwn ptr (bigVal (arr.take sz)) sz := by
  have htk_len : (arr.take sz).length = sz := by simp [List.length_take, harr]; omega
  have hsplit : arr = arr.take sz ++ List.replicate (40 - sz) 0#32 := by
    have h := arr_eq_append_replicate_zero (limbs := arr.take sz) harr
      (by rw [htk_len]) (fun j hj1 hj2 => hzero j (by omega) hj2)
    rwa [htk_len] at h
  conv => lhs; rw [hsplit, ← dragon_raw_open_eq htk_len hsz]
  unfold Big32x40RawOwn
  refine Entails.trans ?_
    (sepExists_intro (Φ := fun ls : List (BitVec 32) =>
      ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ ls.length = sz ∧ sz ≤ 40 ∧ bigVal ls = bigVal (arr.take sz)⌝ ∗
      ptsTo ptr .full (u32ListBytes (ls ++ List.replicate (40 - sz) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 sz)) (arr.take sz))
  have hp : ptr.toNat + 168 ≤ 2 ^ 64 ∧ (arr.take sz).length = sz ∧ sz ≤ 40 ∧
      bigVal (arr.take sz) = bigVal (arr.take sz) := ⟨hptr_bnd, htk_len, hsz, rfl⟩
  have hstep := sepConj_mono (pure_intro (P := emp) hp)
    (Entails.rfl (P := ptsTo ptr .full (u32ListBytes (arr.take sz ++ List.replicate (40 - sz) 0#32)) ∗
                       ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 sz)))
  exact Entails.trans (by sep_perm) hstep

theorem dragon_raw_to_uninit {ptr : BitVec 64} {v sz : Nat} :
    Big32x40RawOwn ptr v sz ⊢ |==> ptsToUninit ptr 168 := by
  unfold Big32x40RawOwn
  apply sepExists_elim; intro limbs
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hsz, _⟩
  rw [dragon_raw_open_eq hlen hsz]
  have hblen : (bigBufBytes (limbs ++ List.replicate (40 - sz) 0#32) (BitVec.ofNat 64 sz)).length = 168 := by
    unfold bigBufBytes; rw [List.length_append, u32ListBytes_length, List.length_append,
      List.length_replicate, hlen]; simp [Arm64.leBytes64]; omega
  simpa [hblen] using ptsTo_uninit_of_full ptr (bigBufBytes (limbs ++ List.replicate (40 - sz) 0#32) (BitVec.ofNat 64 sz))

theorem dragon_own_to_uninit {ptr : BitVec 64} {v : Nat} :
    Big32x40Own ptr v ⊢ |==> ptsToUninit ptr 168 :=
  Entails.trans big32x40Own_to_raw dragon_raw_to_uninit

theorem dragon_own_drop_pure {ptr : BitVec 64} {v : Nat} :
    Big32x40Own ptr v ⊢
      ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length) := by
  unfold Big32x40Own
  exact sepConj_elim_right _ _

theorem dragon_own_to_ptsTo {ptr : BitVec 64} {v : Nat} :
    Big32x40Own ptr v ⊢
      ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length ≤ 40⌝ ∗
      ptsTo ptr .full (bigBufBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)
        (BitVec.ofNat 64 (bigOfNat v).length)) := by
  unfold Big32x40Own
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hlen⟩
  rw [dragon_raw_open_eq rfl hlen]
  have hp : ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length ≤ 40 := ⟨hbnd, hlen⟩
  exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)

theorem dragon_ptsTo_bigBuf_to_own {ptr : BitVec 64} {v : Nat}
    (hbnd : ptr.toNat + 168 ≤ 2 ^ 64) (hlen : (bigOfNat v).length ≤ 40) :
    ptsTo ptr .full (bigBufBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)
      (BitVec.ofNat 64 (bigOfNat v).length)) ⊢ Big32x40Own ptr v := by
  rw [← dragon_raw_open_eq rfl hlen]
  unfold Big32x40Own
  have hp : ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length ≤ 40 := ⟨hbnd, hlen⟩
  exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)

theorem dragon_ptsTo_to_own {ptr : BitVec 64} {arr : List (BitVec 32)} {val : Nat}
    (hptr_bnd : ptr.toNat + 168 ≤ 2 ^ 64) (harr : arr.length = 40)
    (hlen_le : (bigOfNat val).length ≤ 40)
    (htake : arr.take (bigOfNat val).length = bigOfNat val)
    (hzero : ∀ j, (bigOfNat val).length ≤ j → (hj : j < 40) → arr[j]'(by omega) = 0#32) :
    ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 (bigOfNat val).length)) ⊢ Big32x40Own ptr val := by
  have hsplit : arr = bigOfNat val ++ List.replicate (40 - (bigOfNat val).length) 0#32 :=
    arr_eq_append_replicate_zero (limbs := bigOfNat val) harr htake hzero
  rw [hsplit]
  exact dragon_ptsTo_bigBuf_to_own hptr_bnd hlen_le

theorem bigOfNat_pos_bounds {v : Nat} (hv : 0 < v) :
    1 ≤ (bigOfNat v).length ∧ 2 ^ (32 * ((bigOfNat v).length - 1)) ≤ v := by
  have hne : bigOfNat v ≠ [] := by
    intro h0
    have := bigVal_bigOfNat v
    rw [h0, bigVal_nil] at this; omega
  have hlen1 : 1 ≤ (bigOfNat v).length := by
    cases h : bigOfNat v with
    | nil => exact absurd h hne
    | cons _ _ => simp
  have hge := bigCanon_val_ge_pow (bigCanon_bigOfNat v) hne
  rw [bigVal_bigOfNat] at hge
  exact ⟨hlen1, hge⟩

theorem dragon_slot_bnd {base : BitVec 64} {off sz : Nat}
    (hbnd : base.toNat + 1408 ≤ 2 ^ 64) (h : off + sz ≤ 1408) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; have := (base + BitVec.ofNat 64 off).isLt; omega
  · have hb := base.isLt
    have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hoff : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
      rw [hoff, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Split the `1408`-byte `ab 0` stack frame into 14 disjoint sub-regions:
    - `+0` (`8` B): saved `k`
    - `+8` (`8` B): saved `sret`
    - `+16` (`168` B): `scaled_value`
    - `+184` (`168` B): `scaled_margin_low`
    - `+352` (`168` B): `scaled_margin_high`
    - `+520` (`168` B): `scale`
    - `+688` (`168` B): `scale2`, `+856` (`8` B pad)
    - `+864` (`168` B): `scale4`, `+1032` (`8` B pad)
    - `+1040` (`168` B): `scale8`, `+1208` (`8` B pad)
    - `+1216` (`168` B): `upper`, `+1384` (`24` B pad) -/
theorem dragon_alloca_split (base : BitVec 64) (hbnd : base.toNat + 1408 ≤ 2 ^ 64) :
    ptsToUninit base 1408 ⊢
      ptsToUninit base 8 ∗
      ptsToUninit (base + 8#64) 8 ∗
      ptsToUninit (base + 16#64) 168 ∗
      ptsToUninit (base + 184#64) 168 ∗
      ptsToUninit (base + 352#64) 168 ∗
      ptsToUninit (base + 520#64) 168 ∗
      ptsToUninit (base + 688#64) 168 ∗
      ptsToUninit (base + 856#64) 8 ∗
      ptsToUninit (base + 864#64) 168 ∗
      ptsToUninit (base + 1032#64) 8 ∗
      ptsToUninit (base + 1040#64) 168 ∗
      ptsToUninit (base + 1208#64) 8 ∗
      ptsToUninit (base + 1216#64) 168 ∗
      ptsToUninit (base + 1384#64) 24 := by
  have sp : ∀ (p : BitVec 64) (a b : Nat), p.toNat + (a + b) ≤ 2 ^ 64 →
      ptsToUninit p (a + b) ⊢ ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b :=
    fun p a b h => Entails.of_eq (ptsToUninit_add (addr := p) (m := a) (n := b) (by omega))
  have h0 := sp base 8 1400 (by omega)
  have h1 := sp (base + 8#64) 8 1392 (by bv_omega)
  have h2 := sp (base + 16#64) 168 1224 (by bv_omega)
  have h3 := sp (base + 184#64) 168 1056 (by bv_omega)
  have h4 := sp (base + 352#64) 168 888 (by bv_omega)
  have h5 := sp (base + 520#64) 168 720 (by bv_omega)
  have h6 := sp (base + 688#64) 168 552 (by bv_omega)
  have h7 := sp (base + 856#64) 8 544 (by bv_omega)
  have h8 := sp (base + 864#64) 168 376 (by bv_omega)
  have h9 := sp (base + 1032#64) 8 368 (by bv_omega)
  have h10 := sp (base + 1040#64) 168 200 (by bv_omega)
  have h11 := sp (base + 1208#64) 8 192 (by bv_omega)
  have h12 := sp (base + 1216#64) 168 24 (by bv_omega)
  have a1 : base + 8#64 + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : base + 16#64 + 168#64 = base + 184#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : base + 184#64 + 168#64 = base + 352#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : base + 352#64 + 168#64 = base + 520#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : base + 520#64 + 168#64 = base + 688#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : base + 688#64 + 168#64 = base + 856#64 := by rw [BitVec.add_assoc]; rfl
  have a7 : base + 856#64 + 8#64 = base + 864#64 := by rw [BitVec.add_assoc]; rfl
  have a8 : base + 864#64 + 168#64 = base + 1032#64 := by rw [BitVec.add_assoc]; rfl
  have a9 : base + 1032#64 + 8#64 = base + 1040#64 := by rw [BitVec.add_assoc]; rfl
  have a10 : base + 1040#64 + 168#64 = base + 1208#64 := by rw [BitVec.add_assoc]; rfl
  have a11 : base + 1208#64 + 8#64 = base + 1216#64 := by rw [BitVec.add_assoc]; rfl
  have a12 : base + 1216#64 + 168#64 = base + 1384#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1] at h1; rw [a2] at h2; rw [a3] at h3; rw [a4] at h4; rw [a5] at h5; rw [a6] at h6
  rw [a7] at h7; rw [a8] at h8; rw [a9] at h9; rw [a10] at h10; rw [a11] at h11; rw [a12] at h12
  refine Entails.trans h0 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h1 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h2 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h3 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h4 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h5 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h6 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h7 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h8 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h9 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h10 (sepConj_mono Entails.rfl ?_)
  refine Entails.trans h11 (sepConj_mono Entails.rfl h12)

theorem dragon_alloca_reclaim (base : BitVec 64) (hbnd : base.toNat + 1408 ≤ 2 ^ 64) :
    ptsToUninit base 8 ∗
    ptsToUninit (base + 8#64) 8 ∗
    ptsToUninit (base + 16#64) 168 ∗
    ptsToUninit (base + 184#64) 168 ∗
    ptsToUninit (base + 352#64) 168 ∗
    ptsToUninit (base + 520#64) 168 ∗
    ptsToUninit (base + 688#64) 168 ∗
    ptsToUninit (base + 856#64) 8 ∗
    ptsToUninit (base + 864#64) 168 ∗
    ptsToUninit (base + 1032#64) 8 ∗
    ptsToUninit (base + 1040#64) 168 ∗
    ptsToUninit (base + 1208#64) 8 ∗
    ptsToUninit (base + 1216#64) 168 ∗
    ptsToUninit (base + 1384#64) 24 ⊢
      ptsToUninit base 1408 := by
  have jn : ∀ (p : BitVec 64) (a b : Nat), p.toNat + (a + b) ≤ 2 ^ 64 →
      ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ⊢ ptsToUninit p (a + b) :=
    fun p a b h => Entails.of_eq (ptsToUninit_add (addr := p) (m := a) (n := b) (by omega)).symm
  have h12 := jn (base + 1216#64) 168 24 (by bv_omega)
  have h11 := jn (base + 1208#64) 8 192 (by bv_omega)
  have h10 := jn (base + 1040#64) 168 200 (by bv_omega)
  have h9 := jn (base + 1032#64) 8 368 (by bv_omega)
  have h8 := jn (base + 864#64) 168 376 (by bv_omega)
  have h7 := jn (base + 856#64) 8 544 (by bv_omega)
  have h6 := jn (base + 688#64) 168 552 (by bv_omega)
  have h5 := jn (base + 520#64) 168 720 (by bv_omega)
  have h4 := jn (base + 352#64) 168 888 (by bv_omega)
  have h3 := jn (base + 184#64) 168 1056 (by bv_omega)
  have h2 := jn (base + 16#64) 168 1224 (by bv_omega)
  have h1 := jn (base + 8#64) 8 1392 (by bv_omega)
  have h0 := jn base 8 1400 (by omega)
  have a1 : base + 8#64 + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : base + 16#64 + 168#64 = base + 184#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : base + 184#64 + 168#64 = base + 352#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : base + 352#64 + 168#64 = base + 520#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : base + 520#64 + 168#64 = base + 688#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : base + 688#64 + 168#64 = base + 856#64 := by rw [BitVec.add_assoc]; rfl
  have a7 : base + 856#64 + 8#64 = base + 864#64 := by rw [BitVec.add_assoc]; rfl
  have a8 : base + 864#64 + 168#64 = base + 1032#64 := by rw [BitVec.add_assoc]; rfl
  have a9 : base + 1032#64 + 8#64 = base + 1040#64 := by rw [BitVec.add_assoc]; rfl
  have a10 : base + 1040#64 + 168#64 = base + 1208#64 := by rw [BitVec.add_assoc]; rfl
  have a11 : base + 1208#64 + 8#64 = base + 1216#64 := by rw [BitVec.add_assoc]; rfl
  have a12 : base + 1216#64 + 168#64 = base + 1384#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1] at h1; rw [a2] at h2; rw [a3] at h3; rw [a4] at h4; rw [a5] at h5; rw [a6] at h6
  rw [a7] at h7; rw [a8] at h8; rw [a9] at h9; rw [a10] at h10; rw [a11] at h11; rw [a12] at h12
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h12)))))))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h11))))))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl h10)))))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h9))))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h8)))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl h7))))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h6)))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h5))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl h4)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h3))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h2)) ?_
  refine Entails.trans (sepConj_mono Entails.rfl h1) h0

theorem dragon_big_split6 {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = 168) (hbnd : ptr.toNat + 168 ≤ 2 ^ 64) :
    ptsTo ptr .full bs =
      ptsTo ptr .full (bs.take 32) ∗
      ptsTo (ptr + 32#64) .full ((bs.drop 32).take 32) ∗
      ptsTo (ptr + 64#64) .full ((bs.drop 64).take 32) ∗
      ptsTo (ptr + 96#64) .full ((bs.drop 96).take 32) ∗
      ptsTo (ptr + 128#64) .full ((bs.drop 128).take 32) ∗
      ptsTo (ptr + 160#64) .full (bs.drop 160) := by
  have sp : ∀ (p : BitVec 64) (l : List (BitVec 8)) (n : Nat), n ≤ l.length → p.toNat + l.length ≤ 2 ^ 64 →
      ptsTo p .full l = ptsTo p .full (l.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) .full (l.drop n) := by
    intro p l n hn hp
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := l.take n) (bs2 := l.drop n)
      (by simp [List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at h
    exact h
  have h1 := sp ptr bs 32 (by omega) (by omega)
  have h2 := sp (ptr + 32#64) (bs.drop 32) 32 (by simp [hlen]) (by simp [hlen]; bv_omega)
  have h3 := sp (ptr + 64#64) (bs.drop 64) 32 (by simp [hlen]) (by simp [hlen]; bv_omega)
  have h4 := sp (ptr + 96#64) (bs.drop 96) 32 (by simp [hlen]) (by simp [hlen]; bv_omega)
  have h5 := sp (ptr + 128#64) (bs.drop 128) 32 (by simp [hlen]) (by simp [hlen]; bv_omega)
  simp only [List.drop_drop] at h2 h3 h4 h5
  have a2 : ptr + 32#64 + 32#64 = ptr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : ptr + 64#64 + 32#64 = ptr + 96#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : ptr + 96#64 + 32#64 = ptr + 128#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : ptr + 128#64 + 32#64 = ptr + 160#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2] at h2; rw [a3] at h3; rw [a4] at h4; rw [a5] at h5
  rw [h1, h2, h3, h4, h5]

theorem dragon_split_uninit168_6 (dst : BitVec 64) (hbnd : dst.toNat + 168 ≤ 2 ^ 64) :
    ptsToUninit dst 168 ⊢
      ptsToUninit dst 32 ∗
      ptsToUninit (dst + 32#64) 32 ∗
      ptsToUninit (dst + 64#64) 32 ∗
      ptsToUninit (dst + 96#64) 32 ∗
      ptsToUninit (dst + 128#64) 32 ∗
      ptsToUninit (dst + 160#64) 8 := by
  have sp : ∀ (p : BitVec 64) (a b : Nat), p.toNat + (a + b) ≤ 2 ^ 64 →
      ptsToUninit p (a + b) ⊢ ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b :=
    fun p a b h => Entails.of_eq (ptsToUninit_add (addr := p) (m := a) (n := b) (by omega))
  have h1 := sp dst 32 136 (by omega)
  have h2 := sp (dst + 32#64) 32 104 (by bv_omega)
  have h3 := sp (dst + 64#64) 32 72 (by bv_omega)
  have h4 := sp (dst + 96#64) 32 40 (by bv_omega)
  have h5 := sp (dst + 128#64) 32 8 (by bv_omega)
  have a2 : dst + 32#64 + 32#64 = dst + 64#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : dst + 64#64 + 32#64 = dst + 96#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : dst + 96#64 + 32#64 = dst + 128#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : dst + 128#64 + 32#64 = dst + 160#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2] at h2; rw [a3] at h3; rw [a4] at h4; rw [a5] at h5
  exact Entails.trans h1 (sepConj_mono Entails.rfl
    (Entails.trans h2 (sepConj_mono Entails.rfl
      (Entails.trans h3 (sepConj_mono Entails.rfl
        (Entails.trans h4 (sepConj_mono Entails.rfl h5)))))))

theorem dragon_split_uninit32_2 (p : BitVec 64) :
    ptsToUninit p 32 ⊢ ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 :=
  Entails.of_eq (ptsToUninit_add (addr := p) (m := 16) (n := 16) (by omega))

theorem dragon_join_ptsTo16_2 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo p .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.take 16) 0)) ∗
    ptsTo (p + 16#64) .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.drop 16) 0)) ⊢
      ptsTo p .full bs := by
  have h1len : (Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.take 16) 0)).length = 16 := by
    simp [Arm64.leBytes128]
  have h2len : (Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.drop 16) 0)).length = 16 := by
    simp [Arm64.leBytes128]
  have ha := ptsTo_append (addr := p) (dq := .full)
    (bs1 := Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.take 16) 0))
    (bs2 := Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.drop 16) 0))
    (by omega)
  rw [h1len, leBytes128_pair_word128 hlen] at ha
  exact Entails.of_eq ha.symm

@[expose] def dragonPads (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 856#64) 8 ∗
  ptsToUninit (base + 1032#64) 8 ∗
  ptsToUninit (base + 1208#64) 8 ∗
  ptsToUninit (base + 1384#64) 24

@[expose] def dragonExitCtx (base sretPtr decodedPtr : BitVec 64) (dq : Dfrac)
    (mant minus plus : BitVec 64) (exp : BitVec 16) (inclusive : Bool) : SepProp :=
  ptsToU64 (base + 8#64) .full sretPtr ∗
  ptsToUninit sretPtr 18 ∗
  DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
  dragonPads base

@[expose] def dragonSlotsUninit (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 16#64) 168 ∗
  ptsToUninit (base + 184#64) 168 ∗
  ptsToUninit (base + 352#64) 168 ∗
  ptsToUninit (base + 520#64) 168 ∗
  ptsToUninit (base + 688#64) 168 ∗
  ptsToUninit (base + 864#64) 168 ∗
  ptsToUninit (base + 1040#64) 168 ∗
  ptsToUninit (base + 1216#64) 168

@[expose] def dragonOther6SlotsUninit (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 184#64) 168 ∗
  ptsToUninit (base + 352#64) 168 ∗
  ptsToUninit (base + 688#64) 168 ∗
  ptsToUninit (base + 864#64) 168 ∗
  ptsToUninit (base + 1040#64) 168 ∗
  ptsToUninit (base + 1216#64) 168

theorem dragon_slots_uninit_of_raw_own {base : BitVec 64} {sv svSz sc : Nat} {Prest : SepProp}
    (hrest : Prest ⊢ |==> dragonOther6SlotsUninit base) :
    Big32x40RawOwn (base + 16#64) sv svSz ∗ Big32x40Own (base + 520#64) sc ∗ Prest ⊢ |==>
      dragonSlotsUninit base := by
  have h1 : Big32x40RawOwn (base + 16#64) sv svSz ∗ Big32x40Own (base + 520#64) sc ∗ Prest ⊢ |==>
      (ptsToUninit (base + 16#64) 168 ∗ ptsToUninit (base + 520#64) 168 ∗ dragonOther6SlotsUninit base) :=
    Entails.trans (sepConj_mono dragon_raw_to_uninit
      (Entails.trans (sepConj_mono dragon_own_to_uninit hrest) (bupd_sepConj _ _))) (bupd_sepConj _ _)
  refine Entails.trans h1 (bupd_mono ?_)
  unfold dragonSlotsUninit dragonOther6SlotsUninit
  sep_perm

@[expose] def dragonScalesOwn (base : BitVec 64) (sc : Nat) : SepProp :=
  Big32x40Own (base + 520#64) sc ∗
  Big32x40Own (base + 688#64) (2 * sc) ∗
  Big32x40Own (base + 864#64) (4 * sc) ∗
  Big32x40Own (base + 1040#64) (8 * sc)

theorem dragon_other6_of_loop_slots {base : BitVec 64} {sml smlSz smh smhSz sc : Nat}
    {upBs : List (BitVec 8)} (hup : upBs.length = 168) :
    Big32x40RawOwn (base + 184#64) sml smlSz ∗
    Big32x40RawOwn (base + 352#64) smh smhSz ∗
    Big32x40Own (base + 688#64) (2 * sc) ∗
    Big32x40Own (base + 864#64) (4 * sc) ∗
    Big32x40Own (base + 1040#64) (8 * sc) ∗
    ptsTo (base + 1216#64) .full upBs ⊢ |==> dragonOther6SlotsUninit base := by
  have hup_u : ptsTo (base + 1216#64) .full upBs ⊢ |==> ptsToUninit (base + 1216#64) 168 := by
    simpa [hup] using ptsTo_uninit_of_full (base + 1216#64) upBs
  have h1 := Entails.trans (sepConj_mono (dragon_own_to_uninit (ptr := base + 1040#64) (v := 8 * sc)) hup_u) (bupd_sepConj _ _)
  have h2 := Entails.trans (sepConj_mono (dragon_own_to_uninit (ptr := base + 864#64) (v := 4 * sc)) h1) (bupd_sepConj _ _)
  have h3 := Entails.trans (sepConj_mono (dragon_own_to_uninit (ptr := base + 688#64) (v := 2 * sc)) h2) (bupd_sepConj _ _)
  have h4 := Entails.trans (sepConj_mono (dragon_raw_to_uninit (ptr := base + 352#64) (v := smh) (sz := smhSz)) h3) (bupd_sepConj _ _)
  have h5 := Entails.trans (sepConj_mono (dragon_raw_to_uninit (ptr := base + 184#64) (v := sml) (sz := smlSz)) h4) (bupd_sepConj _ _)
  refine Entails.trans h5 (bupd_mono ?_)
  unfold dragonOther6SlotsUninit; sep_perm

/-! ## 3. V4 Call Environment, Stepping Wrappers, & Memory Helpers -/

@[expose] def dragonMulPow2V4Spec (ptr : BitVec 64) (v n : Nat) : V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre args :=
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧
      n < 1280 ∧ (0 < v ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v
  post _ rets :=
    ⌜rets = [.int .w64 ptr]⌝ ∗
    Big32x40Own ptr (v * 2 ^ n)

@[expose] def dragonMulPow2RawV4Spec (ptr : BitVec 64) (v sz n : Nat) : V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre args :=
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧
      n < 1280 ∧ sz + n / 32 ≤ 40 ∧ (0 < sz ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280⌝ ∗
    Big32x40RawOwn ptr v sz
  post _ rets :=
    ⌜rets = [.int .w64 ptr]⌝ ∗
    ∃ₛ sz' : Nat, ⌜sz' ≤ 40⌝ ∗ Big32x40RawOwn ptr (v * 2 ^ n) sz'

@[expose] def dragonMulPow10V4Spec (ptr : BitVec 64) (v n : Nat) : V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre args :=
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧
      n < 512 ∧ (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v
  post _ rets :=
    ⌜rets = [.int .w64 ptr]⌝ ∗
    Big32x40Own ptr (v * 10 ^ n)

@[expose] def dragonMemsetV4Spec (dst byteVal lenBv : BitVec 64) (oldBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre args :=
    ⌜args = [.int .w64 dst, .int .w64 byteVal, .int .w64 lenBv] ∧
      oldBs.length = lenBv.toNat ∧ dst.toNat + lenBv.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo dst .full oldBs
  post _ rets :=
    ⌜rets = [.int .w64 dst]⌝ ∗
    ptsTo dst .full (List.replicate lenBv.toNat (byteVal.truncate 8))

@[expose] def dragonEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = ccId_gpr 2 1 ∧
      ((∃ ptr v n, spec = dragonMulPow2V4Spec ptr v n) ∨
       (∃ ptr v sz n, spec = dragonMulPow2RawV4Spec ptr v sz n))) ∨
    (sym = 1 ∧ ccId = ccId_gpr 2 1 ∧
      ∃ ptr v n, spec = dragonMulPow10V4Spec ptr v n) ∨
    (sym = 2 ∧ ccId = ccId_gpr 3 1 ∧
      ∃ dst byteVal lenBv oldBs, spec = dragonMemsetV4Spec dst byteVal lenBv oldBs)
  callsInd := fun _ _ _ => False

@[expose] def dragonPost (ab : AllocaId → BitVec 64)
    (sretPtr decodedPtr bufPtr : BitVec 64) (dq : Dfrac)
    (mant minus plus : BitVec 64) (exp : BitVec 16) (inclusive : Bool) (bufLen : Nat) :
    List Val → SepProp := fun rets =>
  |==> (allocaRes dragon_l2.allocas ab ∗
    ⌜rets = []⌝ ∗
    DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
    (∃ₛ digits : List (BitVec 8), ∃ₛ k : BitVec 16,
      ⌜dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (digits, k) ∧
        digits.length ≤ bufLen⌝ ∗
      ptsToU64 sretPtr .full bufPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 digits.length) ∗
      ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 k) ∗
      ptsTo bufPtr .full digits ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length)))

@[expose] def dragonWp (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (sretPtr decodedPtr bufPtr : BitVec 64) (dq : Dfrac)
    (mant minus plus : BitVec 64) (exp : BitVec 16) (inclusive : Bool) (bufLen : Nat)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } dragon_l2 ab
    (dragonPost ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
    (dragonPost ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
    (fun out _ => onExit out) blkId args

theorem dragonWp_conseq {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {blkId : BlockId} {args : List Val} {P Q : SepProp}
    (hPQ : P ⊢ Q)
    (hQ : Q ⊢ dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen blkId args) :
    P ⊢ dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen blkId args :=
  Entails.trans hPQ hQ

theorem dragonWp_step {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {blkId : BlockId} {args env0 : List Val} {blk : V4Block} {P : SepProp}
    (hBlk : dragon_l2.blocks[blkId]? = some blk)
    (hRev : args.reverse = env0 := by rfl)
    (hBody : P ⊢ wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab
      (fun out _ => onExit out) blk.ops env0 fun env' =>
        wpTerm arm64V4Arch .erased dragonEnvCtx blkId
          (dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
          (dragonPost ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
          (dragonPost ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
          blk.term env') :
    P ⊢ dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen blkId args := by
  unfold dragonWp
  rw [← hRev] at hBody
  exact wpBlockTerm_step_erased _ _ _ _ _ _ _ blkId args blk hBlk P hBody

/-- Reduce SSA environment lookups and `List.reverse` in the goal without touching `dragon_l2`. -/
syntax "d_env" : tactic
macro_rules
  | `(tactic| d_env) => `(tactic|
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        envGetList, envGet, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, argAt,
        Val.asInt, Val.as64, Val.asBool, Val.as128, Val.ty, Val.encodeLE, W.bits,
        ↓reduceDIte, ↓reduceIte])

/-- Step a single `Op.pure` and immediately reduce `evalCorePureOp` on the concrete `env`. -/
syntax "d_pure" : tactic
macro_rules
  | `(tactic| d_pure) => `(tactic|
      (apply wpOps_cons_pure_erased;
       simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
         envGetList, envGet, List.map_cons, List.map_nil,
         List.getD_cons_zero, List.getD_cons_succ, argAt,
         evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred, evalAdc, evalAdcCarry,
         Val.asInt, Val.as64, Val.asBool, Val.as128, Val.ty, W.bits,
         ↓reduceDIte, ↓reduceIte]))

theorem wpOps_exists_left {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp} {α : Type} {Φ : α → SepProp}
    (h : ∀ x, Φ x ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k) :
    (∃ₛ x, Φ x) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  sepExists_elim h

theorem wpOps_pure_left {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp} {p : Prop} {P : SepProp}
    (h : p → P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k) :
    (⌜p⌝ ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  pure_sepConj_elim_left h

theorem dragonWp_exists_left {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {blkId : BlockId} {args : List Val} {α : Type} {Φ : α → SepProp}
    (h : ∀ x, Φ x ⊢ dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen blkId args) :
    (∃ₛ x, Φ x) ⊢ dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen blkId args :=
  sepExists_elim h

theorem dragonWp_pure_left {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {blkId : BlockId} {args : List Val} {p : Prop} {P : SepProp}
    (h : p → P ⊢ dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen blkId args) :
    (⌜p⌝ ∗ P) ⊢ dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen blkId args :=
  pure_sepConj_elim_left h

theorem wp_dragon_mulPow2 {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {v n : Nat} {R : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)])
    (hn : n < 1280) (hpos : 0 < v ∨ n = 0) (hlt : v * 2 ^ n < 2 ^ 1280)
    (hRest : (Big32x40Own ptr (v * 2 ^ n) ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit rest (.int .w64 ptr :: env) k) :
    (Big32x40Own ptr v ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
        (Op.call 0 (ccId_gpr 2 1) argVars :: rest) env k := by
  have hCall : dragonEnvCtx.calls 0 (ccId_gpr 2 1) (dragonMulPow2V4Spec ptr v n) :=
    Or.inl ⟨rfl, rfl, Or.inl ⟨ptr, v, n, rfl⟩⟩
  refine wpOps_conseq ?_ (wpOps_cons_call_erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
    0 (ccId_gpr 2 1) argVars rest env k (dragonMulPow2V4Spec ptr v n) R hCall ?_)
  · dsimp only [dragonMulPow2V4Spec]; rw [hArgs]
    have hp : ([Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)] =
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)]) ∧
        n < 1280 ∧ (0 < v ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280 := ⟨rfl, hn, hpos, hlt⟩
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
        (by sep_perm))
  · intro rets
    dsimp only [dragonMulPow2V4Spec]
    refine wpOps_conseq (Q := ⌜rets = [.int .w64 ptr]⌝ ∗ (Big32x40Own ptr (v * 2 ^ n) ∗ R))
      (by sep_perm) (wpOps_pure_left fun hret => ?_)
    rw [hret]; exact hRest

theorem wp_dragon_mulPow2_raw {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {v sz n : Nat} {R : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)])
    (hn : n < 1280) (hsz : sz + n / 32 ≤ 40) (hpos : 0 < sz ∨ n = 0) (hlt : v * 2 ^ n < 2 ^ 1280)
    (hRest : ∀ sz' : Nat, sz' ≤ 40 →
      (Big32x40RawOwn ptr (v * 2 ^ n) sz' ∗ R) ⊢
        wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit rest (.int .w64 ptr :: env) k) :
    (Big32x40RawOwn ptr v sz ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
        (Op.call 0 (ccId_gpr 2 1) argVars :: rest) env k := by
  have hCall : dragonEnvCtx.calls 0 (ccId_gpr 2 1) (dragonMulPow2RawV4Spec ptr v sz n) :=
    Or.inl ⟨rfl, rfl, Or.inr ⟨ptr, v, sz, n, rfl⟩⟩
  refine wpOps_conseq ?_ (wpOps_cons_call_erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
    0 (ccId_gpr 2 1) argVars rest env k (dragonMulPow2RawV4Spec ptr v sz n) R hCall ?_)
  · dsimp only [dragonMulPow2RawV4Spec]; rw [hArgs]
    have hp : ([Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)] =
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)]) ∧
        n < 1280 ∧ sz + n / 32 ≤ 40 ∧ (0 < sz ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280 :=
      ⟨rfl, hn, hsz, hpos, hlt⟩
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
        (by sep_perm))
  · intro rets
    dsimp only [dragonMulPow2RawV4Spec]
    refine wpOps_conseq (Q := ⌜rets = [.int .w64 ptr]⌝ ∗
        ((∃ₛ sz' : Nat, ⌜sz' ≤ 40⌝ ∗ Big32x40RawOwn ptr (v * 2 ^ n) sz') ∗ R))
      (by sep_perm) (wpOps_pure_left fun hret => ?_)
    rw [hret]
    refine wpOps_conseq (Entails.of_eq (sepExists_sepConj_left _ _))
      (wpOps_exists_left fun sz' => ?_)
    refine wpOps_conseq (Q := ⌜sz' ≤ 40⌝ ∗ (Big32x40RawOwn ptr (v * 2 ^ n) sz' ∗ R))
      (by sep_perm) (wpOps_pure_left fun hsz' => hRest sz' hsz')

theorem wp_dragon_mulPow10 {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {v n : Nat} {R : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)])
    (hn : n < 512) (hpos : 0 < v ∨ n = 0) (hlt : v * 10 ^ n < 2 ^ 1280)
    (hRest : (Big32x40Own ptr (v * 10 ^ n) ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit rest (.int .w64 ptr :: env) k) :
    (Big32x40Own ptr v ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
        (Op.call 1 (ccId_gpr 2 1) argVars :: rest) env k := by
  have hCall : dragonEnvCtx.calls 1 (ccId_gpr 2 1) (dragonMulPow10V4Spec ptr v n) :=
    Or.inr (Or.inl ⟨rfl, rfl, ptr, v, n, rfl⟩)
  refine wpOps_conseq ?_ (wpOps_cons_call_erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
    1 (ccId_gpr 2 1) argVars rest env k (dragonMulPow10V4Spec ptr v n) R hCall ?_)
  · dsimp only [dragonMulPow10V4Spec]; rw [hArgs]
    have hp : ([Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)] =
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)]) ∧
        n < 512 ∧ (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280 := ⟨rfl, hn, hpos, hlt⟩
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
        (by sep_perm))
  · intro rets
    dsimp only [dragonMulPow10V4Spec]
    refine wpOps_conseq (Q := ⌜rets = [.int .w64 ptr]⌝ ∗ (Big32x40Own ptr (v * 10 ^ n) ∗ R))
      (by sep_perm) (wpOps_pure_left fun hret => ?_)
    rw [hret]; exact hRest

theorem wp_dragon_memset {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst byteVal lenBv : BitVec 64} {oldBs : List (BitVec 8)} {R : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 byteVal, .int .w64 lenBv])
    (hlen : oldBs.length = lenBv.toNat) (hbnd : dst.toNat + lenBv.toNat ≤ 2 ^ 64)
    (hRest : (ptsTo dst .full (List.replicate lenBv.toNat (byteVal.truncate 8)) ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit rest (.int .w64 dst :: env) k) :
    (ptsTo dst .full oldBs ∗ R) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
        (Op.call 2 (ccId_gpr 3 1) argVars :: rest) env k := by
  have hCall : dragonEnvCtx.calls 2 (ccId_gpr 3 1) (dragonMemsetV4Spec dst byteVal lenBv oldBs) :=
    Or.inr (Or.inr ⟨rfl, rfl, dst, byteVal, lenBv, oldBs, rfl⟩)
  refine wpOps_conseq ?_ (wpOps_cons_call_erased dragonEnvCtx { tlsBase := 0#64 } ab onExit
    2 (ccId_gpr 3 1) argVars rest env k (dragonMemsetV4Spec dst byteVal lenBv oldBs) R hCall ?_)
  · dsimp only [dragonMemsetV4Spec]; rw [hArgs]
    have hp : ([Val.int .w64 dst, Val.int .w64 byteVal, Val.int .w64 lenBv] =
        [Val.int .w64 dst, Val.int .w64 byteVal, Val.int .w64 lenBv]) ∧
        oldBs.length = lenBv.toNat ∧ dst.toNat + lenBv.toNat ≤ 2 ^ 64 := ⟨rfl, hlen, hbnd⟩
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
        (by sep_perm))
  · intro rets
    dsimp only [dragonMemsetV4Spec]
    refine wpOps_conseq (Q := ⌜rets = [.int .w64 dst]⌝ ∗
        (ptsTo dst .full (List.replicate lenBv.toNat (byteVal.truncate 8)) ∗ R))
      (by sep_perm) (wpOps_pure_left fun hret => ?_)
    rw [hret]; exact hRest

/-- Read a `w32` limb from `ptsTo base .full (bigBufBytes arr sz)` without splitting it. -/
theorem wp_load_big_limb {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {arr : List (BitVec 32)} {sz : BitVec 64} {i : Nat} {R : SepProp}
    (harr : arr.length = 40) (hi : i < 40)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (4 * i))
    (hRest : (ptsTo base .full (bigBufBytes arr sz) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 (arr[i]'(by omega)) :: env) k) :
    (ptsTo base .full (bigBufBytes arr sz) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w32 addrVar :: rest) env k := by
  have hblen : (bigBufBytes arr sz).length = 168 := by
    unfold bigBufBytes; rw [List.length_append, u32ListBytes_length, harr]; simp [Arm64.leBytes64]
  refine wpOps_cons_load_ro_erased envCtx cfg ab onExit .w32 addrVar rest env k R base .full
    (bigBufBytes arr sz) (4 * i) (Arm64.leBytes32 (arr[i]'(by omega))) hAddr
    (by rw [hblen]; simp [MemW.bytes]; omega)
    (readSlice_big_limb harr hi) ?_
  rw [decodeLE_w32_leBytes32]; exact hRest

/-- Store a `w32` limb into `ptsTo base .full (bigBufBytes arr sz)`. -/
theorem wp_store_big_limb {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {arr : List (BitVec 32)} {sz : BitVec 64} {i : Nat} {v : BitVec 32} {R : SepProp}
    (harr : arr.length = 40) (hi : i < 40)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (4 * i))
    (hVal : envGet env valVar = .int .w32 v)
    (hRest : (ptsTo base .full (bigBufBytes (arr.set i v) sz) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full (bigBufBytes arr sz) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w32 addrVar valVar :: rest) env k := by
  have hblen : (bigBufBytes arr sz).length = 168 := by
    unfold bigBufBytes; rw [List.length_append, u32ListBytes_length, harr]; simp [Arm64.leBytes64]
  refine wpOps_cons_store_slice_erased envCtx cfg ab onExit .w32 addrVar valVar rest env k R base
    (bigBufBytes arr sz) (4 * i) hAddr (by rw [hblen]; simp [MemW.bytes]; omega) ?_
  rw [hVal, encodeLE_w32_int32, writeSlice_big_limb harr hi v]
  exact hRest

/-- Read the `w64` size field at `base + 160` of `ptsTo base .full (bigBufBytes arr sz)`. -/
theorem wp_load_big_size {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {arr : List (BitVec 32)} {sz : BitVec 64} {R : SepProp}
    (harr : arr.length = 40)
    (hAddr : (envGet env addrVar).as64 = base + 0xa0#64)
    (hRest : (ptsTo base .full (bigBufBytes arr sz) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 sz :: env) k) :
    (ptsTo base .full (bigBufBytes arr sz) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w64 addrVar :: rest) env k := by
  have hblen : (bigBufBytes arr sz).length = 168 := by
    unfold bigBufBytes; rw [List.length_append, u32ListBytes_length, harr]; simp [Arm64.leBytes64]
  refine wpOps_cons_load_ro_erased envCtx cfg ab onExit .w64 addrVar rest env k R base .full
    (bigBufBytes arr sz) 160 (Arm64.leBytes64 sz) hAddr (by rw [hblen]; simp [MemW.bytes])
    (readSlice_big_size harr) ?_
  rw [decodeLE_w64_leBytes64]; exact hRest

/-- Store the `w64` size field at `base + 160` of `ptsTo base .full (bigBufBytes arr sz)`. -/
theorem wp_store_big_size {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {arr : List (BitVec 32)} {sz sz' : BitVec 64} {R : SepProp}
    (harr : arr.length = 40)
    (hAddr : (envGet env addrVar).as64 = base + 0xa0#64)
    (hVal : envGet env valVar = .int .w64 sz')
    (hRest : (ptsTo base .full (bigBufBytes arr sz') ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full (bigBufBytes arr sz) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w64 addrVar valVar :: rest) env k := by
  have hblen : (bigBufBytes arr sz).length = 168 := by
    unfold bigBufBytes; rw [List.length_append, u32ListBytes_length, harr]; simp [Arm64.leBytes64]
  refine wpOps_cons_store_slice_erased envCtx cfg ab onExit .w64 addrVar valVar rest env k R base
    (bigBufBytes arr sz) 160 hAddr (by rw [hblen]; simp [MemW.bytes]) ?_
  rw [hVal, encodeLE_w64_int64, writeSlice_big_size harr]
  exact hRest

/-- Read a single byte at `base + idx` from `ptsTo base .full bs`. -/
theorem wp_load_buf_b8 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {idx : Nat} {R : SepProp}
    (hidx : idx < bs.length)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hRest : (ptsTo base .full bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (bs[idx]'hidx) :: env) k) :
    (ptsTo base .full bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w8 addrVar :: rest) env k := by
  have hslice : AtomSep.Pure.readSlice bs idx 1 = [bs[idx]'hidx] := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_eq_getElem_cons hidx]; rfl
  refine wpOps_cons_load_ro_erased envCtx cfg ab onExit .w8 addrVar rest env k R base .full
    bs idx [bs[idx]'hidx] hAddr (by simp [MemW.bytes]; omega) hslice ?_
  rw [decodeLE_w8_singleton]; exact hRest

/-- Store a single byte at `base + idx` into `ptsTo base .full bs`. -/
theorem wp_store_buf_b8 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {idx : Nat} {b : BitVec 8} {R : SepProp}
    (hidx : idx < bs.length)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hVal : envGet env valVar = .int .w8 b)
    (hRest : (ptsTo base .full (bs.set idx b) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w8 addrVar valVar :: rest) env k := by
  have hws : AtomSep.Pure.writeSlice bs idx [b] = bs.set idx b := by
    unfold AtomSep.Pure.writeSlice
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro j hj1 hj2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton] at hj1
      by_cases h1 : j < idx
      · rw [List.getElem_append_left (by simp [List.length_take]; omega),
            List.getElem_append_left (by simp [List.length_take]; omega),
            List.getElem_take, List.getElem_set_ne (by omega)]
      · by_cases h2 : j = idx
        · subst j
          rw [List.getElem_append_left (by simp [List.length_take]; omega),
              List.getElem_append_right (by simp [List.length_take]; omega)]
          simp [List.length_take, Nat.min_eq_left (by omega : idx ≤ bs.length)]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega),
              List.getElem_drop, List.getElem_set_ne (by omega)]
          simp only [List.length_append, List.length_take, List.length_singleton,
            Nat.min_eq_left (by omega : idx ≤ bs.length)]
          congr 1; omega
  refine wpOps_cons_store_slice_erased envCtx cfg ab onExit .w8 addrVar valVar rest env k R base
    bs idx hAddr (by simp [MemW.bytes]; omega) ?_
  rw [hVal, encodeLE_w8_int8, hws]; exact hRest

/-! ## 4. Finish & `round_up` Tail V4 WP Proofs (`Blk131..Blk144`) -/

/-- `Blk142`: load `sretPtr` from `ab 0 + 8`, write `(bufPtr, digits.length, k16)` to `sret`,
    reclaim all 1408 bytes of `ab 0`, and return `[]`. -/
theorem dragon_blk142_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {kFinal : Int} {kBv kSlot : BitVec 64} {Pslots : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (_hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hdlen : digits.length ≤ bufLen)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      some (digits, BitVec.ofInt 16 kFinal))
    (hk_eq : kBv.truncate 16 = BitVec.ofInt 16 kFinal)
    (hslots : Pslots ⊢ |==> dragonSlotsUninit (ab 0)) :
    (ptsToU64 (ab 0) .full kSlot ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length) ∗
     Pslots) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        142 [.int .w64 kBv, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 digits.length)] := by
  refine dragonWp_step (blkId := 142) rfl rfl ?_
  -- Split sretPtr 18 = 8 + 8 + 2
  have hsret_sp : ptsToUninit sretPtr 18 ⊢
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 2 := by
    have h1 := ptsToUninit_add (addr := sretPtr) (m := 8) (n := 10) (by omega)
    have h2 := ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 2) (by bv_omega)
    have ha : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h2
    exact Entails.of_eq (by rw [h1, h2])
  refine wpOps_conseq (Q :=
      ptsToU64 (ab 0 + 8#64) .full sretPtr ∗
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 2 ∗
       ptsToU64 (ab 0) .full kSlot ∗
       DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
       dragonPads (ab 0) ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length) ∗
       Pslots)) ?_ ?_
  · unfold dragonExitCtx
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hsret_sp Entails.rfl) (by sep_perm))
  -- op 0: allocaAddr 0 8
  d_pure
  -- op 1: load w64 from ab 0 + 8 -> sretPtr
  refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ _ _ _ (ab 0 + 8#64) .full (Arm64.leBytes64 sretPtr)
    rfl (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [decodeLE_w64_leBytes64]
  -- op 2: store w64 bufPtr at sretPtr
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 3 _ _ _ _ sretPtr rfl ?_)
  -- op 3, 4: const 8, add -> sretPtr + 8
  d_pure; d_pure
  -- op 5: store w64 digits.length at sretPtr + 8
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ _ _ _ (sretPtr + 8#64) rfl ?_)
  -- op 6, 7, 8: const 16, add -> sretPtr + 16, trunc w64 w16 kBv
  d_pure; d_pure; d_pure
  -- op 9: store w16 at sretPtr + 16
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w16 1 0 _ _ _ _ (sretPtr + 16#64) rfl ?_)
  apply wpOps_nil_erased
  apply wpTerm_ret_erased
  -- Reclaim all 1408 bytes of ab 0 and pack dragonPost
  dsimp only [dragonPost]; d_env
  have halloc_eq : allocaRes dragon_l2.allocas ab =
      (⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1408 ∗ emp) := rfl
  rw [halloc_eq, hk_eq]
  have hk_u : ptsToU64 (ab 0) .full kSlot ⊢ |==> ptsToUninit (ab 0) 8 := by
    unfold ptsToU64
    simpa [Arm64.leBytes64] using ptsTo_uninit_of_full (ab 0) (Arm64.leBytes64 kSlot)
  have hs_u : ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 sretPtr) ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := by
    simpa [Arm64.leBytes64] using ptsTo_uninit_of_full (ab 0 + 8#64) (Arm64.leBytes64 sretPtr)
  have halloc_bupd :
      (ptsToU64 (ab 0) .full kSlot ∗
       ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 sretPtr) ∗
       dragonPads (ab 0) ∗ Pslots) ⊢ |==> ptsToUninit (ab 0) 1408 := by
    have h1 := Entails.trans (sepConj_mono (bupd_intro (dragonPads (ab 0))) hslots) (bupd_sepConj _ _)
    have h2 := Entails.trans (sepConj_mono hs_u h1) (bupd_sepConj _ _)
    have h3 := Entails.trans (sepConj_mono hk_u h2) (bupd_sepConj _ _)
    refine Entails.trans h3 (bupd_mono ?_)
    unfold dragonPads dragonSlotsUninit
    exact Entails.trans (by sep_perm) (dragon_alloca_reclaim (ab 0) hbase_bnd)
  have hpost_pure :
      (DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
       ptsTo sretPtr .full (Arm64.leBytes64 bufPtr) ∗
       ptsTo (sretPtr + 8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 digits.length)) ∗
       ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 kFinal)) ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length)) ⊢
      (⌜True⌝ ∗
       DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
       ∃ₛ ds : List (BitVec 8), ∃ₛ kf : BitVec 16,
         ⌜dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (ds, kf) ∧
           ds.length ≤ bufLen⌝ ∗
         ptsToU64 sretPtr .full bufPtr ∗
         ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 ds.length) ∗
         ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 kf) ∗
         ptsTo bufPtr .full ds ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 ds.length) (bufLen - ds.length)) := by
    unfold ptsToU64
    refine Entails.trans (by sep_perm)
      (sepConj_mono (pure_intro (P := emp) trivial)
        (sepConj_mono Entails.rfl
          (Entails.trans ?_ (sepExists_intro _ digits))))
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofInt 16 kFinal))
    exact Entails.trans (by sep_perm)
      (sepConj_mono (pure_intro (P := emp) ⟨hpure, hdlen⟩) (by sep_perm))
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono halloc_bupd (bupd_intro _))
      (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
  have hreorg :
      (ptsToUninit (ab 0) 1408 ∗
       DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length) ∗
       ptsTo sretPtr .full (Arm64.leBytes64 bufPtr) ∗
       ptsTo (sretPtr + 8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 digits.length)) ∗
       ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 kFinal))) ⊢
      (emp ∗ ptsToUninit (ab 0) 1408 ∗
       (DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
        ptsTo sretPtr .full (Arm64.leBytes64 bufPtr) ∗
        ptsTo (sretPtr + 8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 digits.length)) ∗
        ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 kFinal)) ∗
        ptsTo bufPtr .full digits ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length))) := by sep_perm
  exact Entails.trans hreorg
    (Entails.trans (sepConj_mono (pure_intro (P := emp) hbase_bnd)
      (sepConj_mono Entails.rfl hpost_pure)) (by sep_perm))

/-- `Blk141`: load `k` from `ab 0 + 0`, verify `digits.length ≤ bufLen`, and branch to `Blk142`. -/
theorem dragon_blk141_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {kFinal : Int} {kBv : BitVec 64} {Pslots : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hdlen : digits.length ≤ bufLen)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      some (digits, BitVec.ofInt 16 kFinal))
    (hk_eq : kBv.truncate 16 = BitVec.ofInt 16 kFinal)
    (hslots : Pslots ⊢ |==> dragonSlotsUninit (ab 0)) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length) ∗
     Pslots) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        141 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 digits.length)] := by
  refine dragonWp_step (blkId := 141) rfl rfl ?_
  d_pure
  refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ _ _ _ (ab 0) .full (Arm64.leBytes64 kBv)
    (by simp [envGet, Val.as64]) (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [decodeLE_w64_leBytes64]
  d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hbufLen64, Nat.mod_eq_of_lt (by omega)]; omega
  · d_env
    refine dragonWp_conseq ?_ (dragon_blk142_ok (kSlot := kBv) hbase_bnd hsret_bnd hdlen hpure hk_eq hslots)
    unfold ptsToU64; sep_perm

/-- `Blk143..Blk144`: all-9s `round_up` path — stores `'1'`, `memset`s `'0'` over `cur` bytes,
    stores trailing `'0'`, increments `k`, and branches to `Blk142`. -/
theorem dragon_blk143_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {k : Int} {kBv : BitVec 64} {cur : Nat} {Pslots : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hcur_len : digits.length = cur + 1)
    (hdlen_ru : (dragonRoundUp digits k).1.length ≤ bufLen)
    (hall9 : ∀ j (hj : j < digits.length), digits[j]'hj = 0x39#8)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      some ((dragonRoundUp digits k).1, BitVec.ofInt 16 (dragonRoundUp digits k).2))
    (hk_eq : (kBv.truncate 32).truncate 16 = BitVec.ofInt 16 k)
    (hslots : Pslots ⊢ |==> dragonSlotsUninit (ab 0)) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
     Pslots) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        143 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
             .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1))] := by
  have hru := dragonRoundUp_all_nines digits k hall9
  have hru_len : cur + 2 ≤ bufLen := by
    rw [hru] at hdlen_ru; simp [hcur_len] at hdlen_ru; omega
  have hdigits_cons : ∃ b0 rest, digits = b0 :: rest ∧ rest.length = cur := by
    cases hd : digits with
    | nil => simp [hd] at hcur_len
    | cons b0 rest => exact ⟨b0, rest, rfl, by simp [hd] at hcur_len; omega⟩
  rcases hdigits_cons with ⟨b0, rest, hdigits_eq, hrest_len⟩
  -- Split ptsTo bufPtr .full digits into [b0] ++ rest, and split 1 uninit byte at cur+1
  have hsplit_buf : ptsTo bufPtr .full digits =
      ptsTo bufPtr .full [b0] ∗ ptsTo (bufPtr + 1#64) .full rest := by
    rw [hdigits_eq]
    have h := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := [b0]) (bs2 := rest)
      (by simp [hrest_len]; omega)
    simpa using h
  have hsplit_u : ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) =
      ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 2)) (bufLen - (cur + 2)) := by
    have h := ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (cur + 1)) (m := 1)
      (n := bufLen - (cur + 2)) (by bv_omega)
    have hm : 1 + (bufLen - (cur + 2)) = bufLen - (cur + 1) := by omega
    have ha : bufPtr + BitVec.ofNat 64 (cur + 1) + 1#64 = bufPtr + BitVec.ofNat 64 (cur + 2) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
    rw [hm, ha] at h; exact h
  refine dragonWp_step (blkId := 143) rfl rfl ?_
  -- Step 11 pure ops before store w8 '1' at bufPtr
  iterate 11 d_pure
  refine wpOps_conseq (Q :=
      ptsTo bufPtr .full [b0] ∗
      (ptsTo (bufPtr + 1#64) .full rest ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) 1 ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 2)) (bufLen - (cur + 2)) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       Pslots)) ?_ ?_
  · rw [hsplit_buf, hsplit_u]; sep_perm
  refine wpOps_cons_store_full_erased _ _ _ _ .w8 7 0 _ _ _ _ bufPtr [b0]
    (by simp [envGet, Val.as64]) rfl ?_
  -- Step 2 pure ops before memset(bufPtr + 1, 0x30, cur)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_dragon_memset (dst := bufPtr + 1#64) (byteVal := 0x30#64) (lenBv := BitVec.ofNat 64 cur)
      (oldBs := rest)
      (by simp [envGetList, envGet, List.map])
      (by simp [hrest_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64)])
      (by bv_omega) ?_)
  -- op 15: cmp uge (cur + 1) bufLen -> false
  d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt hbufLen64, Nat.mod_eq_of_lt (by omega)]; omega
  -- Enter Blk144
  d_env
  refine dragonWp_step (blkId := 144) rfl rfl ?_
  -- op 0: allocaAddr 0 0
  d_pure
  -- op 1: load w64 kBv from ab 0
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_load_erased _ _ _ _ .w64 0 _ _ _ _ (ab 0) .full (Arm64.leBytes64 kBv)
      (by simp [envGet, Val.as64]) (by simp [Arm64.leBytes64, MemW.bytes]) ?_)
  rw [decodeLE_w64_leBytes64]
  -- op 2, 3: add bufPtr (cur+1), trunc 0x30 to w8
  d_pure; d_pure
  -- op 4: store w8 0x30 at bufPtr + (cur + 1)
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w8 1 0 _ _ _ _ (bufPtr + BitVec.ofNat 64 (cur + 1)) rfl ?_)
  -- op 5..11: cur + 2, (kBv.truncate 32 + 1).zeroExtend 64, cmp ule (cur + 2) bufLen -> true
  iterate 7 d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbufLen64]; omega
  -- Combine [0x31#8] ++ replicate cur 0x30#8 ++ [0x30#8] = (dragonRoundUp digits k).1
  d_env
  have hcur_toNat : (BitVec.ofNat 64 cur).toNat = cur := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hjoin :
      ptsTo bufPtr .full [0x31#8] ∗
      ptsTo (bufPtr + 1#64) .full (List.replicate (BitVec.ofNat 64 cur).toNat ((0x30#64 : BitVec 64).truncate 8)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (cur + 1)) .full [0x30#8] ⊢
      ptsTo bufPtr .full (0x31#8 :: List.replicate (cur + 1) 0x30#8) := by
    rw [hcur_toNat, show ((0x30#64 : BitVec 64).truncate 8) = 0x30#8 from rfl]
    have h1 := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := [0x31#8])
      (bs2 := List.replicate cur 0x30#8) (by simp; omega)
    have h2 := ptsTo_append (addr := bufPtr) (dq := .full)
      (bs1 := 0x31#8 :: List.replicate cur 0x30#8) (bs2 := [0x30#8]) (by simp; omega)
    have hrep : (0x31#8 :: List.replicate cur 0x30#8) ++ [0x30#8] = 0x31#8 :: List.replicate (cur + 1) 0x30#8 := by
      simp [List.replicate_succ']
    rw [hrep] at h2
    simp only [List.length_cons, List.length_replicate, List.singleton_append] at h1 h2
    have h1' : ptsTo bufPtr .full [0x31#8] ∗ ptsTo (bufPtr + 1#64) .full (List.replicate cur 0x30#8) =
        ptsTo bufPtr .full (0x31#8 :: List.replicate cur 0x30#8) := by simpa using h1.symm
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.of_eq h1') Entails.rfl) (Entails.of_eq h2.symm))
  have hk_succ : (((kBv.truncate 32 + 1#32).zeroExtend 64).truncate 16) = BitVec.ofInt 16 (k + 1) := by
    have h1 : (((kBv.truncate 32 + 1#32).zeroExtend 64).truncate 16) = (kBv.truncate 32).truncate 16 + 1#16 := by
      bv_solve
    rw [h1, hk_eq]
    rw [show (1#16 : BitVec 16) = BitVec.ofInt 16 1 from rfl, ← BitVec.ofInt_add]
  have hcur2 : BitVec.ofNat 64 cur + 2#64 = BitVec.ofNat 64 (0x31#8 :: List.replicate (cur + 1) 0x30#8).length := by
    simp only [List.length_cons, List.length_replicate]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_add]
  have hru_eq : (dragonRoundUp digits k) = (0x31#8 :: List.replicate (cur + 1) 0x30#8, k + 1) := by
    rw [hru, hcur_len]
  rw [hru_eq] at hpure hdlen_ru
  rw [hcur2]
  refine dragonWp_conseq ?_ (dragon_blk142_ok (digits := 0x31#8 :: List.replicate (cur + 1) 0x30#8)
    (kFinal := k + 1) (kSlot := kBv) hbase_bnd hsret_bnd hdlen_ru hpure hk_succ hslots)
  simp only [List.length_cons, List.length_replicate]
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono hjoin Entails.rfl) (by sep_perm))

/-- `Blk140`: non-all-9s `round_up` path — increments `buf[idx]`, `memset`s `'0'` over `(idx+1..cur+1)`,
    and branches to `Blk141`. -/
theorem dragon_blk140_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {k : Int} {kBv : BitVec 64} {cur idx : Nat} {Pslots : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hcur_len : digits.length = cur + 1)
    (hcur_lt : cur < bufLen)
    (hidx_le : idx ≤ cur)
    (hne9 : digits[idx]'(by omega) ≠ 0x39#8)
    (hhi9 : ∀ j, idx < j → (hj : j < digits.length) → digits[j]'hj = 0x39#8)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      some ((dragonRoundUp digits k).1, BitVec.ofInt 16 (dragonRoundUp digits k).2))
    (hdlen_ru : (dragonRoundUp digits k).1.length ≤ bufLen)
    (hk_eq : kBv.truncate 16 = BitVec.ofInt 16 k)
    (hslots : Pslots ⊢ |==> dragonSlotsUninit (ab 0)) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
     Pslots) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        140 [.int .w64 (BitVec.ofNat 64 idx - BitVec.ofNat 64 cur - 1#64),
             .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
             .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1))] := by
  have hru := dragonRoundUp_at_non_nine digits k idx (by omega) hne9 hhi9
  have haddr_idx :
      bufPtr + BitVec.ofNat 64 cur + (BitVec.ofNat 64 idx - BitVec.ofNat 64 cur - 1#64) + 1#64 =
        bufPtr + BitVec.ofNat 64 idx := by bv_omega
  have haddr_tail :
      bufPtr + BitVec.ofNat 64 cur + (BitVec.ofNat 64 idx - BitVec.ofNat 64 cur - 1#64) + 2#64 =
        bufPtr + BitVec.ofNat 64 (idx + 1) := by
    rw [show BitVec.ofNat 64 (idx + 1) = BitVec.ofNat 64 idx + 1#64 by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]]
    bv_omega
  have hcnt :
      ~~~(BitVec.ofNat 64 idx - BitVec.ofNat 64 cur - 1#64) =
        BitVec.ofNat 64 (cur - idx) := by
    have hsub : BitVec.ofNat 64 cur - BitVec.ofNat 64 idx = BitVec.ofNat 64 (cur - idx) :=
      bv64_ofNat_sub (by omega) (by omega)
    rw [← hsub]; bv_solve
  refine dragonWp_step (blkId := 140) rfl rfl ?_
  -- Step ops 0..8 before load w8 buf[idx]
  iterate 9 d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_buf_b8 (base := bufPtr) (bs := digits) (idx := idx) (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact haddr_idx) ?_)
  -- Step ops 10..19 before store w8 (digits[idx] + 1) at bufPtr + idx
  iterate 10 d_pure
  have hinc : (((digits[idx]'(by omega)).zeroExtend 32 + 1#32).truncate 8) = digits[idx]'(by omega) + 1#8 := by
    bv_solve
  refine wp_store_buf_b8 (base := bufPtr) (bs := digits) (idx := idx) (b := digits[idx]'(by omega) + 1#8)
    (by omega)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; exact haddr_idx)
    (by simp only [envGet, List.getD_cons_zero]; rw [hinc]) ?_
  -- Split updated digits into take (idx + 1) ++ drop (idx + 1) for memset
  let ds1 := digits.set idx (digits[idx]'(by omega) + 1#8)
  have hds1_len : ds1.length = cur + 1 := by simp [ds1, hcur_len]
  have hsplit : ptsTo bufPtr .full ds1 =
      ptsTo bufPtr .full (ds1.take (idx + 1)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (idx + 1)) .full (ds1.drop (idx + 1)) := by
    have h := ptsTo_append (addr := bufPtr) (dq := .full)
      (bs1 := ds1.take (idx + 1)) (bs2 := ds1.drop (idx + 1))
      (by simp [List.length_take, List.length_drop, hds1_len]; omega)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h
    exact h
  refine wpOps_conseq (Q :=
      ptsTo (bufPtr + BitVec.ofNat 64 (idx + 1)) .full (ds1.drop (idx + 1)) ∗
      (ptsTo bufPtr .full (ds1.take (idx + 1)) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       Pslots)) ?_ ?_
  · rw [hsplit]; sep_perm
  -- op 21: call memset(bufPtr + idx + 1, 0x30, cur - idx)
  refine wp_dragon_memset (dst := bufPtr + BitVec.ofNat 64 (idx + 1)) (byteVal := 0x30#64)
    (lenBv := BitVec.ofNat 64 (cur - idx)) (oldBs := ds1.drop (idx + 1))
    (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ]
        rw [haddr_tail, hcnt])
    (by simp [List.length_drop, hds1_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - idx < 2 ^ 64)])
    (by have h1 : (BitVec.ofNat 64 (cur - idx)).toNat = cur - idx := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; bv_omega) ?_
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  -- Recombine take (idx + 1) ++ replicate (cur - idx) 0x30#8 = (dragonRoundUp digits k).1
  have hru_val : (dragonRoundUp digits k).1 = ds1.take (idx + 1) ++ List.replicate (cur - idx) 0x30#8 := by
    simp only [hru, hcur_len, show cur + 1 - idx - 1 = cur - idx by omega]
    congr 1
    apply List.ext_getElem
    · simp [ds1, List.length_take, hcur_len]; omega
    · intro j hj1 hj2
      simp only [List.length_take, List.length_set, ds1, hcur_len] at hj2
      by_cases h1 : j < idx
      · rw [List.getElem_append_left (by simp [List.length_take, hcur_len]; omega),
            List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]
      · have heq : j = idx := by omega
        subst j
        rw [List.getElem_append_right (by simp [List.length_take, hcur_len]; omega),
            List.getElem_take, List.getElem_set_self]
        simp [List.length_take, Nat.min_eq_left (by omega : idx ≤ digits.length)]
  have hru_len : (dragonRoundUp digits k).1.length = cur + 1 := by
    rw [hru_val]; simp [ds1, List.length_take, hcur_len]; omega
  have hru_k : (dragonRoundUp digits k).2 = k := by rw [hru]
  have hrejoin :
      ptsTo bufPtr .full (ds1.take (idx + 1)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (idx + 1)) .full
        (List.replicate (BitVec.ofNat 64 (cur - idx)).toNat ((0x30#64 : BitVec 64).truncate 8)) ⊢
      ptsTo bufPtr .full (dragonRoundUp digits k).1 := by
    rw [show (BitVec.ofNat 64 (cur - idx)).toNat = cur - idx by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        show ((0x30#64 : BitVec 64).truncate 8) = 0x30#8 from rfl, hru_val]
    have h := ptsTo_append (addr := bufPtr) (dq := .full)
      (bs1 := ds1.take (idx + 1)) (bs2 := List.replicate (cur - idx) 0x30#8)
      (by simp [ds1, List.length_take, hcur_len]; omega)
    rw [List.length_take, hds1_len, Nat.min_eq_left (by omega)] at h
    exact Entails.of_eq h.symm
  rw [hru_k] at hpure
  d_env
  rw [← hru_len]
  refine dragonWp_conseq ?_ (dragon_blk141_ok hbase_bnd hsret_bnd hbufLen64 hdlen_ru hpure hk_eq hslots)
  rw [hru_len]
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hrejoin Entails.rfl) (by sep_perm))

/-- `Blk137..Blk144`: complete `round_up` loop scanning backwards from `cur` over ASCII `'9'`s. -/
theorem dragon_blk137_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {k : Int} {kBv : BitVec 64} {cur : Nat} {Pslots : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hcur_len : digits.length = cur + 1)
    (hcur_lt : cur < bufLen)
    (hdlen_ru : (dragonRoundUp digits k).1.length ≤ bufLen)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      some ((dragonRoundUp digits k).1, BitVec.ofInt 16 (dragonRoundUp digits k).2))
    (hk_eq : (kBv.truncate 32).truncate 16 = BitVec.ofInt 16 k)
    (hslots : Pslots ⊢ |==> dragonSlotsUninit (ab 0)) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
     Pslots) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        137 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
             .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1))] := by
  have hk_eq16 : kBv.truncate 16 = BitVec.ofInt 16 k := by
    have h : (kBv.truncate 32).truncate 16 = kBv.truncate 16 := by bv_solve
    rw [← h]; exact hk_eq
  -- Loop invariant at Blk138 parameterized by remaining index `rem` (0..cur+1)
  have hloop : ∀ (rem : Nat), rem ≤ cur + 1 →
      (∀ j, rem ≤ j → (hj : j < digits.length) → digits[j]'hj = 0x39#8) →
      (ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       Pslots) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          138 [.int .w64 (BitVec.ofNat 64 rem - BitVec.ofNat 64 (cur + 1)),
               .int .w64 (bufPtr + BitVec.ofNat 64 cur),
               .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
               .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1))] := by
    intro rem
    induction rem with
    | zero =>
      intro _ hall9
      refine dragonWp_step (blkId := 138) rfl rfl ?_
      iterate 5 d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq]
        have h : BitVec.ofNat 64 cur + (BitVec.ofNat 64 0 - BitVec.ofNat 64 (cur + 1)) + 1#64 = 0#64 := by
          rw [show BitVec.ofNat 64 (cur + 1) = BitVec.ofNat 64 cur + 1#64 by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]]
          bv_omega
        rw [h]
      d_env
      exact dragon_blk143_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hcur_len hdlen_ru
        (fun j hj => hall9 j (Nat.zero_le j) hj) hpure hk_eq hslots
    | succ m ih =>
      intro hm_le hhi9
      refine dragonWp_step (blkId := 138) rfl rfl ?_
      iterate 5 d_pure
      apply wpOps_nil_erased
      have hcnt_eq : BitVec.ofNat 64 cur + (BitVec.ofNat 64 (m + 1) - BitVec.ofNat 64 (cur + 1)) + 1#64 =
          BitVec.ofNat 64 (m + 1) := by
        rw [show BitVec.ofNat 64 (cur + 1) = BitVec.ofNat 64 cur + 1#64 by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]]
        bv_omega
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        rw [hcnt_eq]
        intro h0
        have h1 : (BitVec.ofNat 64 (m + 1)).toNat = 0 := by rw [h0]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
      -- Enter Blk139
      d_env
      refine dragonWp_step (blkId := 139) rfl rfl ?_
      d_pure
      have haddr_m :
          bufPtr + BitVec.ofNat 64 cur + (BitVec.ofNat 64 (m + 1) - BitVec.ofNat 64 (cur + 1)) =
            bufPtr + BitVec.ofNat 64 m := by
        rw [show BitVec.ofNat 64 (cur + 1) = BitVec.ofNat 64 cur + 1#64 by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add],
            show BitVec.ofNat 64 (m + 1) = BitVec.ofNat 64 m + 1#64 by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]]
        bv_omega
      refine wpOps_conseq (by sep_perm)
        (wp_load_buf_b8 (base := bufPtr) (bs := digits) (idx := m) (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact haddr_m) ?_)
      iterate 5 d_pure
      apply wpOps_nil_erased
      have hstep_sub :
          (BitVec.ofNat 64 (m + 1) - BitVec.ofNat 64 (cur + 1)) - 1#64 =
            BitVec.ofNat 64 m - BitVec.ofNat 64 (cur + 1) := by
        rw [show BitVec.ofNat 64 (m + 1) = BitVec.ofNat 64 m + 1#64 by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]]
        bv_omega
      have hstep_blk140 :
          (BitVec.ofNat 64 (m + 1) - BitVec.ofNat 64 (cur + 1)) - 1#64 =
            BitVec.ofNat 64 m - BitVec.ofNat 64 cur - 1#64 := by
        rw [show BitVec.ofNat 64 (cur + 1) = BitVec.ofNat 64 cur + 1#64 by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add],
            show BitVec.ofNat 64 (m + 1) = BitVec.ofNat 64 m + 1#64 by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]]
        bv_omega
      by_cases hm9 : digits[m]'(by omega) = 0x39#8
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp [envGet, Val.asBool, hm9]
        d_env
        rw [hstep_sub]
        refine dragonWp_conseq (by sep_perm) (ih (by omega) fun j hj1 hj2 => ?_)
        by_cases hjm : j = m
        · subst hjm; exact hm9
        · exact hhi9 j (by omega) hj2
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
          intro heq
          apply hm9
          have h1 : ((digits[m]'(by omega)).zeroExtend 32).truncate 8 = (0x39#32 : BitVec 32).truncate 8 :=
            congrArg (BitVec.truncate 8) heq
          simpa using h1
        d_env
        rw [hstep_blk140]
        refine dragonWp_conseq (by sep_perm)
          (dragon_blk140_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hcur_len hcur_lt (by omega)
            hm9 (fun j hj1 hj2 => hhi9 j (by omega) hj2) hpure hdlen_ru hk_eq16 hslots)
  -- Enter Blk137 -> Blk138 with rem = cur + 1
  refine dragonWp_step (blkId := 137) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  have h0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (cur + 1) - BitVec.ofNat 64 (cur + 1) := by bv_omega
  rw [h0]
  exact hloop (cur + 1) (Nat.le_refl _) (fun j hj1 hj2 => by omega)

/-- `Blk132..Blk136`: tie-breaker when both `low` and `high` hold — doubles `scaled_value` in place
    via `Big32x40::mul_pow2(1)`, compares `2*sv` vs `sc` via `Blk134..136`, and routes to
    `Blk137` (`sc ≤ 2*sv`) or `Blk141` (`2*sv < sc`). -/
theorem dragon_blk132_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {cur sv svSz sc : Nat} {k : Int} {kBv : BitVec 64}
    {Prest : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hcur_len : digits.length = cur + 1)
    (hcur_lt : cur < bufLen)
    (hsvSz_pos : 1 ≤ svSz)
    (hsvSz_le : svSz ≤ 40)
    (hsv2_lt : 2 * sv < 2 ^ 1280)
    (hsc_lt : sc < 2 ^ 1280)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      some (if sc ≤ 2 * sv then ((dragonRoundUp digits k).1, BitVec.ofInt 16 (dragonRoundUp digits k).2)
            else (digits, BitVec.ofInt 16 k)))
    (hdlen : (if sc ≤ 2 * sv then (dragonRoundUp digits k).1 else digits).length ≤ bufLen)
    (hk_eq : (kBv.truncate 32).truncate 16 = BitVec.ofInt 16 k)
    (hrest : Prest ⊢ |==> dragonOther6SlotsUninit (ab 0)) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
     Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
     Big32x40Own (ab 0 + 520#64) sc ∗
     Prest) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        132 [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
             .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
             .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length)] := by
  have hsc_len_le : (bigOfNat sc).length ≤ 40 :=
    bigOfNat_length_le_iff.mpr (by simpa using hsc_lt)
  have hk_eq16 : kBv.truncate 16 = BitVec.ofInt 16 k := by
    have h : (kBv.truncate 32).truncate 16 = kBv.truncate 16 := by bv_solve
    rw [← h]; exact hk_eq
  refine dragonWp_step (blkId := 132) rfl rfl ?_
  iterate 4 d_pure
  -- op 4: call Big32x40::mul_pow2(ab 0 + 16, 1) with raw spec
  refine wpOps_conseq (by sep_perm)
    (wp_dragon_mulPow2_raw (ptr := ab 0 + 16#64) (v := sv) (sz := svSz) (n := 1)
      (by simp [envGetList, envGet, List.map])
      (by omega) (by omega) (Or.inl (by omega)) (by omega) ?_)
  intro svSz' hsvSz'_le
  -- Open Big32x40RawOwn (ab 0 + 16) (sv * 2^1) svSz' and Big32x40Own (ab 0 + 520) sc
  refine wpOps_conseq (Q :=
      (∃ₛ limbs : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz' ∧ svSz' ≤ 40 ∧ bigVal limbs = sv * 2 ^ 1⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz') 0#32) (BitVec.ofNat 64 svSz'))) ∗
      (ptsTo (ab 0 + 520#64) .full (bigBufBytes (bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32)
          (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       Prest)) ?_ ?_
  · have hopen_sv : Big32x40RawOwn (ab 0 + 16#64) (sv * 2 ^ 1) svSz' ⊢
        ∃ₛ limbs : List (BitVec 32),
          ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz' ∧ svSz' ≤ 40 ∧ bigVal limbs = sv * 2 ^ 1⌝ ∗
          ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz') 0#32) (BitVec.ofNat 64 svSz')) := by
      unfold Big32x40RawOwn
      refine sepExists_mono fun limbs => ?_
      apply pure_sepConj_elim_left; rintro ⟨hb, hl, hs, hv⟩
      rw [dragon_raw_open_eq hl hs]
      have hp : (ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz' ∧ svSz' ≤ 40 ∧ bigVal limbs = sv * 2 ^ 1 :=
        ⟨hb, hl, hs, hv⟩
      exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
    have hopen_sc : Big32x40Own (ab 0 + 520#64) sc ⊢
        ptsTo (ab 0 + 520#64) .full (bigBufBytes (bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32)
          (BitVec.ofNat 64 (bigOfNat sc).length)) :=
      Entails.trans dragon_own_to_ptsTo (sepConj_elim_right _ _)
    exact Entails.trans (sepConj_mono hopen_sv (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hopen_sc Entails.rfl) (by sep_perm)))) (by sep_perm)
  refine wpOps_conseq (Entails.of_eq (sepExists_sepConj_left _ _))
    (wpOps_exists_left fun limbs => ?_)
  refine wpOps_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz' ∧ svSz' ≤ 40 ∧ bigVal limbs = sv * 2 ^ 1⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz') 0#32) (BitVec.ofNat 64 svSz')) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes (bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32)
          (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       Prest)) (by sep_perm) (wpOps_pure_left ?_)
  rintro ⟨_, hlimbs_len, _, hlimbs_val⟩
  let arrSv := limbs ++ List.replicate (40 - svSz') 0#32
  let arrSc := bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlimbs_len]; omega
  have harrSc : arrSc.length = 40 := by simp [arrSc]; omega
  have hvalSv : bigVal arrSv = 2 * sv := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlimbs_val]; omega
  have hvalSc : bigVal arrSc = sc := by
    simp only [arrSc, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hreclaim_both :
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz')) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       Prest) ⊢ |==> dragonSlotsUninit (ab 0) := by
    have h1 : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz')) ⊢
        |==> ptsToUninit (ab 0 + 16#64) 168 := by
      have hl : (bigBufBytes arrSv (BitVec.ofNat 64 svSz')).length = 168 := by
        unfold bigBufBytes; rw [List.length_append, u32ListBytes_length, harrSv]; simp [Arm64.leBytes64]
      simpa [hl] using ptsTo_uninit_of_full (ab 0 + 16#64) (bigBufBytes arrSv (BitVec.ofNat 64 svSz'))
    have h2 : ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ⊢
        |==> ptsToUninit (ab 0 + 520#64) 168 := by
      have hl : (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)).length = 168 := by
        unfold bigBufBytes; rw [List.length_append, u32ListBytes_length, harrSc]; simp [Arm64.leBytes64]
      simpa [hl] using ptsTo_uninit_of_full (ab 0 + 520#64) (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length))
    have h3 := Entails.trans (sepConj_mono h1 (Entails.trans (sepConj_mono h2 hrest) (bupd_sepConj _ _))) (bupd_sepConj _ _)
    refine Entails.trans h3 (bupd_mono ?_)
    unfold dragonSlotsUninit dragonOther6SlotsUninit; sep_perm
  -- op 5: allocaAddr 0 176 (= ab 0 + 16 + 160), op 6: load w64 svSz'
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_size (base := ab 0 + 16#64) (arr := arrSv) (sz := BitVec.ofNat 64 svSz') harrSv
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl) ?_)
  -- op 7..10: max(scSz, svSz'), cmp uge max 41 -> false
  iterate 4 d_pure
  apply wpOps_nil_erased
  let mSz := max (bigOfNat sc).length svSz'
  have hmSz_le : mSz ≤ 40 := by omega
  have hmax_eq :
      (if (BitVec.ofNat 64 svSz').ult (BitVec.ofNat 64 (bigOfNat sc).length)
       then Val.int .w64 (BitVec.ofNat 64 (bigOfNat sc).length)
       else Val.int .w64 (BitVec.ofNat 64 svSz')) = Val.int .w64 (BitVec.ofNat 64 mSz) := by
    have h := bv64_max_ofNat_ugt hsc_len_le hsvSz'_le
    rw [BitVec.ult]
    by_cases hc : (BitVec.ofNat 64 svSz').toNat < (BitVec.ofNat 64 (bigOfNat sc).length).toNat
    · simp only [hc, decide_true, ↓reduceIte] at h ⊢; rw [h]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [h]
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not]
    rw [hmax_eq]
    simp only [↓reduceIte, ↓reduceDIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mSz < 2 ^ 64)]; omega
  -- Enter Blk133
  d_env
  rw [hmax_eq]
  simp only [↓reduceIte]
  refine dragonWp_step (blkId := 133) rfl rfl ?_
  iterate 7 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  have hshl_mSz : BitVec.ofNat 64 mSz <<< ((2#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (4 * mSz) := by
    rw [show ((2#64 : BitVec 64).toNat % 64) = 2 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : mSz < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 4 * mSz < 2 ^ 64),
        Nat.shiftLeft_eq]
    have h4 : mSz * 2 ^ 2 = 4 * mSz := by omega
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  have hbase_sv_m4 : ab 0 + BitVec.ofInt 64 16 - 4#64 = ab 0 + BitVec.ofNat 64 12 := by bv_omega
  have hbase_sc_m4 : ab 0 + BitVec.ofInt 64 520 - 4#64 = ab 0 + BitVec.ofNat 64 516 := by bv_omega
  rw [hshl_mSz, hbase_sv_m4, hbase_sc_m4]
  -- Comparison loop invariant at Blk134 (descending idx from mSz down to 0)
  have hcmp : ∀ (idx : Nat), idx ≤ mSz →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSv[j]'(by omega) = arrSc[j]'(by omega)) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz')) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       Prest) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          134 [.int .w64 (BitVec.ofNat 64 (4 * idx)),
               .int .w64 (ab 0 + BitVec.ofNat 64 516),
               .int .w64 (ab 0 + BitVec.ofNat 64 12),
               .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
               .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1))] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSv = arrSc := by
        apply List.ext_getElem (by omega)
        intro j hj1 _; exact heq_all j (Nat.zero_le j) (by omega)
      have hsc_eq : 2 * sv = sc := by rw [← hvalSv, ← hvalSc, harr_eq]
      have hle : sc ≤ 2 * sv := by omega
      simp only [hle, ↓reduceIte] at hpure hdlen
      refine dragonWp_step (blkId := 134) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      refine dragonWp_conseq (by sep_perm)
        (dragon_blk137_ok (Pslots := ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz')) ∗
          ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗ Prest)
          hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hcur_len hcur_lt hdlen hpure hk_eq hreclaim_both)
    | succ i ih =>
      intro hi_le heq_hi
      refine dragonWp_step (blkId := 134) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        intro h0
        have h1 : (BitVec.ofNat 64 (4 * (i + 1))).toNat = 0 := by rw [h0]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
      -- Enter Blk135
      d_env
      refine dragonWp_step (blkId := 135) rfl rfl ?_
      d_pure
      refine wp_load_big_limb (base := ab 0 + 16#64) (arr := arrSv) (sz := BitVec.ofNat 64 svSz')
        (i := i) harrSv (by omega)
        (by simp only [envGet, List.getD_cons_zero, Val.as64]
            exact bv64_addr_m4_shift (ab 0) 16 i (by omega)) ?_
      d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 520#64) (arr := arrSc) (sz := BitVec.ofNat 64 (bigOfNat sc).length)
          (i := i) harrSc (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_m4_shift (ab 0) 520 i (by omega)) ?_)
      iterate 4 d_pure
      apply wpOps_nil_erased
      by_cases heqi : arrSv[i]'(by omega) = arrSc[i]'(by omega)
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp [envGet, Val.asBool, heqi]
        d_env
        rw [bv64_4_succ_sub4 i (by omega)]
        refine dragonWp_conseq (by sep_perm) (ih (by omega) fun j hj1 hj2 => ?_)
        by_cases hji : j = i
        · subst hji; exact heqi
        · exact heq_hi j (by omega) hj2
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp [envGet, Val.asBool, heqi]
        -- Enter Blk136
        d_env
        refine dragonWp_step (blkId := 136) rfl rfl ?_
        dsimp only [List.reverse, List.reverseAux]
        apply wpOps_nil_erased
        have hne_nat : (arrSv[i]'(by omega)).toNat ≠ (arrSc[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge : (arrSc[i]'(by omega)).toNat ≤ (arrSv[i]'(by omega)).toNat
        · have hlt_sc : sc < 2 * sv := by
            rw [← hvalSc, ← hvalSv]
            exact bigVal_lt_of_msb_lt harrSc harrSv (by omega)
              (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm)
              (Nat.lt_of_le_of_ne hge hne_nat.symm)
          have hle : sc ≤ 2 * sv := by omega
          simp only [hle, ↓reduceIte] at hpure hdlen
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge]) rfl ?_
          d_env
          refine dragonWp_conseq (by sep_perm)
            (dragon_blk137_ok (Pslots := ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz')) ∗
              ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗ Prest)
              hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hcur_len hcur_lt hdlen hpure hk_eq hreclaim_both)
        · have hlt_sv : 2 * sv < sc := by
            rw [← hvalSv, ← hvalSc]
            exact bigVal_lt_of_msb_lt harrSv harrSc (by omega)
              (fun j hj1 hj2 => heq_hi j (by omega) hj2)
              (Nat.lt_of_not_le hge)
          have hnot_le : ¬ (sc ≤ 2 * sv) := by omega
          simp only [hnot_le, ↓reduceIte] at hpure hdlen
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge]) rfl ?_
          d_env
          rw [← hcur_len]
          refine dragonWp_conseq ?_
            (dragon_blk141_ok (Pslots := ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz')) ∗
              ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗ Prest)
              hbase_bnd hsret_bnd hbufLen64 hdlen hpure hk_eq16 hreclaim_both)
          rw [hcur_len]; sep_perm
  -- Invoke hcmp at idx = mSz
  refine dragonWp_conseq (by sep_perm) (hcmp mSz (Nat.le_refl _) fun j hj1 hj2 => ?_)
  have hz1 : arrSv[j]'(by omega) = 0#32 := getElem_bigArr_zero hlimbs_len (by omega) hj2
  have hz2 : arrSc[j]'(by omega) = 0#32 := getElem_bigArr_zero rfl (by omega) hj2
  rw [hz1, hz2]

/-- `Blk131`: exit from digit loop when `low` holds — branches to `Blk141` when `!high`,
    or to `Blk132` (`2*sv` vs `sc` tie-breaker) when `high`. -/
theorem dragon_blk131_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {cur sv svSz sc : Nat} {k : Int} {kBv ordBv : BitVec 64}
    {high : Bool} {Prest : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hcur_len : digits.length = cur + 1)
    (hcur_lt : cur < bufLen)
    (hsvSz_pos : 1 ≤ svSz)
    (hsvSz_le : svSz ≤ 40)
    (hsc_lt : sc < 2 ^ 1280)
    (hord : (BitVec.ofNat 32 (if inclusive then 1 else 0)).sle ((ordBv.truncate 8).signExtend 32) = !high)
    (hdbl : high = true → 2 * sv < 2 ^ 1280)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      some (if high && decide (sc ≤ 2 * sv) then
              ((dragonRoundUp digits k).1, BitVec.ofInt 16 (dragonRoundUp digits k).2)
            else (digits, BitVec.ofInt 16 k)))
    (hdlen : (if high && decide (sc ≤ 2 * sv) then (dragonRoundUp digits k).1 else digits).length ≤ bufLen)
    (hk_eq : (kBv.truncate 32).truncate 16 = BitVec.ofInt 16 k)
    (hrest : Prest ⊢ |==> dragonOther6SlotsUninit (ab 0)) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
     Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
     Big32x40Own (ab 0 + 520#64) sc ∗
     Prest) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        131 [.int .w64 ordBv, .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
             .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
             .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
             .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length)] := by
  have hk_eq16 : kBv.truncate 16 = BitVec.ofInt 16 k := by
    have h : (kBv.truncate 32).truncate 16 = kBv.truncate 16 := by bv_solve
    rw [← h]; exact hk_eq
  refine dragonWp_step (blkId := 131) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  have htrunc_incl : (BitVec.ofNat 64 (if inclusive then 1 else 0)).truncate 32 =
      BitVec.ofNat 32 (if inclusive then 1 else 0) := by cases inclusive <;> decide
  cases high with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpure hdlen
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]
      rw [hord]; rfl
    d_env
    rw [← hcur_len]
    refine dragonWp_conseq ?_
      (dragon_blk141_ok (Pslots := Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗ Big32x40Own (ab 0 + 520#64) sc ∗ Prest)
        hbase_bnd hsret_bnd hbufLen64 hdlen hpure hk_eq16 (dragon_slots_uninit_of_raw_own hrest))
    rw [hcur_len]; sep_perm
  | true =>
    simp only [Bool.true_and, decide_eq_true_eq] at hpure hdlen
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]
      rw [hord]; rfl
    d_env
    exact dragon_blk132_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hcur_len hcur_lt
      hsvSz_pos hsvSz_le (hdbl rfl) hsc_lt hpure hdlen hk_eq hrest

end VerifiedLibraries.RustStd

end
