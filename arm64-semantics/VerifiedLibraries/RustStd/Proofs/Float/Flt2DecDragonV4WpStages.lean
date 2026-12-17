/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonLoops

/-!
# V4 `dragon::format_shortest` Digit-Extraction Stages (`Blk49..Blk91`)
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpStages`)

Internal proof module (privately imported by `Flt2DecDragonDigitLoop`): V4 WP proofs for the four
binary-search compare-and-subtract digit extraction stages in `dragon::format_shortest`:
- `dragon_stage8_ok` (`Blk49..Blk58 -> Blk59`): compare/subtract `8 * scale`
- `dragon_stage4_ok` (`Blk59..Blk69 -> Blk70`): compare/subtract `4 * scale`
- `dragon_stage2_ok` (`Blk70..Blk80 -> Blk81`): compare/subtract `2 * scale`
- `dragon_stage1_ok` (`Blk81..Blk91 -> Blk92`): compare/subtract `1 * scale`
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 FloatV4

/-! ## Pure BitVec & Stage-Invariant Helpers -/

theorem bv64_shl2_40 {m : Nat} (hm : m ≤ 40) :
    BitVec.ofNat 64 m <<< ((2#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (4 * m) := by
  rw [show ((2#64 : BitVec 64).toNat % 64) = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 4 * m < 2 ^ 64),
      Nat.shiftLeft_eq]
  have h4 : m * 2 ^ 2 = 4 * m := by omega
  rw [h4, Nat.mod_eq_of_lt (by omega)]

theorem bv64_addr_plus_4i_m4 (base : BitVec 64) (off i : Nat) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * (i + 1)) + 0xfffffffffffffffc#64 =
      base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * i) := by
  have h1 : BitVec.ofNat 64 (4 * (i + 1)) = BitVec.ofNat 64 (4 * i) + 4#64 := by
    rw [show 4 * (i + 1) = 4 * i + 4 by omega,
        show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add]
  rw [h1]; bv_omega

theorem bv64_addr_add4 (base : BitVec 64) (off i : Nat) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * i) + 4#64 =
      base + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * (i + 1)) := by
  have h1 : BitVec.ofNat 64 (4 * (i + 1)) = BitVec.ofNat 64 (4 * i) + 4#64 := by
    rw [show 4 * (i + 1) = 4 * i + 4 by omega,
        show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_ofNat_add]
  rw [h1]; bv_omega

theorem bv64_sub1_ofNat (r : Nat) :
    BitVec.ofNat 64 (r + 1) - 1#64 = BitVec.ofNat 64 r := by
  rw [show BitVec.ofNat 64 (r + 1) = BitVec.ofNat 64 r + 1#64 by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]]
  bv_omega

theorem dragon_sub_inv_step {a b c d x y z w p : Nat}
    (hinv : a + b = c + x * p)
    (hstep : d + y + x = z + w * 2 ^ 32) :
    (a + p * d) + (b + p * (y + 0)) = (c + p * (z + 0)) + w * (p * 2 ^ 32) := by
  have hm : p * (d + y + x) = p * (z + w * 2 ^ 32) := congrArg (p * ·) hstep
  simp only [Nat.mul_add, Nat.add_zero] at hm ⊢
  rw [show x * p = p * x from Nat.mul_comm _ _] at hinv
  rw [show w * (p * 2 ^ 32) = p * (w * 2 ^ 32) by rw [← Nat.mul_assoc, Nat.mul_comm w p, Nat.mul_assoc]]
  omega

theorem bv64_ofNat_ne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have ht : (BitVec.ofNat 64 n).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at ht; omega

theorem bv64_max_val_eq {a b : Nat} (ha : a ≤ 40) (hb : b ≤ 40) :
    (if (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a)
     then Val.int .w64 (BitVec.ofNat 64 a)
     else Val.int .w64 (BitVec.ofNat 64 b)) = Val.int .w64 (BitVec.ofNat 64 (max a b)) := by
  have h := bv64_max_ofNat_ugt ha hb
  rw [BitVec.ult]
  by_cases hc : (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 a).toNat
  · simp only [hc, decide_true, ↓reduceIte] at h ⊢; rw [h]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [h]

theorem dragon_sub_cIn_eq (nb : BitVec 64) :
    (1#32).ule (nb.truncate 32 &&& 1#32) = decide (1 ≤ (nb.truncate 32 &&& 0x1#32).toNat) := by
  rw [BitVec.ule]; rfl

theorem dragon_digit_or4 (d : Nat) (hd : d = 0 ∨ d = 8) :
    ((BitVec.ofNat 64 d).truncate 32 ||| 4#32).zeroExtend 64 = BitVec.ofNat 64 (d + 4) := by
  rcases hd with rfl | rfl <;> decide

theorem dragon_digit_add2 (d : Nat) (hd : d ≤ 12) :
    ((BitVec.ofNat 64 d).truncate 32 + 2#32).zeroExtend 64 = BitVec.ofNat 64 (d + 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem dragon_digit_add1 (d : Nat) (hd : d ≤ 14) :
    ((BitVec.ofNat 64 d).truncate 32 + 1#32).zeroExtend 64 = BitVec.ofNat 64 (d + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Shared argument list helpers for `Blk49`, `Blk59`, `Blk70`, `Blk81`, `Blk92`. -/
@[expose] def dragonBlk49Args (base bufPtr : BitVec 64) (inclusive : Bool) (bufLen sc cur svSz m8 : Nat) :
    List Val :=
  [.int .w64 (base + 180#64), .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64), .int .w64 (BitVec.ofNat 64 m8),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (base + 1408#64)]

@[expose] def dragonBlk59Args (base bufPtr : BitVec 64) (inclusive : Bool) (bufLen sc cur svSz d : Nat) :
    List Val :=
  [.int .w64 (base + 180#64), .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 d),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (base + 1408#64)]

@[expose] def dragonBlk70Args (base bufPtr : BitVec 64) (inclusive : Bool) (bufLen sc cur svSz d : Nat) :
    List Val :=
  [.int .w64 (base + 180#64), .int .w64 (BitVec.ofNat 64 svSz),
   .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64), .int .w64 (BitVec.ofNat 64 d),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (base + 1408#64)]

@[expose] def dragonBlk81Args (base bufPtr : BitVec 64) (inclusive : Bool) (bufLen sc cur svSz d : Nat) :
    List Val :=
  [.int .w64 (base + 180#64), .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 d),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (base + 1408#64)]

@[expose] def dragonBlk92Args (base bufPtr : BitVec 64) (inclusive : Bool) (bufLen sc cur svSz d : Nat) :
    List Val :=
  [.int .w64 (base + 180#64), .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64), .int .w64 (BitVec.ofNat 64 d),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (base + 1408#64)]

private theorem open_raw_own {ptr : BitVec 64} {v sz : Nat} :
    Big32x40RawOwn ptr v sz ⊢
      ∃ₛ limbs : List (BitVec 32),
        ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = sz ∧ sz ≤ 40 ∧ bigVal limbs = v⌝ ∗
        ptsTo ptr .full (bigBufBytes (limbs ++ List.replicate (40 - sz) 0#32) (BitVec.ofNat 64 sz)) := by
  unfold Big32x40RawOwn
  refine sepExists_mono fun limbs => ?_
  apply pure_sepConj_elim_left; rintro ⟨hb, hl, hs, hv⟩
  rw [dragon_raw_open_eq hl hs]
  exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) ⟨hb, hl, hs, hv⟩) Entails.rfl)

private theorem dragon_rw_to_raw_val {ptr : BitVec 64} {arr : List (BitVec 32)} {sz v : Nat}
    (hbnd : ptr.toNat + 168 ≤ 2 ^ 64) (harr : arr.length = 40) (hsz : sz ≤ 40)
    (hval : bigVal arr = v)
    (hzero : ∀ j, sz ≤ j → (hj : j < 40) → arr[j]'(by omega) = 0#32) :
    ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 sz)) ⊢ Big32x40RawOwn ptr v sz := by
  have h := dragon_rw_to_raw hbnd harr hsz hzero
  have ht := bigVal_take_eq_of_zero_hi harr hsz (Nat.le_refl 40) hzero
  rw [List.take_of_length_le (by omega : arr.length ≤ 40), hval] at ht
  rwa [← ht] at h

private theorem dragon_sub_finish_full {arrNext arrL arrR : List (BitVec 32)}
    {mSz lhsVal rhsVal : Nat} {nbOut : BitVec 64}
    (harrNext : arrNext.length = 40) (harrL : arrL.length = 40) (harrR : arrR.length = 40)
    (hmSz : mSz ≤ 40) (hvalL : bigVal arrL = lhsVal) (hvalR : bigVal arrR = rhsVal)
    (hle : rhsVal ≤ lhsVal)
    (hzeroNext : ∀ j, mSz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32)
    (hzeroL : ∀ j, mSz ≤ j → (hj : j < 40) → arrL[j]'(by omega) = 0#32)
    (hzeroR : ∀ j, mSz ≤ j → (hj : j < 40) → arrR[j]'(by omega) = 0#32)
    (hnb : nbOut = 0#64 ∨ nbOut = 1#64)
    (hinv : bigVal (arrNext.take mSz) + bigVal (arrR.take mSz) =
      bigVal (arrL.take mSz) + (1 - nbOut.toNat) * 2 ^ (32 * mSz)) :
    nbOut = 1#64 ∧ bigVal arrNext = lhsVal - rhsVal ∧
      (∀ j, mSz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32) := by
  have htkL : bigVal (arrL.take mSz) = lhsVal := by
    have h := bigVal_take_eq_of_zero_hi harrL hmSz (Nat.le_refl 40) hzeroL
    rw [List.take_of_length_le (by omega), hvalL] at h; exact h.symm
  have htkR : bigVal (arrR.take mSz) = rhsVal := by
    have h := bigVal_take_eq_of_zero_hi harrR hmSz (Nat.le_refl 40) hzeroR
    rw [List.take_of_length_le (by omega), hvalR] at h; exact h.symm
  rw [htkL, htkR] at hinv
  have ⟨h1, h2⟩ := dragon_sub_finish harrNext hmSz hnb hle hinv
  have htkN : bigVal (arrNext.take mSz) = bigVal arrNext := by
    have h := bigVal_take_eq_of_zero_hi harrNext hmSz (Nat.le_refl 40) hzeroNext
    rw [List.take_of_length_le (by omega)] at h; exact h.symm
  exact ⟨h1, htkN.symm.trans h2, hzeroNext⟩

private theorem bv64_ofNat_ne_one {n : Nat} (h1 : 2 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 1#64 := by
  intro h
  have ht : (BitVec.ofNat 64 n).toNat = 1 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at ht; omega

/-! ## Stage 8 (`Blk49..Blk58 -> Blk59`) -/

theorem dragon_stage8_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv svSz sc cur : Nat} {Pframe : SepProp}
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hsc_pos : 0 < sc) (hsc8_lt : 8 * sc < 2 ^ 1280)
    (hCont : ∀ (sv' svSz' d : Nat),
      1 ≤ svSz' → svSz' ≤ 40 →
      (sv' = (if 8 * sc ≤ sv then sv - 8 * sc else sv)) →
      (d = (if 8 * sc ≤ sv then 8 else 0)) →
      (Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗ Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          59 (dragonBlk59Args (ab 0) bufPtr inclusive bufLen sc cur svSz' d)) :
    (Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗ Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗ Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        49 (dragonBlk49Args (ab 0) bufPtr inclusive bufLen sc cur svSz
            (max (bigOfNat (8 * sc)).length svSz)) := by
  have hsc8_len_le : (bigOfNat (8 * sc)).length ≤ 40 :=
    bigOfNat_length_le_iff.mpr (by simpa using hsc8_lt)
  have hsc8_pos : 0 < 8 * sc := by omega
  have hsc8_len_pos : 1 ≤ (bigOfNat (8 * sc)).length := (bigOfNat_pos_bounds hsc8_pos).1
  let m8 := max (bigOfNat (8 * sc)).length svSz
  have hm8_le : m8 ≤ 40 := by omega
  have hm8_pos : 1 ≤ m8 := by omega
  refine dragonWp_conseq (Q :=
      (∃ₛ limbs : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      (⌜(ab 0 + 1040#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (8 * sc)).length ≤ 40⌝ ∗
       ptsTo (ab 0 + 1040#64) .full
         (bigBufBytes (bigOfNat (8 * sc) ++ List.replicate (40 - (bigOfNat (8 * sc)).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗ Pframe)) ?_ ?_
  · exact Entails.trans (sepConj_mono open_raw_own (sepConj_mono dragon_own_to_ptsTo Entails.rfl)) (by sep_perm)
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun limbs => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
      ⌜(ab 0 + 1040#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (8 * sc)).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 1040#64) .full
         (bigBufBytes (bigOfNat (8 * sc) ++ List.replicate (40 - (bigOfNat (8 * sc)).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗ Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sv, hlimbs_len, _, hlimbs_val⟩
  refine dragonWp_pure_left ?_
  rintro ⟨hb_sc8, _⟩
  let arrSv := limbs ++ List.replicate (40 - svSz) 0#32
  let arrSc8 := bigOfNat (8 * sc) ++ List.replicate (40 - (bigOfNat (8 * sc)).length) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlimbs_len]; omega
  have harrSc8 : arrSc8.length = 40 := by simp [arrSc8]; omega
  have hvalSv : bigVal arrSv = sv := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlimbs_val]
  have hvalSc8 : bigVal arrSc8 = 8 * sc := by
    simp only [arrSc8, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hclose_sc8 : ptsTo (ab 0 + 1040#64) .full (bigBufBytes arrSc8 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ⊢
      Big32x40Own (ab 0 + 1040#64) (8 * sc) :=
    dragon_ptsTo_bigBuf_to_own hb_sc8 hsc8_len_le
  -- Exit path `<` (Blk53 -> Blk59)
  have hlt_path : ¬ (8 * sc ≤ sv) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 1040#64) .full (bigBufBytes arrSc8 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          53 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
              .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (ab 0 + 1408#64)] := by
    intro hlt
    refine dragonWp_step (blkId := 53) rfl rfl ?_
    iterate 3 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ⊢
        Big32x40RawOwn (ab 0 + 16#64) sv svSz :=
      dragon_rw_to_raw_val hb_sv harrSv hsvSz_le hvalSv (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len hj1 hj2)
    refine dragonWp_conseq
      (sepConj_mono hclose_sv (sepConj_mono hclose_sc8 Entails.rfl))
      (hCont sv svSz 0 hsvSz_pos hsvSz_le (by simp [hlt]) (by simp [hlt]))
  -- Subtract path `≥` (Blk54..Blk58 -> Blk59)
  have hge_path : 8 * sc ≤ sv →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 1040#64) .full (bigBufBytes arrSc8 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          54 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 m8),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (ab 0 + 1408#64)] := by
    intro hge
    -- Blk58 continuation
    have hblk58 : ∀ (arr' : List (BitVec 32)) (harr' : arr'.length = 40),
        bigVal arr' = sv - 8 * sc →
        (∀ j, m8 ≤ j → (hj : j < 40) → arr'[j]'(by omega) = 0#32) →
        (ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 svSz)) ∗
         ptsTo (ab 0 + 1040#64) .full (bigBufBytes arrSc8 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
         Pframe) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            58 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 m8),
                .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                .int .w64 (BitVec.ofNat 64 cur),
                .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (ab 0 + 1408#64)] := by
      intro arr' harr' hval' hzero'
      refine dragonWp_step (blkId := 58) rfl rfl ?_
      d_pure; d_pure
      refine wp_store_big_size (base := ab 0 + 16#64) (arr := arr') (sz := BitVec.ofNat 64 svSz)
        (sz' := BitVec.ofNat 64 m8) harr'
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl)
        (by simp [envGet]) ?_
      apply wpOps_nil_erased
      refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      d_env
      have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 m8)) ⊢
          Big32x40RawOwn (ab 0 + 16#64) (sv - 8 * sc) m8 :=
        dragon_rw_to_raw_val hb_sv harr' hm8_le hval' hzero'
      refine dragonWp_conseq
        (sepConj_mono hclose_sv (sepConj_mono hclose_sc8 Entails.rfl))
        (hCont (sv - 8 * sc) m8 8 hm8_pos hm8_le (by simp [hge]) (by simp [hge]))
    -- Sub loop at Blk56 over rem = m8 - i down to 1
    have hsub : ∀ (rem : Nat), 1 ≤ rem → rem ≤ m8 →
        ∀ (arrCur : List (BitVec 32)) (nb : BitVec 64) (harrCur : arrCur.length = 40),
          (nb = 0#64 ∨ nb = 1#64) →
          (∀ j, m8 - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
          bigVal (arrCur.take (m8 - rem)) + bigVal (arrSc8.take (m8 - rem)) =
            bigVal (arrSv.take (m8 - rem)) + (1 - nb.toNat) * 2 ^ (32 * (m8 - rem)) →
          (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 svSz)) ∗
           ptsTo (ab 0 + 1040#64) .full (bigBufBytes arrSc8 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
           Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              56 [.int .w64 (ab 0 + 180#64), .int .w64 nb,
                  .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                  .int .w64 10#64, .int .w64 (ab 0 + 16#64),
                  .int .w64 (ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m8 - rem))),
                  .int .w64 (BitVec.ofNat 64 m8),
                  .int .w64 (ab 0 + 1040#64 + BitVec.ofNat 64 (4 * (m8 - rem))),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                  .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                  .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                  .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                  .int .w64 (BitVec.ofNat 64 rem), .int .w64 (BitVec.ofNat 64 cur),
                  .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur nb harrCur hnb htail hinv
        let i := m8 - (r + 1)
        have hi_lt : i < 40 := by omega
        have hi_eq : m8 - (r + 1) = i := rfl
        refine dragonWp_step (blkId := 56) rfl rfl ?_
        d_pure; d_pure
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 1040#64) (arr := arrSc8)
            (sz := BitVec.ofNat 64 (bigOfNat (8 * sc)).length) (i := i) harrSc8 hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrCur)
            (sz := BitVec.ofNat 64 svSz) (i := i) harrCur hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        iterate 17 d_pure
        have hstep := dragon_sub_step_v4 (arrCur[i]'(by omega)) (arrSc8[i]'(by omega)) nb hnb
        dsimp only at hstep
        rcases hstep with ⟨hnbOut, hstep_eq⟩
        let cIn : Bool := decide (1 ≤ (nb.truncate 32 &&& 0x1#32).toNat)
        let lo : BitVec 32 := evalAdc .w32 (arrCur[i]'(by omega)) (~~~(arrSc8[i]'(by omega))) cIn
        let nbOut : BitVec 64 := (if !evalAdcCarry .w32 (arrCur[i]'(by omega)) (~~~(arrSc8[i]'(by omega))) cIn then 0#32 else 1#32).zeroExtend 64
        have hcIn_eq : (1#32).ule (nb.truncate 32 &&& 1#32) = cIn := dragon_sub_cIn_eq nb
        refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 svSz) (i := i) (v := lo) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq])
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hcIn_eq]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        let arrNext := arrCur.set i lo
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
          exact htail j (by omega) hj2
        have hcur_eq_sv : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (by omega) hi_lt
        have hinvNext : bigVal (arrNext.take (i + 1)) + bigVal (arrSc8.take (i + 1)) =
            bigVal (arrSv.take (i + 1)) + (1 - nbOut.toNat) * 2 ^ (32 * (i + 1)) := by
          have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
            simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
          have ht_sc : arrSc8.take (i + 1) = arrSc8.take i ++ [arrSc8[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have ht_sv : arrSv.take (i + 1) = arrSv.take i ++ [arrSv[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [ht_next, ht_sc, ht_sv, bigVal_append, bigVal_append, bigVal_append,
              bigVal_cons, bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
          simp only [List.length_take, harrCur, harrSc8, harrSv, Nat.min_eq_left (by omega : i ≤ 40)]
          have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
            rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [hpow, ← hcur_eq_sv]
          exact dragon_sub_inv_step hinv hstep_eq
        cases r with
        | zero =>
          have hi_m : i + 1 = m8 := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]) rfl ?_
          d_env
          refine dragonWp_step (blkId := 57) rfl rfl ?_
          iterate 4 d_pure
          apply wpOps_nil_erased
          have hfin := dragon_sub_finish_full harrNext harrSv harrSc8 hm8_le hvalSv hvalSc8 hge
            (fun j hj1 hj2 => by rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero rfl (by omega) hj2)
            hnbOut (by rw [← hi_m]; exact hinvNext)
          rcases hfin with ⟨hnb1, hvalNext, hzeroNext⟩
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne, hcIn_eq]
            by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc8[i]'(by omega))).toNat + if cIn = true then 1 else 0
            · simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
            · exfalso
              dsimp only [cIn] at hle_c
              dsimp only [nbOut, evalAdcCarry, W.bits] at hnb1
              simp only [decide_eq_false hle_c] at hnb1
              exact absurd hnb1 (by decide)
          d_env
          exact hblk58 arrNext harrNext hvalNext hzeroNext
        | succ r' =>
          have hsub1 : BitVec.ofNat 64 (r' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r' + 1) :=
            bv64_sub1_ofNat (r' + 1)
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_ofNat_ne_one (by omega) (by omega)
          d_env
          have hstep_i : m8 - (r' + 1) = i + 1 := by omega
          have hlhs_add := bv64_addr_add4 (ab 0) 16 i
          have hrhs_add := bv64_addr_add4 (ab 0) 1040 i
          simp only [hcIn_eq, hsub1]
          rw [hlhs_add, hrhs_add, ← hstep_i]
          by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc8[i]'(by omega))).toNat + if cIn = true then 1 else 0
          · have hnb1 : nbOut = 1#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
            rw [hnb1] at hinvNext
            simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 1#64 harrNext (Or.inr rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
          · have hnb0 : nbOut = 0#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
            rw [hnb0] at hinvNext
            simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 0#64 harrNext (Or.inl rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    -- Blk54 -> Blk55 -> Blk56
    refine dragonWp_step (blkId := 54) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hm8_pos (by omega)
    d_env
    refine dragonWp_step (blkId := 55) rfl rfl ?_
    iterate 5 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have h0_sub : m8 - m8 = 0 := Nat.sub_self m8
    have h0_sv : ab 0 + BitVec.ofInt 64 16 = ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m8 - m8)) := by
      rw [h0_sub]; bv_omega
    have h0_sc : ab 0 + BitVec.ofInt 64 1040 = ab 0 + 1040#64 + BitVec.ofNat 64 (4 * (m8 - m8)) := by
      rw [h0_sub]; bv_omega
    rw [h0_sv, h0_sc]
    exact hsub m8 hm8_pos (Nat.le_refl _) arrSv 1#64 harrSv (Or.inr rfl)
      (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])
  -- Comparison loop at Blk50 (descending idx from m8 down to 0)
  have hcmp : ∀ (idx : Nat), idx ≤ m8 →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSv[j]'(by omega) = arrSc8[j]'(by omega)) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 1040#64) .full (bigBufBytes arrSc8 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          50 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 m8),
              .int .w64 (BitVec.ofNat 64 (4 * idx)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
              .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (ab 0 + 1408#64)] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSv = arrSc8 := List.ext_getElem (by omega) fun j hj1 _ => heq_all j (Nat.zero_le j) (by omega)
      have hge : 8 * sc ≤ sv := by rw [← hvalSv, ← hvalSc8, harr_eq]; exact Nat.le_refl _
      refine dragonWp_step (blkId := 50) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      exact hge_path hge
    | succ i ih =>
      intro hi_le heq_hi
      refine dragonWp_step (blkId := 50) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        exact bv64_ofNat_ne_zero (by omega) (by omega)
      d_env
      refine dragonWp_step (blkId := 51) rfl rfl ?_
      d_pure; d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 1040#64) (arr := arrSc8)
          (sz := BitVec.ofNat 64 (bigOfNat (8 * sc)).length) (i := i) harrSc8 (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_m4_shift (ab 0) 1040 i (by omega)) ?_)
      iterate 4 d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrSv)
          (sz := BitVec.ofNat 64 svSz) (i := i) harrSv (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_plus_4i_m4 (ab 0) 16 i) ?_)
      d_pure; d_pure
      apply wpOps_nil_erased
      by_cases heqi : arrSv[i]'(by omega) = arrSc8[i]'(by omega)
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        rw [bv64_4_succ_sub4 i (by omega)]
        exact ih (by omega) fun j hj1 hj2 => by
          by_cases hji : j = i
          · subst hji; exact heqi
          · exact heq_hi j (by omega) hj2
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 52) rfl rfl ?_
        dsimp only [List.reverse, List.reverseAux]
        apply wpOps_nil_erased
        have hne_nat : (arrSv[i]'(by omega)).toNat ≠ (arrSc8[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge_i : (arrSc8[i]'(by omega)).toNat ≤ (arrSv[i]'(by omega)).toNat
        · have hge : 8 * sc ≤ sv := by
            have hlt : 8 * sc < sv := by
              rw [← hvalSc8, ← hvalSv]
              exact bigVal_lt_of_msb_lt harrSc8 harrSv (by omega)
                (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm)
                (Nat.lt_of_le_of_ne hge_i hne_nat.symm)
            omega
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact hge_path hge
        · have hlt : ¬ (8 * sc ≤ sv) := by
            have hlt_sv : sv < 8 * sc := by
              rw [← hvalSv, ← hvalSc8]
              exact bigVal_lt_of_msb_lt harrSv harrSc8 (by omega)
                (fun j hj1 hj2 => heq_hi j (by omega) hj2)
                (Nat.lt_of_not_le hge_i)
            omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact hlt_path hlt
  -- Enter Blk49 -> Blk50
  unfold dragonBlk49Args
  refine dragonWp_step (blkId := 49) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hm8_le, BitVec.zero_or]
  exact hcmp m8 (Nat.le_refl _) fun j hj1 hj2 => by
    rw [getElem_bigArr_zero hlimbs_len (by omega) hj2, getElem_bigArr_zero rfl (by omega) hj2]

/-! ## Stage 4 (`Blk59..Blk69 -> Blk70`) -/

theorem dragon_stage4_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv svSz sc cur d : Nat} {Pframe : SepProp}
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hd : d = 0 ∨ d = 8)
    (hsc_pos : 0 < sc) (hsc4_lt : 4 * sc < 2 ^ 1280)
    (hCont : ∀ (sv' svSz' d' : Nat),
      1 ≤ svSz' → svSz' ≤ 40 →
      (sv' = (if 4 * sc ≤ sv then sv - 4 * sc else sv)) →
      (d' = (if 4 * sc ≤ sv then d + 4 else d)) →
      (Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗ Big32x40Own (ab 0 + 864#64) (4 * sc) ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          70 (dragonBlk70Args (ab 0) bufPtr inclusive bufLen sc cur svSz' d')) :
    (Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗ Big32x40Own (ab 0 + 864#64) (4 * sc) ∗ Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        59 (dragonBlk59Args (ab 0) bufPtr inclusive bufLen sc cur svSz d) := by
  have hsc4_len_le : (bigOfNat (4 * sc)).length ≤ 40 :=
    bigOfNat_length_le_iff.mpr (by simpa using hsc4_lt)
  have hsc4_pos : 0 < 4 * sc := by omega
  have hsc4_len_pos : 1 ≤ (bigOfNat (4 * sc)).length := (bigOfNat_pos_bounds hsc4_pos).1
  let m4 := max (bigOfNat (4 * sc)).length svSz
  have hm4_le : m4 ≤ 40 := by omega
  have hm4_pos : 1 ≤ m4 := by omega
  refine dragonWp_conseq (Q :=
      (∃ₛ limbs : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      (⌜(ab 0 + 864#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (4 * sc)).length ≤ 40⌝ ∗
       ptsTo (ab 0 + 864#64) .full
         (bigBufBytes (bigOfNat (4 * sc) ++ List.replicate (40 - (bigOfNat (4 * sc)).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗ Pframe)) ?_ ?_
  · exact Entails.trans (sepConj_mono open_raw_own (sepConj_mono dragon_own_to_ptsTo Entails.rfl)) (by sep_perm)
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun limbs => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
      ⌜(ab 0 + 864#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (4 * sc)).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 864#64) .full
         (bigBufBytes (bigOfNat (4 * sc) ++ List.replicate (40 - (bigOfNat (4 * sc)).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗ Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sv, hlimbs_len, _, hlimbs_val⟩
  refine dragonWp_pure_left ?_
  rintro ⟨hb_sc4, _⟩
  let arrSv := limbs ++ List.replicate (40 - svSz) 0#32
  let arrSc4 := bigOfNat (4 * sc) ++ List.replicate (40 - (bigOfNat (4 * sc)).length) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlimbs_len]; omega
  have harrSc4 : arrSc4.length = 40 := by simp [arrSc4]; omega
  have hvalSv : bigVal arrSv = sv := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlimbs_val]
  have hvalSc4 : bigVal arrSc4 = 4 * sc := by
    simp only [arrSc4, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hclose_sc4 : ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ⊢
      Big32x40Own (ab 0 + 864#64) (4 * sc) :=
    dragon_ptsTo_bigBuf_to_own hb_sc4 hsc4_len_le
  -- Exit path `<` (Blk64 -> Blk70)
  have hlt_path : ¬ (4 * sc ≤ sv) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          64 (dragonBlk59Args (ab 0) bufPtr inclusive bufLen sc cur svSz d) := by
    intro hlt
    unfold dragonBlk59Args
    refine dragonWp_step (blkId := 64) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ⊢
        Big32x40RawOwn (ab 0 + 16#64) sv svSz :=
      dragon_rw_to_raw_val hb_sv harrSv hsvSz_le hvalSv (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len hj1 hj2)
    refine dragonWp_conseq
      (sepConj_mono hclose_sv (sepConj_mono hclose_sc4 Entails.rfl))
      (hCont sv svSz d hsvSz_pos hsvSz_le (by simp [hlt]) (by simp [hlt]))
  -- Subtract path `≥` (Blk65..Blk69 -> Blk70)
  have hge_path : 4 * sc ≤ sv →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          65 (dragonBlk70Args (ab 0) bufPtr inclusive bufLen sc cur m4 d) := by
    intro hge
    have hblk69 : ∀ (arr' : List (BitVec 32)) (harr' : arr'.length = 40),
        bigVal arr' = sv - 4 * sc →
        (∀ j, m4 ≤ j → (hj : j < 40) → arr'[j]'(by omega) = 0#32) →
        (ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 svSz)) ∗
         ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗
         Pframe) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            69 (dragonBlk70Args (ab 0) bufPtr inclusive bufLen sc cur m4 d) := by
      intro arr' harr' hval' hzero'
      unfold dragonBlk70Args
      refine dragonWp_step (blkId := 69) rfl rfl ?_
      iterate 5 d_pure
      refine wp_store_big_size (base := ab 0 + 16#64) (arr := arr') (sz := BitVec.ofNat 64 svSz)
        (sz' := BitVec.ofNat 64 m4) harr'
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl)
        (by simp [envGet]) ?_
      apply wpOps_nil_erased
      refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      d_env
      rw [dragon_digit_or4 d hd]
      have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 m4)) ⊢
          Big32x40RawOwn (ab 0 + 16#64) (sv - 4 * sc) m4 :=
        dragon_rw_to_raw_val hb_sv harr' hm4_le hval' hzero'
      refine dragonWp_conseq
        (sepConj_mono hclose_sv (sepConj_mono hclose_sc4 Entails.rfl))
        (hCont (sv - 4 * sc) m4 (d + 4) hm4_pos hm4_le (by simp [hge]) (by simp [hge]))
    have hsub : ∀ (rem : Nat), 1 ≤ rem → rem ≤ m4 →
        ∀ (arrCur : List (BitVec 32)) (nb : BitVec 64) (harrCur : arrCur.length = 40),
          (nb = 0#64 ∨ nb = 1#64) →
          (∀ j, m4 - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
          bigVal (arrCur.take (m4 - rem)) + bigVal (arrSc4.take (m4 - rem)) =
            bigVal (arrSv.take (m4 - rem)) + (1 - nb.toNat) * 2 ^ (32 * (m4 - rem)) →
          (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 svSz)) ∗
           ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗
           Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              67 [.int .w64 (ab 0 + 180#64), .int .w64 (BitVec.ofNat 64 m4),
                  .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                  .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 nb,
                  .int .w64 (ab 0 + 864#64 + BitVec.ofNat 64 (4 * (m4 - rem))),
                  .int .w64 (BitVec.ofNat 64 d),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                  .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                  .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                  .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                  .int .w64 (BitVec.ofNat 64 rem), .int .w64 (BitVec.ofNat 64 cur),
                  .int .w64 (ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m4 - rem))),
                  .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur nb harrCur hnb htail hinv
        let i := m4 - (r + 1)
        have hi_lt : i < 40 := by omega
        have hi_eq : m4 - (r + 1) = i := rfl
        refine dragonWp_step (blkId := 67) rfl rfl ?_
        d_pure; d_pure
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 864#64) (arr := arrSc4)
            (sz := BitVec.ofNat 64 (bigOfNat (4 * sc)).length) (i := i) harrSc4 hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrCur)
            (sz := BitVec.ofNat 64 svSz) (i := i) harrCur hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        iterate 17 d_pure
        have hstep := dragon_sub_step_v4 (arrCur[i]'(by omega)) (arrSc4[i]'(by omega)) nb hnb
        dsimp only at hstep
        rcases hstep with ⟨hnbOut, hstep_eq⟩
        let cIn : Bool := decide (1 ≤ (nb.truncate 32 &&& 0x1#32).toNat)
        let lo : BitVec 32 := evalAdc .w32 (arrCur[i]'(by omega)) (~~~(arrSc4[i]'(by omega))) cIn
        let nbOut : BitVec 64 := (if !evalAdcCarry .w32 (arrCur[i]'(by omega)) (~~~(arrSc4[i]'(by omega))) cIn then 0#32 else 1#32).zeroExtend 64
        have hcIn_eq : (1#32).ule (nb.truncate 32 &&& 1#32) = cIn := dragon_sub_cIn_eq nb
        refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 svSz) (i := i) (v := lo) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq])
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hcIn_eq]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        let arrNext := arrCur.set i lo
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
          exact htail j (by omega) hj2
        have hcur_eq_sv : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (by omega) hi_lt
        have hinvNext : bigVal (arrNext.take (i + 1)) + bigVal (arrSc4.take (i + 1)) =
            bigVal (arrSv.take (i + 1)) + (1 - nbOut.toNat) * 2 ^ (32 * (i + 1)) := by
          have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
            simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
          have ht_sc : arrSc4.take (i + 1) = arrSc4.take i ++ [arrSc4[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have ht_sv : arrSv.take (i + 1) = arrSv.take i ++ [arrSv[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [ht_next, ht_sc, ht_sv, bigVal_append, bigVal_append, bigVal_append,
              bigVal_cons, bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
          simp only [List.length_take, harrCur, harrSc4, harrSv, Nat.min_eq_left (by omega : i ≤ 40)]
          have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
            rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [hpow, ← hcur_eq_sv]
          exact dragon_sub_inv_step hinv hstep_eq
        cases r with
        | zero =>
          have hi_m : i + 1 = m4 := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]) rfl ?_
          d_env
          refine dragonWp_step (blkId := 68) rfl rfl ?_
          iterate 4 d_pure
          apply wpOps_nil_erased
          have hfin := dragon_sub_finish_full harrNext harrSv harrSc4 hm4_le hvalSv hvalSc4 hge
            (fun j hj1 hj2 => by rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero rfl (by omega) hj2)
            hnbOut (by rw [← hi_m]; exact hinvNext)
          rcases hfin with ⟨hnb1, hvalNext, hzeroNext⟩
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne, hcIn_eq]
            by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc4[i]'(by omega))).toNat + if cIn = true then 1 else 0
            · simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
            · exfalso
              dsimp only [cIn] at hle_c
              dsimp only [nbOut, evalAdcCarry, W.bits] at hnb1
              simp only [decide_eq_false hle_c] at hnb1
              exact absurd hnb1 (by decide)
          d_env
          exact hblk69 arrNext harrNext hvalNext hzeroNext
        | succ r' =>
          have hsub1 : BitVec.ofNat 64 (r' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r' + 1) :=
            bv64_sub1_ofNat (r' + 1)
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_ofNat_ne_one (by omega) (by omega)
          d_env
          have hstep_i : m4 - (r' + 1) = i + 1 := by omega
          have hlhs_add := bv64_addr_add4 (ab 0) 16 i
          have hrhs_add := bv64_addr_add4 (ab 0) 864 i
          simp only [hcIn_eq, hsub1]
          rw [hlhs_add, hrhs_add, ← hstep_i]
          by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc4[i]'(by omega))).toNat + if cIn = true then 1 else 0
          · have hnb1 : nbOut = 1#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
            rw [hnb1] at hinvNext
            simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 1#64 harrNext (Or.inr rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
          · have hnb0 : nbOut = 0#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
            rw [hnb0] at hinvNext
            simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 0#64 harrNext (Or.inl rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    unfold dragonBlk70Args
    refine dragonWp_step (blkId := 65) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hm4_pos (by omega)
    d_env
    refine dragonWp_step (blkId := 66) rfl rfl ?_
    iterate 5 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have h0_sub : m4 - m4 = 0 := Nat.sub_self m4
    have h0_sv : ab 0 + BitVec.ofInt 64 16 = ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m4 - m4)) := by
      rw [h0_sub]; bv_omega
    have h0_sc : ab 0 + BitVec.ofInt 64 864 = ab 0 + 864#64 + BitVec.ofNat 64 (4 * (m4 - m4)) := by
      rw [h0_sub]; bv_omega
    rw [h0_sv, h0_sc]
    exact hsub m4 hm4_pos (Nat.le_refl _) arrSv 1#64 harrSv (Or.inr rfl)
      (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])
  -- Comparison loop at Blk61 (descending idx from m4 down to 0)
  have hcmp : ∀ (idx : Nat), idx ≤ m4 →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSv[j]'(by omega) = arrSc4[j]'(by omega)) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          61 [.int .w64 (ab 0 + 180#64), .int .w64 (BitVec.ofNat 64 m4),
              .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 (4 * idx)),
              .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 d),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (ab 0 + 1408#64)] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSv = arrSc4 := List.ext_getElem (by omega) fun j hj1 _ => heq_all j (Nat.zero_le j) (by omega)
      have hge : 4 * sc ≤ sv := by rw [← hvalSv, ← hvalSc4, harr_eq]; exact Nat.le_refl _
      refine dragonWp_step (blkId := 61) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      exact hge_path hge
    | succ i ih =>
      intro hi_le heq_hi
      refine dragonWp_step (blkId := 61) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        exact bv64_ofNat_ne_zero (by omega) (by omega)
      d_env
      refine dragonWp_step (blkId := 62) rfl rfl ?_
      d_pure; d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 864#64) (arr := arrSc4)
          (sz := BitVec.ofNat 64 (bigOfNat (4 * sc)).length) (i := i) harrSc4 (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_m4_shift (ab 0) 864 i (by omega)) ?_)
      iterate 4 d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrSv)
          (sz := BitVec.ofNat 64 svSz) (i := i) harrSv (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_plus_4i_m4 (ab 0) 16 i) ?_)
      d_pure; d_pure
      apply wpOps_nil_erased
      by_cases heqi : arrSv[i]'(by omega) = arrSc4[i]'(by omega)
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        rw [bv64_4_succ_sub4 i (by omega)]
        exact ih (by omega) fun j hj1 hj2 => by
          by_cases hji : j = i
          · subst hji; exact heqi
          · exact heq_hi j (by omega) hj2
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 63) rfl rfl ?_
        dsimp only [List.reverse, List.reverseAux]
        apply wpOps_nil_erased
        have hne_nat : (arrSv[i]'(by omega)).toNat ≠ (arrSc4[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge_i : (arrSc4[i]'(by omega)).toNat ≤ (arrSv[i]'(by omega)).toNat
        · have hge : 4 * sc ≤ sv := by
            have hlt : 4 * sc < sv := by
              rw [← hvalSc4, ← hvalSv]
              exact bigVal_lt_of_msb_lt harrSc4 harrSv (by omega)
                (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm)
                (Nat.lt_of_le_of_ne hge_i hne_nat.symm)
            omega
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact hge_path hge
        · have hlt : ¬ (4 * sc ≤ sv) := by
            have hlt_sv : sv < 4 * sc := by
              rw [← hvalSv, ← hvalSc4]
              exact bigVal_lt_of_msb_lt harrSv harrSc4 (by omega)
                (fun j hj1 hj2 => heq_hi j (by omega) hj2)
                (Nat.lt_of_not_le hge_i)
            omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact hlt_path hlt
  -- Enter Blk59 -> Blk60 -> Blk61
  unfold dragonBlk59Args
  refine dragonWp_step (blkId := 59) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  have hmax := bv64_max_val_eq hsc4_len_le hsvSz_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m4 < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  refine dragonWp_step (blkId := 60) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hm4_le]
  exact hcmp m4 (Nat.le_refl _) fun j hj1 hj2 => by
    rw [getElem_bigArr_zero hlimbs_len (by omega) hj2, getElem_bigArr_zero rfl (by omega) hj2]

/-! ## Stage 2 (`Blk70..Blk80 -> Blk81`) -/

theorem dragon_stage2_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv svSz sc cur d : Nat} {Pframe : SepProp}
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hd : d ≤ 12)
    (hsc_pos : 0 < sc) (hsc2_lt : 2 * sc < 2 ^ 1280)
    (hCont : ∀ (sv' svSz' d' : Nat),
      1 ≤ svSz' → svSz' ≤ 40 →
      (sv' = (if 2 * sc ≤ sv then sv - 2 * sc else sv)) →
      (d' = (if 2 * sc ≤ sv then d + 2 else d)) →
      (Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗ Big32x40Own (ab 0 + 688#64) (2 * sc) ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          81 (dragonBlk81Args (ab 0) bufPtr inclusive bufLen sc cur svSz' d')) :
    (Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗ Big32x40Own (ab 0 + 688#64) (2 * sc) ∗ Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        70 (dragonBlk70Args (ab 0) bufPtr inclusive bufLen sc cur svSz d) := by
  have hsc2_len_le : (bigOfNat (2 * sc)).length ≤ 40 :=
    bigOfNat_length_le_iff.mpr (by simpa using hsc2_lt)
  have hsc2_pos : 0 < 2 * sc := by omega
  have hsc2_len_pos : 1 ≤ (bigOfNat (2 * sc)).length := (bigOfNat_pos_bounds hsc2_pos).1
  let m2 := max (bigOfNat (2 * sc)).length svSz
  have hm2_le : m2 ≤ 40 := by omega
  have hm2_pos : 1 ≤ m2 := by omega
  refine dragonWp_conseq (Q :=
      (∃ₛ limbs : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      (⌜(ab 0 + 688#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (2 * sc)).length ≤ 40⌝ ∗
       ptsTo (ab 0 + 688#64) .full
         (bigBufBytes (bigOfNat (2 * sc) ++ List.replicate (40 - (bigOfNat (2 * sc)).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗ Pframe)) ?_ ?_
  · exact Entails.trans (sepConj_mono open_raw_own (sepConj_mono dragon_own_to_ptsTo Entails.rfl)) (by sep_perm)
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun limbs => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
      ⌜(ab 0 + 688#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (2 * sc)).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 688#64) .full
         (bigBufBytes (bigOfNat (2 * sc) ++ List.replicate (40 - (bigOfNat (2 * sc)).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗ Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sv, hlimbs_len, _, hlimbs_val⟩
  refine dragonWp_pure_left ?_
  rintro ⟨hb_sc2, _⟩
  let arrSv := limbs ++ List.replicate (40 - svSz) 0#32
  let arrSc2 := bigOfNat (2 * sc) ++ List.replicate (40 - (bigOfNat (2 * sc)).length) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlimbs_len]; omega
  have harrSc2 : arrSc2.length = 40 := by simp [arrSc2]; omega
  have hvalSv : bigVal arrSv = sv := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlimbs_val]
  have hvalSc2 : bigVal arrSc2 = 2 * sc := by
    simp only [arrSc2, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hclose_sc2 : ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ⊢
      Big32x40Own (ab 0 + 688#64) (2 * sc) :=
    dragon_ptsTo_bigBuf_to_own hb_sc2 hsc2_len_le
  -- Exit path `<` (Blk75 -> Blk81)
  have hlt_path : ¬ (2 * sc ≤ sv) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          75 (dragonBlk70Args (ab 0) bufPtr inclusive bufLen sc cur svSz d) := by
    intro hlt
    unfold dragonBlk70Args
    refine dragonWp_step (blkId := 75) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ⊢
        Big32x40RawOwn (ab 0 + 16#64) sv svSz :=
      dragon_rw_to_raw_val hb_sv harrSv hsvSz_le hvalSv (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len hj1 hj2)
    refine dragonWp_conseq
      (sepConj_mono hclose_sv (sepConj_mono hclose_sc2 Entails.rfl))
      (hCont sv svSz d hsvSz_pos hsvSz_le (by simp [hlt]) (by simp [hlt]))
  -- Subtract path `≥` (Blk76..Blk80 -> Blk81)
  have hge_path : 2 * sc ≤ sv →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          76 (dragonBlk81Args (ab 0) bufPtr inclusive bufLen sc cur m2 d) := by
    intro hge
    have hblk80 : ∀ (arr' : List (BitVec 32)) (harr' : arr'.length = 40),
        bigVal arr' = sv - 2 * sc →
        (∀ j, m2 ≤ j → (hj : j < 40) → arr'[j]'(by omega) = 0#32) →
        (ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 svSz)) ∗
         ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗
         Pframe) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            80 (dragonBlk81Args (ab 0) bufPtr inclusive bufLen sc cur m2 d) := by
      intro arr' harr' hval' hzero'
      unfold dragonBlk81Args
      refine dragonWp_step (blkId := 80) rfl rfl ?_
      iterate 5 d_pure
      refine wp_store_big_size (base := ab 0 + 16#64) (arr := arr') (sz := BitVec.ofNat 64 svSz)
        (sz' := BitVec.ofNat 64 m2) harr'
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl)
        (by simp [envGet]) ?_
      apply wpOps_nil_erased
      refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      d_env
      rw [dragon_digit_add2 d hd]
      have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 m2)) ⊢
          Big32x40RawOwn (ab 0 + 16#64) (sv - 2 * sc) m2 :=
        dragon_rw_to_raw_val hb_sv harr' hm2_le hval' hzero'
      refine dragonWp_conseq
        (sepConj_mono hclose_sv (sepConj_mono hclose_sc2 Entails.rfl))
        (hCont (sv - 2 * sc) m2 (d + 2) hm2_pos hm2_le (by simp [hge]) (by simp [hge]))
    have hsub : ∀ (rem : Nat), 1 ≤ rem → rem ≤ m2 →
        ∀ (arrCur : List (BitVec 32)) (nb : BitVec 64) (harrCur : arrCur.length = 40),
          (nb = 0#64 ∨ nb = 1#64) →
          (∀ j, m2 - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
          bigVal (arrCur.take (m2 - rem)) + bigVal (arrSc2.take (m2 - rem)) =
            bigVal (arrSv.take (m2 - rem)) + (1 - nb.toNat) * 2 ^ (32 * (m2 - rem)) →
          (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 svSz)) ∗
           ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗
           Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              78 [.int .w64 (ab 0 + 180#64),
                  .int .w64 (ab 0 + 688#64 + BitVec.ofNat 64 (4 * (m2 - rem))),
                  .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                  .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 nb,
                  .int .w64 (BitVec.ofNat 64 m2), .int .w64 (BitVec.ofNat 64 d),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                  .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                  .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                  .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                  .int .w64 (BitVec.ofNat 64 rem), .int .w64 (BitVec.ofNat 64 cur),
                  .int .w64 (ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m2 - rem))),
                  .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur nb harrCur hnb htail hinv
        let i := m2 - (r + 1)
        have hi_lt : i < 40 := by omega
        have hi_eq : m2 - (r + 1) = i := rfl
        refine dragonWp_step (blkId := 78) rfl rfl ?_
        d_pure; d_pure
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 688#64) (arr := arrSc2)
            (sz := BitVec.ofNat 64 (bigOfNat (2 * sc)).length) (i := i) harrSc2 hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrCur)
            (sz := BitVec.ofNat 64 svSz) (i := i) harrCur hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        iterate 17 d_pure
        have hstep := dragon_sub_step_v4 (arrCur[i]'(by omega)) (arrSc2[i]'(by omega)) nb hnb
        dsimp only at hstep
        rcases hstep with ⟨hnbOut, hstep_eq⟩
        let cIn : Bool := decide (1 ≤ (nb.truncate 32 &&& 0x1#32).toNat)
        let lo : BitVec 32 := evalAdc .w32 (arrCur[i]'(by omega)) (~~~(arrSc2[i]'(by omega))) cIn
        let nbOut : BitVec 64 := (if !evalAdcCarry .w32 (arrCur[i]'(by omega)) (~~~(arrSc2[i]'(by omega))) cIn then 0#32 else 1#32).zeroExtend 64
        have hcIn_eq : (1#32).ule (nb.truncate 32 &&& 1#32) = cIn := dragon_sub_cIn_eq nb
        refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 svSz) (i := i) (v := lo) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq])
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hcIn_eq]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        let arrNext := arrCur.set i lo
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
          exact htail j (by omega) hj2
        have hcur_eq_sv : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (by omega) hi_lt
        have hinvNext : bigVal (arrNext.take (i + 1)) + bigVal (arrSc2.take (i + 1)) =
            bigVal (arrSv.take (i + 1)) + (1 - nbOut.toNat) * 2 ^ (32 * (i + 1)) := by
          have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
            simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
          have ht_sc : arrSc2.take (i + 1) = arrSc2.take i ++ [arrSc2[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have ht_sv : arrSv.take (i + 1) = arrSv.take i ++ [arrSv[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [ht_next, ht_sc, ht_sv, bigVal_append, bigVal_append, bigVal_append,
              bigVal_cons, bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
          simp only [List.length_take, harrCur, harrSc2, harrSv, Nat.min_eq_left (by omega : i ≤ 40)]
          have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
            rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [hpow, ← hcur_eq_sv]
          exact dragon_sub_inv_step hinv hstep_eq
        cases r with
        | zero =>
          have hi_m : i + 1 = m2 := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]) rfl ?_
          d_env
          refine dragonWp_step (blkId := 79) rfl rfl ?_
          iterate 4 d_pure
          apply wpOps_nil_erased
          have hfin := dragon_sub_finish_full harrNext harrSv harrSc2 hm2_le hvalSv hvalSc2 hge
            (fun j hj1 hj2 => by rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero rfl (by omega) hj2)
            hnbOut (by rw [← hi_m]; exact hinvNext)
          rcases hfin with ⟨hnb1, hvalNext, hzeroNext⟩
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne, hcIn_eq]
            by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc2[i]'(by omega))).toNat + if cIn = true then 1 else 0
            · simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
            · exfalso
              dsimp only [cIn] at hle_c
              dsimp only [nbOut, evalAdcCarry, W.bits] at hnb1
              simp only [decide_eq_false hle_c] at hnb1
              exact absurd hnb1 (by decide)
          d_env
          exact hblk80 arrNext harrNext hvalNext hzeroNext
        | succ r' =>
          have hsub1 : BitVec.ofNat 64 (r' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r' + 1) :=
            bv64_sub1_ofNat (r' + 1)
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_ofNat_ne_one (by omega) (by omega)
          d_env
          have hstep_i : m2 - (r' + 1) = i + 1 := by omega
          have hlhs_add := bv64_addr_add4 (ab 0) 16 i
          have hrhs_add := bv64_addr_add4 (ab 0) 688 i
          simp only [hcIn_eq, hsub1]
          rw [hlhs_add, hrhs_add, ← hstep_i]
          by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc2[i]'(by omega))).toNat + if cIn = true then 1 else 0
          · have hnb1 : nbOut = 1#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
            rw [hnb1] at hinvNext
            simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 1#64 harrNext (Or.inr rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
          · have hnb0 : nbOut = 0#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
            rw [hnb0] at hinvNext
            simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 0#64 harrNext (Or.inl rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    unfold dragonBlk81Args
    refine dragonWp_step (blkId := 76) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hm2_pos (by omega)
    d_env
    refine dragonWp_step (blkId := 77) rfl rfl ?_
    iterate 5 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have h0_sub : m2 - m2 = 0 := Nat.sub_self m2
    have h0_sv : ab 0 + BitVec.ofInt 64 16 = ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m2 - m2)) := by
      rw [h0_sub]; bv_omega
    have h0_sc : ab 0 + BitVec.ofInt 64 688 = ab 0 + 688#64 + BitVec.ofNat 64 (4 * (m2 - m2)) := by
      rw [h0_sub]; bv_omega
    rw [h0_sv, h0_sc]
    exact hsub m2 hm2_pos (Nat.le_refl _) arrSv 1#64 harrSv (Or.inr rfl)
      (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])
  -- Comparison loop at Blk72 (descending idx from m2 down to 0)
  have hcmp : ∀ (idx : Nat), idx ≤ m2 →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSv[j]'(by omega) = arrSc2[j]'(by omega)) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          72 [.int .w64 (ab 0 + 180#64), .int .w64 (BitVec.ofNat 64 svSz),
              .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 (4 * idx)),
              .int .w64 (BitVec.ofNat 64 m2), .int .w64 (BitVec.ofNat 64 d),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (ab 0 + 1408#64)] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSv = arrSc2 := List.ext_getElem (by omega) fun j hj1 _ => heq_all j (Nat.zero_le j) (by omega)
      have hge : 2 * sc ≤ sv := by rw [← hvalSv, ← hvalSc2, harr_eq]; exact Nat.le_refl _
      refine dragonWp_step (blkId := 72) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      exact hge_path hge
    | succ i ih =>
      intro hi_le heq_hi
      refine dragonWp_step (blkId := 72) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        exact bv64_ofNat_ne_zero (by omega) (by omega)
      d_env
      refine dragonWp_step (blkId := 73) rfl rfl ?_
      d_pure; d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 688#64) (arr := arrSc2)
          (sz := BitVec.ofNat 64 (bigOfNat (2 * sc)).length) (i := i) harrSc2 (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_m4_shift (ab 0) 688 i (by omega)) ?_)
      iterate 4 d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrSv)
          (sz := BitVec.ofNat 64 svSz) (i := i) harrSv (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_plus_4i_m4 (ab 0) 16 i) ?_)
      d_pure; d_pure
      apply wpOps_nil_erased
      by_cases heqi : arrSv[i]'(by omega) = arrSc2[i]'(by omega)
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        rw [bv64_4_succ_sub4 i (by omega)]
        exact ih (by omega) fun j hj1 hj2 => by
          by_cases hji : j = i
          · subst hji; exact heqi
          · exact heq_hi j (by omega) hj2
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 74) rfl rfl ?_
        dsimp only [List.reverse, List.reverseAux]
        apply wpOps_nil_erased
        have hne_nat : (arrSv[i]'(by omega)).toNat ≠ (arrSc2[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge_i : (arrSc2[i]'(by omega)).toNat ≤ (arrSv[i]'(by omega)).toNat
        · have hge : 2 * sc ≤ sv := by
            have hlt : 2 * sc < sv := by
              rw [← hvalSc2, ← hvalSv]
              exact bigVal_lt_of_msb_lt harrSc2 harrSv (by omega)
                (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm)
                (Nat.lt_of_le_of_ne hge_i hne_nat.symm)
            omega
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact hge_path hge
        · have hlt : ¬ (2 * sc ≤ sv) := by
            have hlt_sv : sv < 2 * sc := by
              rw [← hvalSv, ← hvalSc2]
              exact bigVal_lt_of_msb_lt harrSv harrSc2 (by omega)
                (fun j hj1 hj2 => heq_hi j (by omega) hj2)
                (Nat.lt_of_not_le hge_i)
            omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact hlt_path hlt
  -- Enter Blk70 -> Blk71 -> Blk72
  unfold dragonBlk70Args
  refine dragonWp_step (blkId := 70) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  have hmax := bv64_max_val_eq hsc2_len_le hsvSz_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  refine dragonWp_step (blkId := 71) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hm2_le]
  exact hcmp m2 (Nat.le_refl _) fun j hj1 hj2 => by
    rw [getElem_bigArr_zero hlimbs_len (by omega) hj2, getElem_bigArr_zero rfl (by omega) hj2]

/-! ## Stage 1 (`Blk81..Blk91 -> Blk92`) -/

theorem dragon_stage1_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv svSz sc cur d : Nat} {Pframe : SepProp}
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hd : d ≤ 14)
    (hsc_pos : 0 < sc) (hsc_lt : sc < 2 ^ 1280)
    (hCont : ∀ (sv' svSz' d' : Nat),
      1 ≤ svSz' → svSz' ≤ 40 →
      (sv' = (if sc ≤ sv then sv - sc else sv)) →
      (d' = (if sc ≤ sv then d + 1 else d)) →
      (Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗ Big32x40Own (ab 0 + 520#64) sc ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          92 (dragonBlk92Args (ab 0) bufPtr inclusive bufLen sc cur svSz' d')) :
    (Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗ Big32x40Own (ab 0 + 520#64) sc ∗ Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        81 (dragonBlk81Args (ab 0) bufPtr inclusive bufLen sc cur svSz d) := by
  have hsc_len_le : (bigOfNat sc).length ≤ 40 :=
    bigOfNat_length_le_iff.mpr (by simpa using hsc_lt)
  have hsc_len_pos : 1 ≤ (bigOfNat sc).length := (bigOfNat_pos_bounds hsc_pos).1
  let m1 := max (bigOfNat sc).length svSz
  have hm1_le : m1 ≤ 40 := by omega
  have hm1_pos : 1 ≤ m1 := by omega
  refine dragonWp_conseq (Q :=
      (∃ₛ limbs : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      (⌜(ab 0 + 520#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat sc).length ≤ 40⌝ ∗
       ptsTo (ab 0 + 520#64) .full
         (bigBufBytes (bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat sc).length)) ∗ Pframe)) ?_ ?_
  · exact Entails.trans (sepConj_mono open_raw_own (sepConj_mono dragon_own_to_ptsTo Entails.rfl)) (by sep_perm)
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun limbs => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = svSz ∧ svSz ≤ 40 ∧ bigVal limbs = sv⌝ ∗
      ⌜(ab 0 + 520#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat sc).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes (limbs ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 520#64) .full
         (bigBufBytes (bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat sc).length)) ∗ Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sv, hlimbs_len, _, hlimbs_val⟩
  refine dragonWp_pure_left ?_
  rintro ⟨hb_sc, _⟩
  let arrSv := limbs ++ List.replicate (40 - svSz) 0#32
  let arrSc := bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlimbs_len]; omega
  have harrSc : arrSc.length = 40 := by simp [arrSc]; omega
  have hvalSv : bigVal arrSv = sv := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlimbs_val]
  have hvalSc : bigVal arrSc = sc := by
    simp only [arrSc, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hclose_sc : ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ⊢
      Big32x40Own (ab 0 + 520#64) sc :=
    dragon_ptsTo_bigBuf_to_own hb_sc hsc_len_le
  -- Exit path `<` (Blk86 -> Blk92)
  have hlt_path : ¬ (sc ≤ sv) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          86 (dragonBlk81Args (ab 0) bufPtr inclusive bufLen sc cur svSz d) := by
    intro hlt
    unfold dragonBlk81Args
    refine dragonWp_step (blkId := 86) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ⊢
        Big32x40RawOwn (ab 0 + 16#64) sv svSz :=
      dragon_rw_to_raw_val hb_sv harrSv hsvSz_le hvalSv (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len hj1 hj2)
    refine dragonWp_conseq
      (sepConj_mono hclose_sv (sepConj_mono hclose_sc Entails.rfl))
      (hCont sv svSz d hsvSz_pos hsvSz_le (by simp [hlt]) (by simp [hlt]))
  -- Subtract path `≥` (Blk87..Blk91 -> Blk92)
  have hge_path : sc ≤ sv →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          87 (dragonBlk92Args (ab 0) bufPtr inclusive bufLen sc cur m1 d) := by
    intro hge
    have hblk91 : ∀ (arr' : List (BitVec 32)) (harr' : arr'.length = 40),
        bigVal arr' = sv - sc →
        (∀ j, m1 ≤ j → (hj : j < 40) → arr'[j]'(by omega) = 0#32) →
        (ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 svSz)) ∗
         ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
         Pframe) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            91 (dragonBlk92Args (ab 0) bufPtr inclusive bufLen sc cur m1 d) := by
      intro arr' harr' hval' hzero'
      unfold dragonBlk92Args
      refine dragonWp_step (blkId := 91) rfl rfl ?_
      iterate 5 d_pure
      refine wp_store_big_size (base := ab 0 + 16#64) (arr := arr') (sz := BitVec.ofNat 64 svSz)
        (sz' := BitVec.ofNat 64 m1) harr'
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl)
        (by simp [envGet]) ?_
      apply wpOps_nil_erased
      refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      d_env
      rw [dragon_digit_add1 d hd]
      have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arr' (BitVec.ofNat 64 m1)) ⊢
          Big32x40RawOwn (ab 0 + 16#64) (sv - sc) m1 :=
        dragon_rw_to_raw_val hb_sv harr' hm1_le hval' hzero'
      refine dragonWp_conseq
        (sepConj_mono hclose_sv (sepConj_mono hclose_sc Entails.rfl))
        (hCont (sv - sc) m1 (d + 1) hm1_pos hm1_le (by simp [hge]) (by simp [hge]))
    have hsub : ∀ (rem : Nat), 1 ≤ rem → rem ≤ m1 →
        ∀ (arrCur : List (BitVec 32)) (nb : BitVec 64) (harrCur : arrCur.length = 40),
          (nb = 0#64 ∨ nb = 1#64) →
          (∀ j, m1 - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
          bigVal (arrCur.take (m1 - rem)) + bigVal (arrSc.take (m1 - rem)) =
            bigVal (arrSv.take (m1 - rem)) + (1 - nb.toNat) * 2 ^ (32 * (m1 - rem)) →
          (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 svSz)) ∗
           ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
           Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              89 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64),
                  .int .w64 (ab 0 + 516#64), .int .w64 10#64, .int .w64 (ab 0 + 16#64),
                  .int .w64 nb, .int .w64 (ab 0 + 520#64 + BitVec.ofNat 64 (4 * (m1 - rem))),
                  .int .w64 (BitVec.ofNat 64 d),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                  .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                  .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                  .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                  .int .w64 (BitVec.ofNat 64 rem), .int .w64 (BitVec.ofNat 64 cur),
                  .int .w64 (ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m1 - rem))),
                  .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
                  .int .w64 (BitVec.ofNat 64 m1), .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur nb harrCur hnb htail hinv
        let i := m1 - (r + 1)
        have hi_lt : i < 40 := by omega
        have hi_eq : m1 - (r + 1) = i := rfl
        refine dragonWp_step (blkId := 89) rfl rfl ?_
        d_pure; d_pure
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 520#64) (arr := arrSc)
            (sz := BitVec.ofNat 64 (bigOfNat sc).length) (i := i) harrSc hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        refine wpOps_conseq (by sep_perm)
          (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrCur)
            (sz := BitVec.ofNat 64 svSz) (i := i) harrCur hi_lt
            (by simp [envGet, Val.as64, hi_eq]) ?_)
        iterate 17 d_pure
        have hstep := dragon_sub_step_v4 (arrCur[i]'(by omega)) (arrSc[i]'(by omega)) nb hnb
        dsimp only at hstep
        rcases hstep with ⟨hnbOut, hstep_eq⟩
        let cIn : Bool := decide (1 ≤ (nb.truncate 32 &&& 0x1#32).toNat)
        let lo : BitVec 32 := evalAdc .w32 (arrCur[i]'(by omega)) (~~~(arrSc[i]'(by omega))) cIn
        let nbOut : BitVec 64 := (if !evalAdcCarry .w32 (arrCur[i]'(by omega)) (~~~(arrSc[i]'(by omega))) cIn then 0#32 else 1#32).zeroExtend 64
        have hcIn_eq : (1#32).ule (nb.truncate 32 &&& 1#32) = cIn := dragon_sub_cIn_eq nb
        refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 svSz) (i := i) (v := lo) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq])
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hcIn_eq]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        let arrNext := arrCur.set i lo
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
          exact htail j (by omega) hj2
        have hcur_eq_sv : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (by omega) hi_lt
        have hinvNext : bigVal (arrNext.take (i + 1)) + bigVal (arrSc.take (i + 1)) =
            bigVal (arrSv.take (i + 1)) + (1 - nbOut.toNat) * 2 ^ (32 * (i + 1)) := by
          have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
            simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
          have ht_sc : arrSc.take (i + 1) = arrSc.take i ++ [arrSc[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have ht_sv : arrSv.take (i + 1) = arrSv.take i ++ [arrSv[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [ht_next, ht_sc, ht_sv, bigVal_append, bigVal_append, bigVal_append,
              bigVal_cons, bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
          simp only [List.length_take, harrCur, harrSc, harrSv, Nat.min_eq_left (by omega : i ≤ 40)]
          have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
            rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [hpow, ← hcur_eq_sv]
          exact dragon_sub_inv_step hinv hstep_eq
        cases r with
        | zero =>
          have hi_m : i + 1 = m1 := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]) rfl ?_
          d_env
          refine dragonWp_step (blkId := 90) rfl rfl ?_
          iterate 4 d_pure
          apply wpOps_nil_erased
          have hfin := dragon_sub_finish_full harrNext harrSv harrSc hm1_le hvalSv hvalSc hge
            (fun j hj1 hj2 => by rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero hlimbs_len (by omega) hj2)
            (fun j hj1 hj2 => getElem_bigArr_zero rfl (by omega) hj2)
            hnbOut (by rw [← hi_m]; exact hinvNext)
          rcases hfin with ⟨hnb1, hvalNext, hzeroNext⟩
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne, hcIn_eq]
            by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc[i]'(by omega))).toNat + if cIn = true then 1 else 0
            · simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
            · exfalso
              dsimp only [cIn] at hle_c
              dsimp only [nbOut, evalAdcCarry, W.bits] at hnb1
              simp only [decide_eq_false hle_c] at hnb1
              exact absurd hnb1 (by decide)
          d_env
          exact hblk91 arrNext harrNext hvalNext hzeroNext
        | succ r' =>
          have hsub1 : BitVec.ofNat 64 (r' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r' + 1) :=
            bv64_sub1_ofNat (r' + 1)
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_ofNat_ne_one (by omega) (by omega)
          d_env
          have hstep_i : m1 - (r' + 1) = i + 1 := by omega
          have hlhs_add := bv64_addr_add4 (ab 0) 16 i
          have hrhs_add := bv64_addr_add4 (ab 0) 520 i
          simp only [hcIn_eq, hsub1]
          rw [hlhs_add, hrhs_add, ← hstep_i]
          by_cases hle_c : 2 ^ 32 ≤ (arrCur[i]'(by omega)).toNat + (~~~(arrSc[i]'(by omega))).toNat + if cIn = true then 1 else 0
          · have hnb1 : nbOut = 1#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
            rw [hnb1] at hinvNext
            simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 1#64 harrNext (Or.inr rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
          · have hnb0 : nbOut = 0#64 := by dsimp only [nbOut, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
            rw [hnb0] at hinvNext
            simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]
            exact ih (by omega) (by omega) arrNext 0#64 harrNext (Or.inl rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    unfold dragonBlk92Args
    refine dragonWp_step (blkId := 87) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hm1_pos (by omega)
    d_env
    refine dragonWp_step (blkId := 88) rfl rfl ?_
    iterate 5 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [BitVec.zero_or]
    have h0_sub : m1 - m1 = 0 := Nat.sub_self m1
    have h0_sv : ab 0 + BitVec.ofInt 64 16 = ab 0 + 16#64 + BitVec.ofNat 64 (4 * (m1 - m1)) := by
      rw [h0_sub]; bv_omega
    have h0_sc : ab 0 + BitVec.ofInt 64 520 = ab 0 + 520#64 + BitVec.ofNat 64 (4 * (m1 - m1)) := by
      rw [h0_sub]; bv_omega
    rw [h0_sv, h0_sc]
    exact hsub m1 hm1_pos (Nat.le_refl _) arrSv 1#64 harrSv (Or.inr rfl)
      (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])
  -- Comparison loop at Blk83 (descending idx from m1 down to 0)
  have hcmp : ∀ (idx : Nat), idx ≤ m1 →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSv[j]'(by omega) = arrSc[j]'(by omega)) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          83 [.int .w64 (ab 0 + 180#64), .int .w64 (BitVec.ofNat 64 (4 * idx)),
              .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64),
              .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 d),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
              .int .w64 (BitVec.ofNat 64 m1), .int .w64 (ab 0 + 1408#64)] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSv = arrSc := List.ext_getElem (by omega) fun j hj1 _ => heq_all j (Nat.zero_le j) (by omega)
      have hge : sc ≤ sv := by rw [← hvalSv, ← hvalSc, harr_eq]; exact Nat.le_refl _
      refine dragonWp_step (blkId := 83) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      exact hge_path hge
    | succ i ih =>
      intro hi_le heq_hi
      refine dragonWp_step (blkId := 83) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        exact bv64_ofNat_ne_zero (by omega) (by omega)
      d_env
      refine dragonWp_step (blkId := 84) rfl rfl ?_
      iterate 6 d_pure
      refine wp_load_big_limb (base := ab 0 + 16#64) (arr := arrSv)
        (sz := BitVec.ofNat 64 svSz) (i := i) harrSv (by omega)
        (by simp only [envGet, List.getD_cons_zero, Val.as64]
            exact bv64_addr_plus_4i_m4 (ab 0) 16 i) ?_
      d_pure; d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 520#64) (arr := arrSc)
          (sz := BitVec.ofNat 64 (bigOfNat sc).length) (i := i) harrSc (by omega)
          (by simp only [envGet, List.getD_cons_zero, Val.as64]
              exact bv64_addr_plus_4i_m4 (ab 0) 520 i) ?_)
      d_pure; d_pure
      apply wpOps_nil_erased
      by_cases heqi : arrSv[i]'(by omega) = arrSc[i]'(by omega)
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        rw [bv64_4_succ_sub4 i (by omega)]
        refine dragonWp_conseq (by sep_perm) (ih (by omega) fun j hj1 hj2 => by
          by_cases hji : j = i
          · subst hji; exact heqi
          · exact heq_hi j (by omega) hj2)
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 85) rfl rfl ?_
        dsimp only [List.reverse, List.reverseAux]
        apply wpOps_nil_erased
        have hne_nat : (arrSv[i]'(by omega)).toNat ≠ (arrSc[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge_i : (arrSc[i]'(by omega)).toNat ≤ (arrSv[i]'(by omega)).toNat
        · have hge : sc ≤ sv := by
            have hlt : sc < sv := by
              rw [← hvalSc, ← hvalSv]
              exact bigVal_lt_of_msb_lt harrSc harrSv (by omega)
                (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm)
                (Nat.lt_of_le_of_ne hge_i hne_nat.symm)
            omega
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact dragonWp_conseq (by sep_perm) (hge_path hge)
        · have hlt : ¬ (sc ≤ sv) := by
            have hlt_sv : sv < sc := by
              rw [← hvalSv, ← hvalSc]
              exact bigVal_lt_of_msb_lt harrSv harrSc (by omega)
                (fun j hj1 hj2 => heq_hi j (by omega) hj2)
                (Nat.lt_of_not_le hge_i)
            omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool, BitVec.ule, hge_i]) rfl ?_
          d_env
          exact dragonWp_conseq (by sep_perm) (hlt_path hlt)
  -- Enter Blk81 -> Blk82 -> Blk83
  unfold dragonBlk81Args
  refine dragonWp_step (blkId := 81) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  have hmax := bv64_max_val_eq hsc_len_le hsvSz_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m1 < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  refine dragonWp_step (blkId := 82) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hm1_le]
  exact hcmp m1 (Nat.le_refl _) fun j hj1 hj2 => by
    rw [getElem_bigArr_zero hlimbs_len (by omega) hj2, getElem_bigArr_zero rfl (by omega) hj2]

end VerifiedLibraries.RustStd

end
