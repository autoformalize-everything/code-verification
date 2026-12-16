/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpBody

/-!
# `dragon::format_shortest` V4 Digit-Extraction Loop (`Blk49..Blk131`)
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonDigitLoop`)

Internal proof module (privately imported by `Flt2DecDragonScale` and `Flt2DecDragon`):
- `dragon_blk92_to_99_ok`: ASCII digit write (`Blk92..Blk93`) and descending `sv'` vs `sml`
  comparison (`Blk94..Blk98 -> Blk99`).
- `dragon_blk106_to_111_ok`: `upper.size` store (`Blk106`) and descending `sc` vs `upper`
  comparison (`Blk107..Blk110 -> Blk111`).
- `dragon_main_loop_ok`: complete inductive V4 WP proof at `Blk49` over `DragonLoopSafe`,
  composing the four digit stages (`Flt2DecDragonV4WpStages`), digit store + comparisons,
  `upper := sv' + smh` + `×10` (`Flt2DecDragonV4WpBody`), and the exit/round-up tails
  (`Flt2DecDragonLoops`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 FloatV4

private theorem open_raw_own_digit {ptr : BitVec 64} {v sz : Nat} :
    Big32x40RawOwn ptr v sz ⊢
      ∃ₛ limbs : List (BitVec 32),
        ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = sz ∧ sz ≤ 40 ∧ bigVal limbs = v⌝ ∗
        ptsTo ptr .full (bigBufBytes (limbs ++ List.replicate (40 - sz) 0#32) (BitVec.ofNat 64 sz)) := by
  unfold Big32x40RawOwn
  refine sepExists_mono fun limbs => ?_
  apply pure_sepConj_elim_left; rintro ⟨hb, hl, hs, hv⟩
  rw [dragon_raw_open_eq hl hs]
  exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) ⟨hb, hl, hs, hv⟩) Entails.rfl)

private theorem dragon_rw_to_raw_val_digit {ptr : BitVec 64} {arr : List (BitVec 32)} {sz v : Nat}
    (hbnd : ptr.toNat + 168 ≤ 2 ^ 64) (harr : arr.length = 40) (hsz : sz ≤ 40)
    (hval : bigVal arr = v)
    (hzero : ∀ j, sz ≤ j → (hj : j < 40) → arr[j]'(by omega) = 0#32) :
    ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 sz)) ⊢ Big32x40RawOwn ptr v sz := by
  have h := dragon_rw_to_raw hbnd harr hsz hzero
  have ht := bigVal_take_eq_of_zero_hi harr hsz (Nat.le_refl 40) hzero
  rw [List.take_of_length_le (by omega : arr.length ≤ 40), hval] at ht
  rwa [← ht] at h

private theorem dragon_ascii_digit_eq {d : Nat} (hd : d ≤ 15) :
    ((BitVec.ofNat 64 d).truncate 32 + 0x30#32).truncate 8 = BitVec.ofNat 8 (0x30 + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : d + 48 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : d + 48 < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : 48 + d < 2 ^ 8)]
  omega

private theorem bv64_ne_of_lt {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h
  have ht : (BitVec.ofNat 64 a).toNat = (BitVec.ofNat 64 b).toNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at ht
  omega

private theorem bv64_cur_add1 (cur : Nat) :
    BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
  bv_omega

/-! ## 1. `Blk92..Blk98 -> Blk99`: Write ASCII Digit and Compare `sv'` vs `sml` -/

theorem dragon_blk92_to_99_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {digits : List (BitVec 8)} {sc cur d sv svSz sml smlSz : Nat} {Pframe : SepProp}
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hcur_lt : cur < bufLen)
    (hd_le : d ≤ 15)
    (hdigits_len : digits.length = cur)
    (hsvSz_le : svSz ≤ 40) (hsmlSz_le : smlSz ≤ 40)
    (hCont : ∀ (lowOrd : BitVec 64),
      ((sv < sml → lowOrd = 0xffffffff#64) ∧
       (sv = sml → lowOrd = 0#64) ∧
       (sml < sv → lowOrd = 1#64)) →
      (ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          99 (dragonBlk99Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz lowOrd)) :
    (ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
     Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
     Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
     Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        92 (dragonBlk92Args (ab 0) bufPtr inclusive bufLen sc cur svSz d) := by
  refine dragonWp_conseq (Q :=
      (∃ₛ lSv : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      ((∃ₛ lSml : List (BitVec 32),
        ⌜(ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 ∧ lSml.length = smlSz ∧ smlSz ≤ 40 ∧ bigVal lSml = sml⌝ ∗
        ptsTo (ab 0 + 184#64) .full (bigBufBytes (lSml ++ List.replicate (40 - smlSz) 0#32) (BitVec.ofNat 64 smlSz))) ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
       Pframe)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (sepConj_mono open_raw_own_digit (sepConj_mono open_raw_own_digit Entails.rfl))
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun lSv => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
      ((∃ₛ lSml : List (BitVec 32),
        ⌜(ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 ∧ lSml.length = smlSz ∧ smlSz ≤ 40 ∧ bigVal lSml = sml⌝ ∗
        ptsTo (ab 0 + 184#64) .full (bigBufBytes (lSml ++ List.replicate (40 - smlSz) 0#32) (BitVec.ofNat 64 smlSz))) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
       Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sv, hlSv_len, _, hlSv_val⟩
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun lSml => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 ∧ lSml.length = smlSz ∧ smlSz ≤ 40 ∧ bigVal lSml = sml⌝ ∗
      (ptsTo (ab 0 + 184#64) .full (bigBufBytes (lSml ++ List.replicate (40 - smlSz) 0#32) (BitVec.ofNat 64 smlSz)) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
       Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sml, hlSml_len, _, hlSml_val⟩
  let arrSv := lSv ++ List.replicate (40 - svSz) 0#32
  let arrSml := lSml ++ List.replicate (40 - smlSz) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlSv_len]; omega
  have harrSml : arrSml.length = 40 := by simp [arrSml, hlSml_len]; omega
  have hvalSv : bigVal arrSv = sv := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlSv_val]
  have hvalSml : bigVal arrSml = sml := by
    simp only [arrSml, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlSml_val]
  let mLow := max smlSz svSz
  have hmLow_le : mLow ≤ 40 := by omega
  have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ⊢
      Big32x40RawOwn (ab 0 + 16#64) sv svSz :=
    dragon_rw_to_raw_val_digit hb_sv harrSv hsvSz_le hvalSv (fun j hj1 hj2 => getElem_bigArr_zero hlSv_len hj1 hj2)
  have hclose_sml : ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ⊢
      Big32x40RawOwn (ab 0 + 184#64) sml smlSz :=
    dragon_rw_to_raw_val_digit hb_sml harrSml hsmlSz_le hvalSml (fun j hj1 hj2 => getElem_bigArr_zero hlSml_len hj1 hj2)
  -- Step Blk92: cur == bufLen is false
  unfold dragonBlk92Args
  refine dragonWp_step (blkId := 92) rfl rfl ?_
  d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
    exact bv64_ne_of_lt hcur_lt hbufLen64
  d_env
  -- Step Blk93: load smlSz, store ASCII digit at bufPtr + cur, compute mLow = max smlSz svSz
  refine dragonWp_step (blkId := 93) rfl rfl ?_
  d_pure
  refine wp_load_big_size (base := ab 0 + 184#64) (arr := arrSml) (sz := BitVec.ofNat 64 smlSz) harrSml
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  iterate 5 d_pure
  -- Split ptsToUninit (bufPtr + cur) (bufLen - cur) into 1 + (bufLen - (cur + 1))
  have hbuf_split :
      ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ⊢
        ptsToUninit (bufPtr + BitVec.ofNat 64 cur) 1 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) := by
    have hcur_eq : bufLen - cur = 1 + (bufLen - (cur + 1)) := by omega
    have hadd_eq : bufPtr + BitVec.ofNat 64 cur + BitVec.ofNat 64 1 = bufPtr + BitVec.ofNat 64 (cur + 1) := by
      bv_omega
    have hcur_bnd : (bufPtr + BitVec.ofNat 64 cur).toNat + (1 + (bufLen - (cur + 1))) ≤ 2 ^ 64 := by
      have hc64 : (BitVec.ofNat 64 cur).toNat = cur := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      bv_omega
    rw [hcur_eq, ← hadd_eq]
    exact Entails.of_eq (ptsToUninit_add (by omega : 1 + (bufLen - (cur + 1)) ≤ 2 ^ 64))
  refine wpOps_conseq (Q :=
      ptsToUninit (bufPtr + BitVec.ofNat 64 cur) 1 ∗
      (ptsTo bufPtr .full digits ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       Pframe)) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hbuf_split Entails.rfl) (by sep_perm))
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w8 1 0 _ _ _ _ (bufPtr + BitVec.ofNat 64 cur)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]) ?_
  have hbyte_eq : Val.encodeLE .w8 (Val.int .w8 (((BitVec.ofNat 64 d).truncate 32 + 0x30#32).truncate 8)) =
      [BitVec.ofNat 8 (0x30 + d)] := by
    rw [dragon_ascii_digit_eq hd_le]; rfl
  have hbuf_join :
      ptsTo (bufPtr + BitVec.ofNat 64 cur) .full
        (Val.encodeLE .w8 (Val.int .w8 (((BitVec.ofNat 64 d).truncate 32 + 0x30#32).truncate 8))) ∗
      ptsTo bufPtr .full digits ⊢
        ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) := by
    rw [hbyte_eq]
    have h := ptsTo_append (addr := bufPtr) (dq := .full)
      (bs1 := digits) (bs2 := [BitVec.ofNat 8 (0x30 + d)])
      (by simp [hdigits_len]; omega)
    rw [hdigits_len] at h
    exact Entails.trans (by sep_perm) (Entails.of_eq h.symm)
  refine wpOps_conseq (Q :=
      ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
      ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ∗
      ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
      Pframe) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hbuf_join Entails.rfl) (by sep_perm))
  iterate 4 d_pure
  apply wpOps_nil_erased
  have hmax := bv64_max_val_eq hsmlSz_le hsvSz_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mLow < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  -- Step Blk94 -> Blk95
  refine dragonWp_step (blkId := 94) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hmLow_le, bv64_cur_add1]
  -- Comparison loop at Blk95..Blk98 (descending idx from mLow down to 0)
  have hcmp : ∀ (idx : Nat), idx ≤ mLow →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSv[j]'(by omega) = arrSml[j]'(by omega)) →
      (ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          95 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 smlSz),
              .int .w64 (BitVec.ofNat 64 (4 * idx)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
              .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (ab 0 + 1408#64)] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSv = arrSml := List.ext_getElem (by omega) fun j hj1 _ => heq_all j (Nat.zero_le j) (by omega)
      have heq_val : sv = sml := by rw [← hvalSv, ← hvalSml, harr_eq]
      refine dragonWp_step (blkId := 95) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      refine dragonWp_step (blkId := 98) rfl rfl ?_
      d_pure
      apply wpOps_nil_erased
      refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      d_env
      refine dragonWp_conseq ?_ (hCont 0#64 ⟨fun h => by omega, fun _ => rfl, fun h => by omega⟩)
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hclose_sv (sepConj_mono hclose_sml Entails.rfl)) (by sep_perm))
    | succ i ih =>
      intro hi_le heq_hi
      have hi_lt : i < 40 := by omega
      refine dragonWp_step (blkId := 95) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        exact bv64_ofNat_ne_zero (by omega) (by omega)
      d_env
      refine dragonWp_step (blkId := 96) rfl rfl ?_
      d_pure; d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 184#64) (arr := arrSml) (sz := BitVec.ofNat 64 smlSz)
          (i := i) harrSml hi_lt
          (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
      iterate 4 d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 16#64) (arr := arrSv) (sz := BitVec.ofNat 64 svSz)
          (i := i) harrSv hi_lt
          (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
      d_pure; d_pure
      apply wpOps_nil_erased
      by_cases heqi : arrSv[i]'(by omega) = arrSml[i]'(by omega)
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        rw [bv64_4_succ_sub4 i (by omega)]
        refine dragonWp_conseq (by sep_perm) (ih (by omega) fun j hj1 hj2 => ?_)
        by_cases hji : j = i
        · subst hji; exact heqi
        · exact heq_hi j (by omega) hj2
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 97) rfl rfl ?_
        iterate 9 d_pure
        apply wpOps_nil_erased
        refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
        d_env
        have hne_nat : (arrSv[i]'(by omega)).toNat ≠ (arrSml[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge : (arrSml[i]'(by omega)).toNat ≤ (arrSv[i]'(by omega)).toNat
        · have hlt_sml : sml < sv := by
            rw [← hvalSml, ← hvalSv]
            exact bigVal_lt_of_msb_lt harrSml harrSv hi_lt
              (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm) (Nat.lt_of_le_of_ne hge hne_nat.symm)
          have hule : (arrSml[i]'(by omega)).ule (arrSv[i]'(by omega)) = true := by simp [BitVec.ule, hge]
          have hbeq : (arrSv[i]'(by omega) == arrSml[i]'(by omega)) = false := beq_false_of_ne heqi
          simp only [hule, hbeq, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
                  ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ∗
                  ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
                  Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              99 (dragonBlk99Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz 1#64)
          refine dragonWp_conseq ?_ (hCont 1#64 ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩)
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hclose_sv (sepConj_mono hclose_sml Entails.rfl)) (by sep_perm))
        · have hlt_sv : sv < sml := by
            rw [← hvalSv, ← hvalSml]
            exact bigVal_lt_of_msb_lt harrSv harrSml hi_lt
              (fun j hj1 hj2 => heq_hi j (by omega) hj2) (Nat.lt_of_not_le hge)
          have hule : (arrSml[i]'(by omega)).ule (arrSv[i]'(by omega)) = false := by simp [BitVec.ule, hge]
          have hbeq : (arrSv[i]'(by omega) == arrSml[i]'(by omega)) = false := beq_false_of_ne heqi
          simp only [hule, Bool.false_eq_true, ↓reduceIte]
          change (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ∗
                  ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ∗
                  ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
                  Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              99 (dragonBlk99Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz 0xffffffff#64)
          refine dragonWp_conseq ?_ (hCont 0xffffffff#64 ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩)
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hclose_sv (sepConj_mono hclose_sml Entails.rfl)) (by sep_perm))
  exact hcmp mLow (Nat.le_refl _) fun j hj1 hj2 => by
    rw [getElem_bigArr_zero hlSv_len (by omega) hj2, getElem_bigArr_zero hlSml_len (by omega) hj2]

/-! ## 2. `Blk106..Blk110 -> Blk111`: Store `upper.size` and Compare `sc` vs `upper` -/

@[expose] def dragonBlk111Args (base bufPtr : BitVec 64) (inclusive : Bool)
    (bufLen sc cur svSz smlSz smhSz : Nat) (highOrd lowOrd : BitVec 64) : List Val :=
  [.int .w64 (base + 180#64), .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64), .int .w64 (BitVec.ofNat 64 smlSz),
   .int .w64 highOrd,
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 smhSz),
   .int .w64 (base + 1408#64), .int .w64 lowOrd]

theorem dragon_blk106_to_111_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sc cur svSz smlSz smhSz upSz upperVal : Nat} {upArr : List (BitVec 32)}
    {lowOrd : BitVec 64} {Pframe : SepProp}
    (hsc_lt : sc < 2 ^ 1280)
    (hupArr : upArr.length = 40)
    (hupSz_le : upSz ≤ 40)
    (hupVal : bigVal upArr = upperVal)
    (hupZero : ∀ j, upSz ≤ j → (hj : j < 40) → upArr[j]'(by omega) = 0#32)
    (hCont : ∀ (highOrd : BitVec 64),
      ((sc < upperVal → highOrd = 0xffffffff#64) ∧
       (sc = upperVal → highOrd = 0#64) ∧
       (upperVal < sc → highOrd = 1#64)) →
      (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ∗
       Big32x40Own (ab 0 + 520#64) sc ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          111 (dragonBlk111Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz smhSz highOrd lowOrd)) :
    (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 svSz)) ∗
     Big32x40Own (ab 0 + 520#64) sc ∗
     Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        106 (dragonBlk106Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz smhSz upSz lowOrd) := by
  have hsc_len_le : (bigOfNat sc).length ≤ 40 :=
    bigOfNat_length_le_iff.mpr (by simpa using hsc_lt)
  let mHigh := max upSz (bigOfNat sc).length
  have hmHigh_le : mHigh ≤ 40 := by omega
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 520#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat sc).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 520#64) .full
         (bigBufBytes (bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32)
           (BitVec.ofNat 64 (bigOfNat sc).length)) ∗ Pframe)) ?_ ?_
  · exact Entails.trans (sepConj_mono Entails.rfl (sepConj_mono dragon_own_to_ptsTo Entails.rfl)) (by sep_perm)
  refine dragonWp_pure_left ?_
  rintro ⟨hb_sc, _⟩
  let arrSc := bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32
  have harrSc : arrSc.length = 40 := by simp [arrSc]; omega
  have hvalSc : bigVal arrSc = sc := by
    simp only [arrSc, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hclose_sc : ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ⊢
      Big32x40Own (ab 0 + 520#64) sc :=
    dragon_ptsTo_bigBuf_to_own hb_sc hsc_len_le
  -- Step Blk106: store upSz at upper + 160, compute mHigh = max upSz scSz
  unfold dragonBlk106Args
  refine dragonWp_step (blkId := 106) rfl rfl ?_
  d_pure; d_pure
  refine wp_store_big_size (base := ab 0 + 1216#64) (arr := upArr)
    (sz := BitVec.ofNat 64 svSz) (sz' := BitVec.ofNat 64 upSz) hupArr
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega)
    (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ]) ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  have hmax := bv64_max_val_eq hupSz_le hsc_len_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mHigh < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  -- Step Blk107 -> Blk108
  refine dragonWp_step (blkId := 107) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hmHigh_le]
  -- Comparison loop at Blk108..Blk110 (descending idx from mHigh down to 0)
  have hcmp : ∀ (idx : Nat), idx ≤ mHigh →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSc[j]'(by omega) = upArr[j]'(by omega)) →
      (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          108 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
               .int .w64 10#64, .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 smlSz),
               .int .w64 (BitVec.ofNat 64 (4 * idx)),
               .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
               .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
               .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
               .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
               .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
               .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
               .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
               .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
               .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
               .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 smhSz),
               .int .w64 (ab 0 + 1408#64), .int .w64 lowOrd] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSc = upArr := List.ext_getElem (by omega) fun j hj1 _ => heq_all j (Nat.zero_le j) (by omega)
      have heq_val : sc = upperVal := by rw [← hvalSc, ← hupVal, harr_eq]
      refine dragonWp_step (blkId := 108) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      refine dragonWp_conseq (sepConj_mono Entails.rfl (sepConj_mono hclose_sc Entails.rfl))
        (hCont 0#64 ⟨fun h => by omega, fun _ => rfl, fun h => by omega⟩)
    | succ i ih =>
      intro hi_le heq_hi
      have hi_lt : i < 40 := by omega
      refine dragonWp_step (blkId := 108) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        exact bv64_ofNat_ne_zero (by omega) (by omega)
      d_env
      refine dragonWp_step (blkId := 109) rfl rfl ?_
      d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 520#64) (arr := arrSc) (sz := BitVec.ofNat 64 (bigOfNat sc).length)
          (i := i) harrSc hi_lt
          (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
      d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 1216#64) (arr := upArr) (sz := BitVec.ofNat 64 upSz)
          (i := i) hupArr hi_lt
          (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
      iterate 4 d_pure
      apply wpOps_nil_erased
      by_cases heqi : arrSc[i]'(by omega) = upArr[i]'(by omega)
      · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        rw [bv64_4_succ_sub4 i (by omega)]
        refine dragonWp_conseq (by sep_perm) (ih (by omega) fun j hj1 hj2 => ?_)
        by_cases hji : j = i
        · subst hji; exact heqi
        · exact heq_hi j (by omega) hj2
      · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool, heqi]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 110) rfl rfl ?_
        iterate 9 d_pure
        apply wpOps_nil_erased
        refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
        d_env
        have hne_nat : (arrSc[i]'(by omega)).toNat ≠ (upArr[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge : (upArr[i]'(by omega)).toNat ≤ (arrSc[i]'(by omega)).toNat
        · have hlt_up : upperVal < sc := by
            rw [← hupVal, ← hvalSc]
            exact bigVal_lt_of_msb_lt hupArr harrSc hi_lt
              (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm) (Nat.lt_of_le_of_ne hge hne_nat.symm)
          have hule : (upArr[i]'(by omega)).ule (arrSc[i]'(by omega)) = true := by simp [BitVec.ule, hge]
          have hbeq : (arrSc[i]'(by omega) == upArr[i]'(by omega)) = false := beq_false_of_ne heqi
          simp only [hule, hbeq, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ∗
                  ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
                  Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              111 (dragonBlk111Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz smhSz 1#64 lowOrd)
          refine dragonWp_conseq (sepConj_mono Entails.rfl (sepConj_mono hclose_sc Entails.rfl))
            (hCont 1#64 ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩)
        · have hlt_sc : sc < upperVal := by
            rw [← hvalSc, ← hupVal]
            exact bigVal_lt_of_msb_lt harrSc hupArr hi_lt
              (fun j hj1 hj2 => heq_hi j (by omega) hj2) (Nat.lt_of_not_le hge)
          have hule : (upArr[i]'(by omega)).ule (arrSc[i]'(by omega)) = false := by simp [BitVec.ule, hge]
          have hbeq : (arrSc[i]'(by omega) == upArr[i]'(by omega)) = false := beq_false_of_ne heqi
          simp only [hule, Bool.false_eq_true, ↓reduceIte]
          change (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ∗
                  ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)) ∗
                  Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              111 (dragonBlk111Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz smhSz 0xffffffff#64 lowOrd)
          refine dragonWp_conseq (sepConj_mono Entails.rfl (sepConj_mono hclose_sc Entails.rfl))
            (hCont 0xffffffff#64 ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩)
  exact hcmp mHigh (Nat.le_refl _) fun j hj1 hj2 => by
    rw [getElem_bigArr_zero rfl (by omega) hj2, hupZero j (by omega) hj2]

/-! ## 3. Complete Inductive Digit-Extraction Loop (`Blk49..Blk144`) -/

private theorem dragon_extract_eq_stages {sv sc : Nat}
    {sv8 d8 sv4 d4 sv2 d2 sv1 d1 : Nat}
    (h8v : sv8 = if 8 * sc ≤ sv then sv - 8 * sc else sv)
    (h8d : d8 = if 8 * sc ≤ sv then 8 else 0)
    (h4v : sv4 = if 4 * sc ≤ sv8 then sv8 - 4 * sc else sv8)
    (h4d : d4 = if 4 * sc ≤ sv8 then d8 + 4 else d8)
    (h2v : sv2 = if 2 * sc ≤ sv4 then sv4 - 2 * sc else sv4)
    (h2d : d2 = if 2 * sc ≤ sv4 then d4 + 2 else d4)
    (h1v : sv1 = if sc ≤ sv2 then sv2 - sc else sv2)
    (h1d : d1 = if sc ≤ sv2 then d2 + 1 else d2) :
    d1 = (dragonExtractDigit sv sc).1 ∧ sv1 = (dragonExtractDigit sv sc).2 ∧ d1 ≤ 15 := by
  have hd : d1 ≤ 15 := by
    have h8 : d8 ≤ 8 := by rw [h8d]; split <;> omega
    have h4 : d4 ≤ 12 := by rw [h4d]; split <;> omega
    have h2 : d2 ≤ 14 := by rw [h2d]; split <;> omega
    rw [h1d]; split <;> omega
  have heq : (d1, sv1) = dragonExtractDigit sv sc := by
    unfold dragonExtractDigit
    have h1 : (if 8 * sc ≤ sv then (sv - 8 * sc, 8) else (sv, 0)) = (sv8, d8) := by
      by_cases h : 8 * sc ≤ sv <;> simp [h, h8v, h8d]
    rw [h1]; dsimp only
    have h2 : (if 4 * sc ≤ sv8 then (sv8 - 4 * sc, d8 + 4) else (sv8, d8)) = (sv4, d4) := by
      by_cases h : 4 * sc ≤ sv8 <;> simp [h, h4v, h4d]
    rw [h2]; dsimp only
    have h3 : (if 2 * sc ≤ sv4 then (sv4 - 2 * sc, d4 + 2) else (sv4, d4)) = (sv2, d2) := by
      by_cases h : 2 * sc ≤ sv4 <;> simp [h, h2v, h2d]
    rw [h3]; dsimp only
    have h4 : (if sc ≤ sv2 then (sv2 - sc, d2 + 1) else (sv2, d2)) = (sv1, d1) := by
      by_cases h : sc ≤ sv2 <;> simp [h, h1v, h1d]
    rw [h4]
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq, hd⟩

/-- Complete V4 WP proof of the `dragon::format_shortest` digit-extraction loop at `Blk49`. -/
theorem dragon_main_loop_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sc fuel sv sml smh cur : Nat} {k : Int} {kBv : BitVec 64}
    {digits : List (BitVec 8)} {svSz smlSz smhSz : Nat} {Pup : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsc_pos : 0 < sc) (hsc8_lt : 8 * sc < 2 ^ 1280)
    (hk_eq : (kBv.truncate 32).truncate 16 = BitVec.ofInt 16 k)
    (hdlen_all : ∀ ds kF,
      dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (ds, kF) →
      ds.length ≤ bufLen)
    (hsafe : DragonLoopSafe inclusive sc bufLen fuel sv sml smh cur)
    (hdigits_len : digits.length = cur)
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hsmlSz_pos : 1 ≤ smlSz) (hsmlSz_le : smlSz ≤ 40)
    (hsmhSz_pos : 1 ≤ smhSz) (hsmhSz_le : smhSz ≤ 40)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      (dragonMirrorLoop inclusive sc k fuel sv sml smh digits).map fun (ds, kF) =>
        (ds, BitVec.ofInt 16 kF))
    (hpup : Pup ⊢ |==> ptsToUninit (ab 0 + 1216#64) 168) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsTo bufPtr .full digits ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
     Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
     Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
     Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
     dragonScalesOwn (ab 0) sc ∗
     Pup) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        49 (dragonBlk49Args (ab 0) bufPtr inclusive bufLen sc cur svSz
            (max (bigOfNat (8 * sc)).length svSz)) := by
  have hsc_lt : sc < 2 ^ 1280 := by omega
  have hsc2_lt : 2 * sc < 2 ^ 1280 := by omega
  have hsc4_lt : 4 * sc < 2 ^ 1280 := by omega
  have htrunc_incl : (BitVec.ofNat 64 (if inclusive then 1 else 0)).truncate 32 =
      BitVec.ofNat 32 (if inclusive then 1 else 0) := by cases inclusive <;> decide
  induction hsafe generalizing digits svSz smlSz smhSz Pup with
  | @done rem sv sml smh cur hcur _ _ _ hup hstop hdbl =>
    -- 4 digit-extraction stages: Blk49 -> Blk59 -> Blk70 -> Blk81 -> Blk92
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗ Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Pup)) (by unfold dragonScalesOwn; sep_perm) ?_
    refine dragon_stage8_ok hsvSz_pos hsvSz_le hsc_pos hsc8_lt ?_
    intro sv8 svSz8 d8 hsvSz8_pos hsvSz8_le h8v h8d
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv8 svSz8 ∗ Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_stage4_ok hsvSz8_pos hsvSz8_le (by split at h8d <;> simp [h8d]) hsc_pos hsc4_lt ?_
    intro sv4 svSz4 d4 hsvSz4_pos hsvSz4_le h4v h4d
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv4 svSz4 ∗ Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_stage2_ok hsvSz4_pos hsvSz4_le
      (by have : d8 ≤ 8 := by split at h8d <;> omega
          split at h4d <;> omega) hsc_pos hsc2_lt ?_
    intro sv2 svSz2 d2 hsvSz2_pos hsvSz2_le h2v h2d
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv2 svSz2 ∗ Big32x40Own (ab 0 + 520#64) sc ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_stage1_ok hsvSz2_pos hsvSz2_le
      (by have : d8 ≤ 8 := by split at h8d <;> omega
          have : d4 ≤ 12 := by split at h4d <;> omega
          split at h2d <;> omega) hsc_pos hsc_lt ?_
    intro sv' svSz' d hsvSz'_pos hsvSz'_le h1v h1d
    obtain ⟨hd_eq, hsv'_eq, hd_le⟩ := dragon_extract_eq_stages h8v h8d h4v h4d h2v h2d h1v h1d
    -- Digit write + sv' vs sml comparison: Blk92..Blk98 -> Blk99
    refine dragonWp_conseq (Q :=
        ptsTo bufPtr .full digits ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
        Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
        Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_blk92_to_99_ok hbuf_bnd hbufLen64 hcur hd_le hdigits_len hsvSz'_le hsmlSz_le ?_
    intro lowOrd hlowOrd
    -- Copy sv' -> upper and compute upper := sv' + smh: Blk99..Blk105 -> Blk106
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
        Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
        Pup ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc))) (by sep_perm) ?_
    refine dragon_blk99_to_106_ok hbase_bnd hsvSz'_pos hsvSz'_le hsmhSz_le (by rw [hsv'_eq]; exact hup) hpup ?_
    intro upArr upSz hupArr hupSz_le hupVal hupZero
    -- Store upper.size and compare sc vs upper: Blk106..Blk110 -> Blk111
    refine dragonWp_conseq (Q :=
        ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 svSz')) ∗
        Big32x40Own (ab 0 + 520#64) sc ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
         Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc))) (by sep_perm) ?_
    refine dragon_blk106_to_111_ok hsc_lt hupArr hupSz_le hupVal hupZero ?_
    intro highOrd hhighOrd
    -- Step Blk111: test low
    let acc' := digits ++ [BitVec.ofNat 8 (0x30 + d)]
    have hacc'_len : acc'.length = cur + 1 := by simp [acc', hdigits_len]
    let lowB : Bool := if inclusive then decide (sv' ≤ sml) else decide (sv' < sml)
    let highB : Bool := if inclusive then decide (sc ≤ sv' + smh) else decide (sc < sv' + smh)
    have hlow_cmp := dragon_ord_cond_sgt inclusive sv' sml lowOrd hlowOrd
    have hhigh_cmp := dragon_ord_cond_sgt inclusive sc (sv' + smh) highOrd hhighOrd
    have hhigh_sle := dragon_ord_cond_sle inclusive sc (sv' + smh) highOrd hhighOrd
    have hother6 :
        (Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz))) ⊢
          |==> dragonOther6SlotsUninit (ab 0) :=
      dragon_other6_of_loop_slots (bigBufBytes_length hupArr)
    unfold dragonBlk111Args
    refine dragonWp_step (blkId := 111) rfl rfl ?_
    iterate 4 d_pure
    apply wpOps_nil_erased
    -- Unfold hpure at rem + 1
    have hpure_unfold :
        dragonFormatShortestPure mant minus plus exp inclusive bufLen =
          if lowB || highB then
            if highB && (!lowB || decide (sc ≤ 2 * sv')) then
              some ((dragonRoundUp acc' k).1, BitVec.ofInt 16 (dragonRoundUp acc' k).2)
            else
              some (acc', BitVec.ofInt 16 k)
          else
            (dragonMirrorLoop inclusive sc k rem (sv' * 10) (sml * 10) (smh * 10) acc').map
              fun (ds, kF) => (ds, BitVec.ofInt 16 kF) := by
      have hlow_d : decide (if inclusive then sv' ≤ sml else sv' < sml) = lowB := by
        cases inclusive <;> rfl
      have hhigh_d : decide (if inclusive then sc ≤ sv' + smh else sc < sv' + smh) = highB := by
        cases inclusive <;> rfl
      rw [hpure]
      simp only [dragonMirrorLoop, ← hd_eq, ← hsv'_eq, acc', hlow_d, hhigh_d]
      cases lowB <;> cases highB <;> simp only [Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map]
      by_cases htie : sc ≤ 2 * sv' <;> simp [htie]
    cases hlow_val : lowB with
    | true =>
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]
        exact hlow_cmp.trans hlow_val
      d_env
      have hpure_low : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
          some (if highB && decide (sc ≤ 2 * sv') then
                  ((dragonRoundUp acc' k).1, BitVec.ofInt 16 (dragonRoundUp acc' k).2)
                else (acc', BitVec.ofInt 16 k)) := by
        rw [hpure_unfold, hlow_val]
        simp only [Bool.true_or, Bool.not_true, Bool.false_or, ↓reduceIte]
        by_cases hc : (highB && decide (sc ≤ 2 * sv')) = true <;> simp [hc]
      have hdlen_low :
          (if highB && decide (sc ≤ 2 * sv') then (dragonRoundUp acc' k).1 else acc').length ≤ bufLen := by
        by_cases hc : (highB && decide (sc ≤ 2 * sv')) = true
        · simp only [hc, ↓reduceIte] at hpure_low ⊢
          exact hdlen_all _ _ hpure_low
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpure_low ⊢
          exact hdlen_all _ _ hpure_low
      have hdbl_low : highB = true → 2 * sv' < 2 ^ 1280 := by
        intro hh
        rw [hsv'_eq]
        apply hdbl
        constructor
        · rw [← hsv'_eq]; cases inclusive <;> simp [lowB] at hlow_val <;> exact hlow_val
        · rw [← hsv'_eq]; cases inclusive <;> simp [highB] at hh <;> exact hh
      refine dragonWp_conseq (Q :=
          ptsToU64 (ab 0) .full kBv ∗
          dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
          ptsTo bufPtr .full acc' ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
          Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
          Big32x40Own (ab 0 + 520#64) sc ∗
          (Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
           Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
           Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
           Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
           Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
           ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)))) (by sep_perm) ?_
      exact dragon_blk131_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hacc'_len hcur
        hsvSz'_pos hsvSz'_le hsc_lt hhigh_sle hdbl_low hpure_low hdlen_low hk_eq hother6
    | false =>
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]
        exact hlow_cmp.trans hlow_val
      d_env
      -- Step Blk112: since hstop holds and lowB = false, highB MUST be true -> jump Blk137!
      have hhigh_true : highB = true := by
        rcases hstop with hlo | hhi
        · exfalso
          rw [← hsv'_eq] at hlo
          cases inclusive <;> simp [lowB] at hlo hlow_val <;> omega
        · rw [← hsv'_eq] at hhi
          cases inclusive <;> simp only [highB, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hhi ⊢ <;> exact hhi
      refine dragonWp_step (blkId := 112) rfl rfl ?_
      iterate 4 d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]
        exact hhigh_cmp.trans hhigh_true
      d_env
      have hpure_ru : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
          some ((dragonRoundUp acc' k).1, BitVec.ofInt 16 (dragonRoundUp acc' k).2) := by
        rw [hpure_unfold, hlow_val, hhigh_true]; rfl
      have hdlen_ru : (dragonRoundUp acc' k).1.length ≤ bufLen := hdlen_all _ _ hpure_ru
      have hslots :
          (Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
           Big32x40Own (ab 0 + 520#64) sc ∗
           (Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
            Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
            Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
            Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
            Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
            ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)))) ⊢
            |==> dragonSlotsUninit (ab 0) :=
        dragon_slots_uninit_of_raw_own hother6
      refine dragonWp_conseq (Q :=
          ptsToU64 (ab 0) .full kBv ∗
          dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
          ptsTo bufPtr .full acc' ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
          (Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
           Big32x40Own (ab 0 + 520#64) sc ∗
           (Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
            Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
            Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
            Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
            Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
            ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz))))) (by sep_perm) ?_
      exact dragon_blk137_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hacc'_len hcur
        hdlen_ru hpure_ru hk_eq hslots
  | @step rem sv sml smh cur hcur _ _ _ hup hlow_neg hhigh_neg hsv10 hsml10 hsmh10 _ ih =>
    -- 4 digit-extraction stages: Blk49 -> Blk59 -> Blk70 -> Blk81 -> Blk92
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗ Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Pup)) (by unfold dragonScalesOwn; sep_perm) ?_
    refine dragon_stage8_ok hsvSz_pos hsvSz_le hsc_pos hsc8_lt ?_
    intro sv8 svSz8 d8 hsvSz8_pos hsvSz8_le h8v h8d
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv8 svSz8 ∗ Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_stage4_ok hsvSz8_pos hsvSz8_le (by split at h8d <;> simp [h8d]) hsc_pos hsc4_lt ?_
    intro sv4 svSz4 d4 hsvSz4_pos hsvSz4_le h4v h4d
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv4 svSz4 ∗ Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_stage2_ok hsvSz4_pos hsvSz4_le
      (by have : d8 ≤ 8 := by split at h8d <;> omega
          split at h4d <;> omega) hsc_pos hsc2_lt ?_
    intro sv2 svSz2 d2 hsvSz2_pos hsvSz2_le h2v h2d
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv2 svSz2 ∗ Big32x40Own (ab 0 + 520#64) sc ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full digits ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_stage1_ok hsvSz2_pos hsvSz2_le
      (by have : d8 ≤ 8 := by split at h8d <;> omega
          have : d4 ≤ 12 := by split at h4d <;> omega
          split at h2d <;> omega) hsc_pos hsc_lt ?_
    intro sv' svSz' d hsvSz'_pos hsvSz'_le h1v h1d
    obtain ⟨hd_eq, hsv'_eq, hd_le⟩ := dragon_extract_eq_stages h8v h8d h4v h4d h2v h2d h1v h1d
    -- Digit write + sv' vs sml comparison: Blk92..Blk98 -> Blk99
    refine dragonWp_conseq (Q :=
        ptsTo bufPtr .full digits ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 cur) (bufLen - cur) ∗
        Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
        Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
         Pup)) (by sep_perm) ?_
    refine dragon_blk92_to_99_ok hbuf_bnd hbufLen64 hcur hd_le hdigits_len hsvSz'_le hsmlSz_le ?_
    intro lowOrd hlowOrd
    -- Copy sv' -> upper and compute upper := sv' + smh: Blk99..Blk105 -> Blk106
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
        Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
        Pup ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40Own (ab 0 + 520#64) sc ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc))) (by sep_perm) ?_
    refine dragon_blk99_to_106_ok hbase_bnd hsvSz'_pos hsvSz'_le hsmhSz_le (by rw [hsv'_eq]; exact hup) hpup ?_
    intro upArr upSz hupArr hupSz_le hupVal hupZero
    -- Store upper.size and compare sc vs upper: Blk106..Blk110 -> Blk111
    refine dragonWp_conseq (Q :=
        ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 svSz')) ∗
        Big32x40Own (ab 0 + 520#64) sc ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full (digits ++ [BitVec.ofNat 8 (0x30 + d)]) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
         Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
         Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
         Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
         Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
         Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
         Big32x40Own (ab 0 + 1040#64) (8 * sc))) (by sep_perm) ?_
    refine dragon_blk106_to_111_ok hsc_lt hupArr hupSz_le hupVal hupZero ?_
    intro highOrd hhighOrd
    let acc' := digits ++ [BitVec.ofNat 8 (0x30 + d)]
    have hacc'_len : acc'.length = cur + 1 := by simp [acc', hdigits_len]
    have hlow_false : (if inclusive then decide (sv' ≤ sml) else decide (sv' < sml)) = false := by
      rw [← hsv'_eq] at hlow_neg
      cases inclusive <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hlow_neg ⊢ <;> exact hlow_neg
    have hhigh_false : (if inclusive then decide (sc ≤ sv' + smh) else decide (sc < sv' + smh)) = false := by
      rw [← hsv'_eq] at hhigh_neg
      cases inclusive <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hhigh_neg ⊢ <;> exact hhigh_neg
    have hlow_cmp := dragon_ord_cond_sgt inclusive sv' sml lowOrd hlowOrd
    have hhigh_cmp := dragon_ord_cond_sgt inclusive sc (sv' + smh) highOrd hhighOrd
    -- Step Blk111 (false) -> Blk112 (false) -> Blk113
    unfold dragonBlk111Args
    refine dragonWp_step (blkId := 111) rfl rfl ?_
    iterate 4 d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]
      exact hlow_cmp.trans hlow_false
    d_env
    refine dragonWp_step (blkId := 112) rfl rfl ?_
    iterate 4 d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]
      exact hhigh_cmp.trans hhigh_false
    d_env
    -- Multiply sv', sml, smh by 10: Blk113..Blk130 + Blk48 -> Blk49
    refine dragonWp_conseq (Q :=
        Big32x40RawOwn (ab 0 + 16#64) sv' svSz' ∗
        Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
        Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
        (ptsToU64 (ab 0) .full kBv ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsTo bufPtr .full acc' ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (cur + 1)) (bufLen - (cur + 1)) ∗
         dragonScalesOwn (ab 0) sc ∗
         ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz))))
      (by unfold dragonScalesOwn; sep_perm) ?_
    refine dragon_blk113_to_49_ok hsc8_lt hsvSz'_pos hsvSz'_le hsmlSz_pos hsmlSz_le hsmhSz_pos hsmhSz_le
      (by rw [hsv'_eq]; exact hsv10) hsml10 hsmh10 ?_
    intro svSz1 smlSz1 smhSz1 hsvSz1_pos hsvSz1_le hsmlSz1_pos hsmlSz1_le hsmhSz1_pos hsmhSz1_le
    have hpure_next :
        dragonFormatShortestPure mant minus plus exp inclusive bufLen =
          (dragonMirrorLoop inclusive sc k rem ((dragonExtractDigit sv sc).2 * 10) (sml * 10) (smh * 10) acc').map
            fun (ds, kF) => (ds, BitVec.ofInt 16 kF) := by
      have hlow_d : decide (if inclusive then sv' ≤ sml else sv' < sml) = false := by
        cases inclusive <;> simpa using hlow_false
      have hhigh_d : decide (if inclusive then sc ≤ sv' + smh else sc < sv' + smh) = false := by
        cases inclusive <;> simpa using hhigh_false
      rw [hpure]
      simp only [dragonMirrorLoop, ← hd_eq, ← hsv'_eq, acc', hlow_d, hhigh_d,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have hup_next :
        ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ⊢
          |==> ptsToUninit (ab 0 + 1216#64) 168 := by
      have hlen : (bigBufBytes upArr (BitVec.ofNat 64 upSz)).length = 168 := bigBufBytes_length hupArr
      simpa [hlen] using
        (ptsTo_uninit_of_full (addr := ab 0 + 1216#64) (bs := bigBufBytes upArr (BitVec.ofNat 64 upSz)))
    rw [hsv'_eq]
    refine dragonWp_conseq (by sep_perm)
      (ih hacc'_len hsvSz1_pos hsvSz1_le hsmlSz1_pos hsmlSz1_le hsmhSz1_pos hsmhSz1_le hpure_next hup_next)

end VerifiedLibraries.RustStd

end
