/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpScale46

/-!
# V4 `dragon::format_shortest` `!bumpK` `×10` Loop (`Blk25..Blk45 -> Blk46`)
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpScale25`)

Internal proof module (privately imported by `Flt2DecDragonScale`):
- `dragon_blk25_to_46_ok`: when `!bumpK`, multiplies `sv0, sml0, smh0` by `10` in place
  (`Blk25..Blk44`), stores `k0` at `ab 0 + 0` and `smh1Sz` at `ab 0 + 512` (`Blk45`), and
  jumps to `Blk46`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 FloatV4

/-! ## 1. Pure & Ownership Helpers -/

private theorem dragon_k_add1_eq {kBv0 : BitVec 64} {k0 : Int}
    (hk0 : (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0) :
    ((((kBv0.truncate 32 + 1#32).zeroExtend 64).truncate 32).truncate 16) = BitVec.ofInt 16 (k0 + 1) := by
  have h1 : (((kBv0.truncate 32 + 1#32).zeroExtend 64).truncate 32).truncate 16 =
      (kBv0.truncate 32).truncate 16 + 1#16 := by bv_solve
  rw [h1, hk0, BitVec.ofInt_add]; rfl

private theorem bv64_ofNat_ne_one_scale {n : Nat} (h1 : 2 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 1#64 := by
  intro h
  have ht : (BitVec.ofNat 64 n).toNat = 1 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at ht; omega

private theorem bv64_4_ne_4_scale {n : Nat} (h1 : 2 ≤ n) (h2 : 4 * n < 2 ^ 64) :
    BitVec.ofNat 64 (4 * n) ≠ 4#64 := by
  intro h
  have ht : (BitVec.ofNat 64 (4 * n)).toNat = 4 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at ht; omega

/-! ## 3. `Blk25..Blk45 -> Blk46`: Multiply `sv0, sml0, smh0` by 10 when `!bumpK` -/

theorem dragon_blk25_to_46_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv0 sml0 smh0 sc0 : Nat} {kBv0 : BitVec 64} {Pframe : SepProp}
    (hsv0_pos : 0 < sv0) (hsml0_pos : 0 < sml0) (hsmh0_pos : 0 < smh0)
    (hsv0_lt : sv0 < 2 ^ 1280) (hsml0_lt : sml0 < 2 ^ 1280) (hsmh0_lt : smh0 < 2 ^ 1280)
    (hsv10 : sv0 * 10 < 2 ^ 1280) (hsml10 : sml0 * 10 < 2 ^ 1280) (hsmh10 : smh0 * 10 < 2 ^ 1280)
    (hCont : ∀ (sv1Sz sml1Sz smh1Sz : Nat),
      1 ≤ sv1Sz → sv1Sz ≤ 40 → 1 ≤ sml1Sz → sml1Sz ≤ 40 → 1 ≤ smh1Sz → smh1Sz ≤ 40 →
      (ptsToU64 (ab 0) .full kBv0 ∗
       Big32x40RawOwn (ab 0 + 16#64) (sv0 * 10) sv1Sz ∗
       Big32x40RawOwn (ab 0 + 184#64) (sml0 * 10) sml1Sz ∗
       Big32x40RawOwn (ab 0 + 352#64) (smh0 * 10) smh1Sz ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          46 (dragonBlk46Args (ab 0) bufPtr inclusive bufLen sc0)) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     Big32x40Own (ab 0 + 16#64) sv0 ∗
     Big32x40Own (ab 0 + 184#64) sml0 ∗
     Big32x40Own (ab 0 + 352#64) smh0 ∗
     Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        25 [.int .w64 (BitVec.ofNat 64 (bigOfNat smh0).length),
            .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
            .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
            .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
            .int .w64 (BitVec.ofNat 64 (bigOfNat sc0).length), .int .w64 (ab 0 + 1408#64)] := by
  have hsv0_len_pos : 1 ≤ (bigOfNat sv0).length := (bigOfNat_pos_bounds hsv0_pos).1
  have hsml0_len_pos : 1 ≤ (bigOfNat sml0).length := (bigOfNat_pos_bounds hsml0_pos).1
  have hsmh0_len_pos : 1 ≤ (bigOfNat smh0).length := (bigOfNat_pos_bounds hsmh0_pos).1
  have hsv0_len_le : (bigOfNat sv0).length ≤ 40 := bigOfNat_length_le_iff.mpr (by simpa using hsv0_lt)
  have hsml0_len_le : (bigOfNat sml0).length ≤ 40 := bigOfNat_length_le_iff.mpr (by simpa using hsml0_lt)
  have hsmh0_len_le : (bigOfNat smh0).length ≤ 40 := bigOfNat_length_le_iff.mpr (by simpa using hsmh0_lt)
  let sv0Sz := (bigOfNat sv0).length
  let sml0Sz := (bigOfNat sml0).length
  let smh0Sz := (bigOfNat smh0).length
  let arrSv := bigOfNat sv0 ++ List.replicate (40 - sv0Sz) 0#32
  let arrSml := bigOfNat sml0 ++ List.replicate (40 - sml0Sz) 0#32
  let arrSmh := bigOfNat smh0 ++ List.replicate (40 - smh0Sz) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, sv0Sz]; omega
  have harrSml : arrSml.length = 40 := by simp [arrSml, sml0Sz]; omega
  have harrSmh : arrSmh.length = 40 := by simp [arrSmh, smh0Sz]; omega
  have hvalSv : bigVal arrSv = sv0 := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hvalSml : bigVal arrSml = sml0 := by
    simp only [arrSml, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hvalSmh : bigVal arrSmh = smh0 := by
    simp only [arrSmh, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ sv0Sz ≤ 40⌝ ∗
      ⌜(ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 ∧ sml0Sz ≤ 40⌝ ∗
      ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ smh0Sz ≤ 40⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 sv0Sz)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 sml0Sz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       Pframe)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 16#64) (v := sv0))
        (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 184#64) (v := sml0))
          (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 352#64) (v := smh0)) Entails.rfl))) (by sep_perm))
  refine dragonWp_pure_left ?_; rintro ⟨hb_sv, _⟩
  refine dragonWp_pure_left ?_; rintro ⟨hb_sml, _⟩
  refine dragonWp_pure_left ?_; rintro ⟨hb_smh, _⟩
  -- Continuation at Blk45 (store kBv0 and smh1Sz, jump Blk46)
  have hblk45 : ∀ (sv1Sz sml1Sz smh1Sz : Nat)
      (arrSv1 arrSml1 arrSmh1 : List (BitVec 32)),
      1 ≤ sv1Sz → sv1Sz ≤ 40 → 1 ≤ sml1Sz → sml1Sz ≤ 40 → 1 ≤ smh1Sz → smh1Sz ≤ 40 →
      (haSv1 : arrSv1.length = 40) → (haSml1 : arrSml1.length = 40) → (haSmh1 : arrSmh1.length = 40) →
      bigVal arrSv1 = sv0 * 10 → bigVal arrSml1 = sml0 * 10 → bigVal arrSmh1 = smh0 * 10 →
      (∀ j, sv1Sz ≤ j → (hj : j < 40) → arrSv1[j]'(by omega) = 0#32) →
      (∀ j, sml1Sz ≤ j → (hj : j < 40) → arrSml1[j]'(by omega) = 0#32) →
      (∀ j, smh1Sz ≤ j → (hj : j < 40) → arrSmh1[j]'(by omega) = 0#32) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv1 (BitVec.ofNat 64 sv1Sz)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml1 (BitVec.ofNat 64 sml1Sz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh1 (BitVec.ofNat 64 smh0Sz)) ∗
       ptsToU64 (ab 0) .full 0#64 ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          45 [.int .w64 (BitVec.ofNat 64 smh1Sz),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc0).length), .int .w64 (ab 0 + 1408#64)] := by
    intro sv1Sz sml1Sz smh1Sz arrSv1 arrSml1 arrSmh1 hsv1_p hsv1_le hsml1_p hsml1_le hsmh1_p hsmh1_le
      haSv1 haSml1 haSmh1 hvSv1 hvSml1 hvSmh1 hzSv1 hzSml1 hzSmh1
    refine dragonWp_step (blkId := 45) rfl rfl ?_
    d_pure
    refine wpOps_bupd_before_store (Q :=
        ptsToUninit (ab 0) 8 ∗
        (ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh1 (BitVec.ofNat 64 smh0Sz)) ∗
         ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv1 (BitVec.ofNat 64 sv1Sz)) ∗
         ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml1 (BitVec.ofNat 64 sml1Sz)) ∗
         Pframe)) ?_ ?_
    · exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (bv64_u64_to_bupd_uninit (ptr := ab 0) (v := 0#64)) (bupd_intro _)) (bupd_sepConj _ _))
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 5 _ _ _ _ (ab 0)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; try bv_omega) ?_
    d_pure
    refine wpOps_conseq (by sep_perm)
      (wp_store_big_size (base := ab 0 + 352#64) (arr := arrSmh1)
        (sz := BitVec.ofNat 64 smh0Sz) (sz' := BitVec.ofNat 64 smh1Sz) haSmh1
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; try bv_omega)
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ]) ?_)
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    have hcs1 := dragon_rw_to_raw_val_scale hb_sv haSv1 hsv1_le hvSv1 hzSv1
    have hcs2 := dragon_rw_to_raw_val_scale hb_sml haSml1 hsml1_le hvSml1 hzSml1
    have hcs3 := dragon_rw_to_raw_val_scale hb_smh haSmh1 hsmh1_le hvSmh1 hzSmh1
    refine dragonWp_conseq ?_ (hCont sv1Sz sml1Sz smh1Sz hsv1_p hsv1_le hsml1_p hsml1_le hsmh1_p hsmh1_le)
    unfold ptsToU64
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hcs1 (sepConj_mono hcs2 (sepConj_mono hcs3 Entails.rfl))) (by sep_perm))
  -- Continuation at Blk39 (store sml1Sz, multiply smh0 by 10 -> Blk45)
  have hblk39 : ∀ (sv1Sz sml1Sz : Nat) (arrSv1 arrSml1 : List (BitVec 32)),
      1 ≤ sv1Sz → sv1Sz ≤ 40 → 1 ≤ sml1Sz → sml1Sz ≤ 40 →
      (haSv1 : arrSv1.length = 40) → (haSml1 : arrSml1.length = 40) →
      bigVal arrSv1 = sv0 * 10 → bigVal arrSml1 = sml0 * 10 →
      (∀ j, sv1Sz ≤ j → (hj : j < 40) → arrSv1[j]'(by omega) = 0#32) →
      (∀ j, sml1Sz ≤ j → (hj : j < 40) → arrSml1[j]'(by omega) = 0#32) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv1 (BitVec.ofNat 64 sv1Sz)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml1 (BitVec.ofNat 64 sml0Sz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
       ptsToU64 (ab 0) .full 0#64 ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          39 [.int .w64 (BitVec.ofNat 64 sml1Sz), .int .w64 (BitVec.ofNat 64 smh0Sz),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc0).length), .int .w64 (ab 0 + 1408#64)] := by
    intro sv1Sz sml1Sz arrSv1 arrSml1 hsv1_p hsv1_le hsml1_p hsml1_le haSv1 haSml1 hvSv1 hvSml1 hzSv1 hzSml1
    refine dragonWp_step (blkId := 39) rfl rfl ?_
    d_pure
    refine wpOps_conseq (by sep_perm)
      (wp_store_big_size (base := ab 0 + 184#64) (arr := arrSml1)
        (sz := BitVec.ofNat 64 sml0Sz) (sz' := BitVec.ofNat 64 sml1Sz) haSml1
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; try bv_omega)
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ]) ?_)
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hsmh0_len_pos (by omega)
    d_env
    refine dragonWp_step (blkId := 40) rfl rfl ?_
    iterate 5 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [bv64_shl2_40 hsmh0_len_le]
    have hmul_smh : ∀ (rem : Nat), 1 ≤ rem → rem ≤ smh0Sz →
        ∀ (arrCur : List (BitVec 32)) (carry : BitVec 64) (harrCur : arrCur.length = 40),
          carry.toNat < 2 ^ 32 →
          (∀ j, smh0Sz - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSmh[j]'(by omega)) →
          bigVal (arrCur.take (smh0Sz - rem)) + carry.toNat * 2 ^ (32 * (smh0Sz - rem)) =
            bigVal (arrSmh.take (smh0Sz - rem)) * 10 →
          (ptsTo (ab 0 + 352#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 smh0Sz)) ∗
           ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml1 (BitVec.ofNat 64 sml1Sz)) ∗
           ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv1 (BitVec.ofNat 64 sv1Sz)) ∗
           ptsToU64 (ab 0) .full 0#64 ∗ Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              41 [.int .w64 carry, .int .w64 (BitVec.ofNat 64 smh0Sz),
                  .int .w64 (BitVec.ofNat 64 (4 * rem)),
                  .int .w64 (ab 0 + 352#64 + BitVec.ofNat 64 (4 * (smh0Sz - rem))),
                  .int .w64 10#64,
                  .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                  .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
                  .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat sc0).length), .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur carry harrCur hcarry htail hinv
        let i := smh0Sz - (r + 1)
        have hi_lt : i < 40 := by omega
        refine dragonWp_step (blkId := 41) rfl rfl ?_
        refine wp_load_big_limb (base := ab 0 + 352#64) (arr := arrCur) (sz := BitVec.ofNat 64 smh0Sz)
          (i := i) harrCur hi_lt (by simp only [envGet, Val.as64]; rfl) ?_
        iterate 12 d_pure
        let prod : BitVec 64 := carry + (arrCur[i]'(by omega)).zeroExtend 64 * 0xa#64
        let arrNext := arrCur.set i (prod.truncate 32)
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        refine wp_store_big_limb (base := ab 0 + 352#64) (arr := arrCur) (sz := BitVec.ofNat 64 smh0Sz)
          (i := i) (v := prod.truncate 32) harrCur hi_lt
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl)
          (by simp only [envGet, List.getD_cons_zero]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        have hstep := dragon_mul10_step_eq (arrCur[i]'(by omega)) carry hcarry
        have hcur_eq : arrCur[i]'(by omega) = arrSmh[i]'(by omega) := htail i (Nat.le_refl _) hi_lt
        have htakeNext : bigVal (arrNext.take (i + 1)) =
            bigVal (arrCur.take i) + 2 ^ (32 * i) * (prod.truncate 32).toNat := by
          rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
              Nat.min_eq_left (by omega),
              show arrNext.take i = arrCur.take i from list_take_set_of_le (Nat.le_refl i),
              show arrNext[i]'(by omega) = prod.truncate 32 by simp [arrNext, List.getElem_set_self],
              bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
        have htakeSmh : bigVal (arrSmh.take (i + 1)) =
            bigVal (arrSmh.take i) + 2 ^ (32 * i) * (arrSmh[i]'(by omega)).toNat := by
          rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
              Nat.min_eq_left (by omega), bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
        have hinvNext : bigVal (arrNext.take (i + 1)) +
            (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * (i + 1)) =
            bigVal (arrSmh.take (i + 1)) * 10 := by
          rw [htakeNext, htakeSmh, show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [← hcur_eq]
          exact dragon_mul10_inv_step hinv hstep.2
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSmh[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (show i ≠ j by omega)]
          exact htail j (by omega) hj2
        cases r with
        | zero =>
          have hi1 : i + 1 = smh0Sz := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp only [envGet, List.getD_cons_zero, Val.asBool, bne_eq_false_iff_eq]) rfl ?_
          d_env
          have htkSmh : bigVal (arrSmh.take smh0Sz) = smh0 := by
            have h := bigVal_take_eq_of_zero_hi harrSmh hsmh0_len_le (Nat.le_refl 40)
              (fun j hj1 hj2 => getElem_bigArr_zero rfl hj1 hj2)
            rw [List.take_of_length_le (by omega), hvalSmh] at h; exact h.symm
          have hinv_end : bigVal (arrNext.take smh0Sz) +
              (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * smh0Sz) = smh0 * 10 := by
            rw [← hi1, hinvNext, hi1, htkSmh]
          have hz_hi : ∀ j, smh0Sz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
            intro j hj1 hj2
            rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero rfl hj1 hj2
          refine dragonWp_step (blkId := 42) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          by_cases hc0 : prod >>> ((32#64 : BitVec 64).toNat % 64) = 0#64
          · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq]; exact hc0) rfl ?_
            d_env
            have hval_n : bigVal arrNext = smh0 * 10 := by
              rw [hc0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinv_end
              have ht := bigVal_take_eq_of_zero_hi harrNext hsmh0_len_le (Nat.le_refl 40) hz_hi
              rw [List.take_of_length_le (by omega)] at ht; rw [ht, hinv_end]
            exact dragonWp_conseq (by sep_perm)
              (hblk45 sv1Sz sml1Sz smh0Sz arrSv1 arrSml1 arrNext hsv1_p hsv1_le hsml1_p hsml1_le
                hsmh0_len_pos hsmh0_len_le haSv1 haSml1 harrNext hvSv1 hvSml1 hval_n hzSv1 hzSml1 hz_hi)
          · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]; exact hc0) rfl ?_
            d_env
            have hc_pos : 0 < (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat := by
              have hne : (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat ≠ 0 :=
                fun h => hc0 (BitVec.eq_of_toNat_eq h)
              omega
            have hsz_lt40 : smh0Sz < 40 := by
              rcases Nat.lt_or_ge smh0Sz 40 with h | h
              · exact h
              · have heq40 : smh0Sz = 40 := by omega
                rw [heq40] at hinv_end
                have h1 : 1 * 2 ^ 1280 ≤ (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * 40) :=
                  Nat.mul_le_mul_right _ hc_pos
                omega
            refine dragonWp_step (blkId := 43) rfl rfl ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
                  exact bv64_ne_of_lt_scale hsz_lt40 (by omega)) rfl ?_
            d_env
            refine dragonWp_step (blkId := 44) rfl rfl ?_
            iterate 5 d_pure
            let arrPush := arrNext.set smh0Sz ((prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32)
            have harrPush : arrPush.length = 40 := by simp [arrPush, harrNext]
            refine wp_store_big_limb (base := ab 0 + 352#64) (arr := arrNext) (sz := BitVec.ofNat 64 smh0Sz)
              (i := smh0Sz) (v := (prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32) harrNext hsz_lt40
              (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
                  rw [bv64_shl2_40 hsmh0_len_le]; rfl)
              (by simp only [envGet, List.getD_cons_zero]; rfl) ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
            d_env
            rw [show BitVec.ofNat 64 smh0Sz + 1#64 = BitVec.ofNat 64 (smh0Sz + 1) by bv_omega]
            have hz_push : ∀ j, smh0Sz + 1 ≤ j → (hj : j < 40) → arrPush[j]'(by omega) = 0#32 := by
              intro j hj1 hj2
              simp only [arrPush, List.getElem_set_ne (show smh0Sz ≠ j by omega)]
              exact hz_hi j (by omega) hj2
            have hval_push : bigVal arrPush = smh0 * 10 := by
              have ht := bigVal_take_eq_of_zero_hi harrPush (show smh0Sz + 1 ≤ 40 by omega) (Nat.le_refl 40) hz_push
              rw [List.take_of_length_le (by omega)] at ht
              rw [ht, List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
                  Nat.min_eq_left (by omega),
                  show arrPush.take smh0Sz = arrNext.take smh0Sz from list_take_set_of_le (Nat.le_refl _),
                  show arrPush[smh0Sz]'(by omega) = (prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32 by
                    simp [arrPush, List.getElem_set_self],
                  bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
              have htr : ((prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32).toNat =
                  (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat := by
                simp only [BitVec.truncate, BitVec.toNat_setWidth]
                exact Nat.mod_eq_of_lt hstep.1
              rw [htr, Nat.mul_comm]; exact hinv_end
            exact dragonWp_conseq (by sep_perm)
              (hblk45 sv1Sz sml1Sz (smh0Sz + 1) arrSv1 arrSml1 arrPush hsv1_p hsv1_le hsml1_p hsml1_le
                (by omega) (by omega) haSv1 haSml1 harrPush hvSv1 hvSml1 hval_push hzSv1 hzSml1 hz_push)
        | succ r' =>
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_4_ne_4_scale (by omega) (by omega)
          d_env
          have hstep_i : smh0Sz - (r' + 1) = i + 1 := by omega
          rw [bv64_4_succ_sub4 (r' + 1) (by omega), bv64_addr_add4 (ab 0) 352 i, ← hstep_i]
          exact ih (by omega) (by omega) arrNext (prod >>> ((32#64 : BitVec 64).toNat % 64)) harrNext
            hstep.1 (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    have h0_sub : smh0Sz - smh0Sz = 0 := Nat.sub_self smh0Sz
    have h0_p : ab 0 + BitVec.ofInt 64 352 = ab 0 + 352#64 + BitVec.ofNat 64 (4 * (smh0Sz - smh0Sz)) := by
      rw [h0_sub]; bv_omega
    rw [h0_p]
    exact dragonWp_conseq (by sep_perm)
      (hmul_smh smh0Sz hsmh0_len_pos (Nat.le_refl _) arrSmh 0#64 harrSmh (by decide)
        (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil]))
  -- Continuation at Blk32 (load sml0Sz, store sv1Sz, multiply sml0 by 10 -> Blk39)
  have hblk32 : ∀ (sv1Sz : Nat) (arrSv1 : List (BitVec 32)),
      1 ≤ sv1Sz → sv1Sz ≤ 40 → (haSv1 : arrSv1.length = 40) → bigVal arrSv1 = sv0 * 10 →
      (∀ j, sv1Sz ≤ j → (hj : j < 40) → arrSv1[j]'(by omega) = 0#32) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv1 (BitVec.ofNat 64 sv0Sz)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 sml0Sz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
       ptsToU64 (ab 0) .full 0#64 ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          32 [.int .w64 (BitVec.ofNat 64 sv1Sz), .int .w64 (BitVec.ofNat 64 smh0Sz),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc0).length), .int .w64 (ab 0 + 1408#64)] := by
    intro sv1Sz arrSv1 hsv1_p hsv1_le haSv1 hvSv1 hzSv1
    refine dragonWp_step (blkId := 32) rfl rfl ?_
    d_pure
    refine wpOps_conseq (by sep_perm)
      (wp_load_big_size (base := ab 0 + 184#64) (arr := arrSml) (sz := BitVec.ofNat 64 sml0Sz) harrSml
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; try bv_omega) ?_)
    d_pure
    refine wpOps_conseq (by sep_perm)
      (wp_store_big_size (base := ab 0 + 16#64) (arr := arrSv1)
        (sz := BitVec.ofNat 64 sv0Sz) (sz' := BitVec.ofNat 64 sv1Sz) haSv1
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; try bv_omega)
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ]) ?_)
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ult, decide_eq_false_iff_not,
            BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sml0Sz < 2 ^ 64)]; omega) rfl ?_
    d_env
    refine dragonWp_step (blkId := 33) rfl rfl ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hsml0_len_pos (by omega)
    d_env
    refine dragonWp_step (blkId := 34) rfl rfl ?_
    iterate 5 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [bv64_shl2_40 hsml0_len_le]
    have hmul_sml : ∀ (rem : Nat), 1 ≤ rem → rem ≤ sml0Sz →
        ∀ (arrCur : List (BitVec 32)) (carry : BitVec 64) (harrCur : arrCur.length = 40),
          carry.toNat < 2 ^ 32 →
          (∀ j, sml0Sz - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSml[j]'(by omega)) →
          bigVal (arrCur.take (sml0Sz - rem)) + carry.toNat * 2 ^ (32 * (sml0Sz - rem)) =
            bigVal (arrSml.take (sml0Sz - rem)) * 10 →
          (ptsTo (ab 0 + 184#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 sml0Sz)) ∗
           ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv1 (BitVec.ofNat 64 sv1Sz)) ∗
           ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
           ptsToU64 (ab 0) .full 0#64 ∗ Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              35 [.int .w64 (BitVec.ofNat 64 sml0Sz), .int .w64 (BitVec.ofNat 64 smh0Sz),
                  .int .w64 carry, .int .w64 (BitVec.ofNat 64 (4 * rem)),
                  .int .w64 (ab 0 + 184#64 + BitVec.ofNat 64 (4 * (sml0Sz - rem))),
                  .int .w64 10#64,
                  .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                  .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
                  .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                  .int .w64 (BitVec.ofNat 64 (bigOfNat sc0).length), .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur carry harrCur hcarry htail hinv
        let i := sml0Sz - (r + 1)
        have hi_lt : i < 40 := by omega
        refine dragonWp_step (blkId := 35) rfl rfl ?_
        refine wp_load_big_limb (base := ab 0 + 184#64) (arr := arrCur) (sz := BitVec.ofNat 64 sml0Sz)
          (i := i) harrCur hi_lt (by simp only [envGet, Val.as64]; rfl) ?_
        iterate 12 d_pure
        let prod : BitVec 64 := carry + (arrCur[i]'(by omega)).zeroExtend 64 * 0xa#64
        let arrNext := arrCur.set i (prod.truncate 32)
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        refine wp_store_big_limb (base := ab 0 + 184#64) (arr := arrCur) (sz := BitVec.ofNat 64 sml0Sz)
          (i := i) (v := prod.truncate 32) harrCur hi_lt
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl)
          (by simp only [envGet, List.getD_cons_zero]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        have hstep := dragon_mul10_step_eq (arrCur[i]'(by omega)) carry hcarry
        have hcur_eq : arrCur[i]'(by omega) = arrSml[i]'(by omega) := htail i (Nat.le_refl _) hi_lt
        have htakeNext : bigVal (arrNext.take (i + 1)) =
            bigVal (arrCur.take i) + 2 ^ (32 * i) * (prod.truncate 32).toNat := by
          rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
              Nat.min_eq_left (by omega),
              show arrNext.take i = arrCur.take i from list_take_set_of_le (Nat.le_refl i),
              show arrNext[i]'(by omega) = prod.truncate 32 by simp [arrNext, List.getElem_set_self],
              bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
        have htakeSml : bigVal (arrSml.take (i + 1)) =
            bigVal (arrSml.take i) + 2 ^ (32 * i) * (arrSml[i]'(by omega)).toNat := by
          rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
              Nat.min_eq_left (by omega), bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
        have hinvNext : bigVal (arrNext.take (i + 1)) +
            (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * (i + 1)) =
            bigVal (arrSml.take (i + 1)) * 10 := by
          rw [htakeNext, htakeSml, show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [← hcur_eq]
          exact dragon_mul10_inv_step hinv hstep.2
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSml[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (show i ≠ j by omega)]
          exact htail j (by omega) hj2
        cases r with
        | zero =>
          have hi1 : i + 1 = sml0Sz := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp only [envGet, List.getD_cons_zero, Val.asBool, bne_eq_false_iff_eq]) rfl ?_
          d_env
          have htkSml : bigVal (arrSml.take sml0Sz) = sml0 := by
            have h := bigVal_take_eq_of_zero_hi harrSml hsml0_len_le (Nat.le_refl 40)
              (fun j hj1 hj2 => getElem_bigArr_zero rfl hj1 hj2)
            rw [List.take_of_length_le (by omega), hvalSml] at h; exact h.symm
          have hinv_end : bigVal (arrNext.take sml0Sz) +
              (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * sml0Sz) = sml0 * 10 := by
            rw [← hi1, hinvNext, hi1, htkSml]
          have hz_hi : ∀ j, sml0Sz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
            intro j hj1 hj2
            rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero rfl hj1 hj2
          refine dragonWp_step (blkId := 36) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          by_cases hc0 : prod >>> ((32#64 : BitVec 64).toNat % 64) = 0#64
          · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq]; exact hc0) rfl ?_
            d_env
            have hval_n : bigVal arrNext = sml0 * 10 := by
              rw [hc0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinv_end
              have ht := bigVal_take_eq_of_zero_hi harrNext hsml0_len_le (Nat.le_refl 40) hz_hi
              rw [List.take_of_length_le (by omega)] at ht; rw [ht, hinv_end]
            exact dragonWp_conseq (by sep_perm)
              (hblk39 sv1Sz sml0Sz arrSv1 arrNext hsv1_p hsv1_le hsml0_len_pos hsml0_len_le
                haSv1 harrNext hvSv1 hval_n hzSv1 hz_hi)
          · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]; exact hc0) rfl ?_
            d_env
            have hc_pos : 0 < (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat := by
              have hne : (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat ≠ 0 :=
                fun h => hc0 (BitVec.eq_of_toNat_eq h)
              omega
            have hsz_lt40 : sml0Sz < 40 := by
              rcases Nat.lt_or_ge sml0Sz 40 with h | h
              · exact h
              · have heq40 : sml0Sz = 40 := by omega
                rw [heq40] at hinv_end
                have h1 : 1 * 2 ^ 1280 ≤ (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * 40) :=
                  Nat.mul_le_mul_right _ hc_pos
                omega
            refine dragonWp_step (blkId := 37) rfl rfl ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
                  exact bv64_ne_of_lt_scale hsz_lt40 (by omega)) rfl ?_
            d_env
            refine dragonWp_step (blkId := 38) rfl rfl ?_
            iterate 5 d_pure
            let arrPush := arrNext.set sml0Sz ((prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32)
            have harrPush : arrPush.length = 40 := by simp [arrPush, harrNext]
            refine wp_store_big_limb (base := ab 0 + 184#64) (arr := arrNext) (sz := BitVec.ofNat 64 sml0Sz)
              (i := sml0Sz) (v := (prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32) harrNext hsz_lt40
              (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
                  rw [bv64_shl2_40 hsml0_len_le]; rfl)
              (by simp only [envGet, List.getD_cons_zero]; rfl) ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
            d_env
            rw [show BitVec.ofNat 64 sml0Sz + 1#64 = BitVec.ofNat 64 (sml0Sz + 1) by bv_omega]
            have hz_push : ∀ j, sml0Sz + 1 ≤ j → (hj : j < 40) → arrPush[j]'(by omega) = 0#32 := by
              intro j hj1 hj2
              simp only [arrPush, List.getElem_set_ne (show sml0Sz ≠ j by omega)]
              exact hz_hi j (by omega) hj2
            have hval_push : bigVal arrPush = sml0 * 10 := by
              have ht := bigVal_take_eq_of_zero_hi harrPush (show sml0Sz + 1 ≤ 40 by omega) (Nat.le_refl 40) hz_push
              rw [List.take_of_length_le (by omega)] at ht
              rw [ht, List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
                  Nat.min_eq_left (by omega),
                  show arrPush.take sml0Sz = arrNext.take sml0Sz from list_take_set_of_le (Nat.le_refl _),
                  show arrPush[sml0Sz]'(by omega) = (prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32 by
                    simp [arrPush, List.getElem_set_self],
                  bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
              have htr : ((prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32).toNat =
                  (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat := by
                simp only [BitVec.truncate, BitVec.toNat_setWidth]
                exact Nat.mod_eq_of_lt hstep.1
              rw [htr, Nat.mul_comm]; exact hinv_end
            exact dragonWp_conseq (by sep_perm)
              (hblk39 sv1Sz (sml0Sz + 1) arrSv1 arrPush hsv1_p hsv1_le (by omega) (by omega)
                haSv1 harrPush hvSv1 hval_push hzSv1 hz_push)
        | succ r' =>
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_4_ne_4_scale (by omega) (by omega)
          d_env
          have hstep_i : sml0Sz - (r' + 1) = i + 1 := by omega
          rw [bv64_4_succ_sub4 (r' + 1) (by omega), bv64_addr_add4 (ab 0) 184 i, ← hstep_i]
          exact ih (by omega) (by omega) arrNext (prod >>> ((32#64 : BitVec 64).toNat % 64)) harrNext
            hstep.1 (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    have h0_sub : sml0Sz - sml0Sz = 0 := Nat.sub_self sml0Sz
    have h0_p : ab 0 + BitVec.ofInt 64 184 = ab 0 + 184#64 + BitVec.ofNat 64 (4 * (sml0Sz - sml0Sz)) := by
      rw [h0_sub]; bv_omega
    rw [h0_p]
    exact dragonWp_conseq (by sep_perm)
      (hmul_sml sml0Sz hsml0_len_pos (Nat.le_refl _) arrSml 0#64 harrSml (by decide)
        (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil]))
  -- Start at Blk25: load sv0Sz, multiply sv0 by 10 -> Blk32
  refine dragonWp_step (blkId := 25) rfl rfl ?_
  d_pure
  refine wp_load_big_size (base := ab 0 + 16#64) (arr := arrSv) (sz := BitVec.ofNat 64 sv0Sz) harrSv
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; try bv_omega) ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ult, decide_eq_false_iff_not,
          BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sv0Sz < 2 ^ 64)]; omega) rfl ?_
  d_env
  refine dragonWp_step (blkId := 26) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
    exact bv64_ofNat_ne_zero hsv0_len_pos (by omega)
  d_env
  refine dragonWp_step (blkId := 27) rfl rfl ?_
  iterate 5 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hsv0_len_le]
  have hmul_sv : ∀ (rem : Nat), 1 ≤ rem → rem ≤ sv0Sz →
      ∀ (arrCur : List (BitVec 32)) (carry : BitVec 64) (harrCur : arrCur.length = 40),
        carry.toNat < 2 ^ 32 →
        (∀ j, sv0Sz - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
        bigVal (arrCur.take (sv0Sz - rem)) + carry.toNat * 2 ^ (32 * (sv0Sz - rem)) =
          bigVal (arrSv.take (sv0Sz - rem)) * 10 →
        (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 sv0Sz)) ∗
         ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 sml0Sz)) ∗
         ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
         ptsToU64 (ab 0) .full 0#64 ∗ Pframe) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            28 [.int .w64 (BitVec.ofNat 64 sv0Sz), .int .w64 carry,
                .int .w64 (BitVec.ofNat 64 smh0Sz), .int .w64 (BitVec.ofNat 64 (4 * rem)),
                .int .w64 (ab 0 + 16#64 + BitVec.ofNat 64 (4 * (sv0Sz - rem))),
                .int .w64 10#64,
                .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
                .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                .int .w64 (BitVec.ofNat 64 (bigOfNat sc0).length), .int .w64 (ab 0 + 1408#64)] := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr_le arrCur carry harrCur hcarry htail hinv
      let i := sv0Sz - (r + 1)
      have hi_lt : i < 40 := by omega
      refine dragonWp_step (blkId := 28) rfl rfl ?_
      refine wp_load_big_limb (base := ab 0 + 16#64) (arr := arrCur) (sz := BitVec.ofNat 64 sv0Sz)
        (i := i) harrCur hi_lt (by simp only [envGet, Val.as64]; rfl) ?_
      iterate 12 d_pure
      let prod : BitVec 64 := carry + (arrCur[i]'(by omega)).zeroExtend 64 * 0xa#64
      let arrNext := arrCur.set i (prod.truncate 32)
      have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
      refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrCur) (sz := BitVec.ofNat 64 sv0Sz)
        (i := i) (v := prod.truncate 32) harrCur hi_lt
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl)
        (by simp only [envGet, List.getD_cons_zero]; rfl) ?_
      d_pure
      apply wpOps_nil_erased
      have hstep := dragon_mul10_step_eq (arrCur[i]'(by omega)) carry hcarry
      have hcur_eq : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (Nat.le_refl _) hi_lt
      have htakeNext : bigVal (arrNext.take (i + 1)) =
          bigVal (arrCur.take i) + 2 ^ (32 * i) * (prod.truncate 32).toNat := by
        rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
            Nat.min_eq_left (by omega),
            show arrNext.take i = arrCur.take i from list_take_set_of_le (Nat.le_refl i),
            show arrNext[i]'(by omega) = prod.truncate 32 by simp [arrNext, List.getElem_set_self],
            bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
      have htakeSv : bigVal (arrSv.take (i + 1)) =
          bigVal (arrSv.take i) + 2 ^ (32 * i) * (arrSv[i]'(by omega)).toNat := by
        rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
            Nat.min_eq_left (by omega), bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
      have hinvNext : bigVal (arrNext.take (i + 1)) +
          (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * (i + 1)) =
          bigVal (arrSv.take (i + 1)) * 10 := by
        rw [htakeNext, htakeSv, show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
        rw [← hcur_eq]
        exact dragon_mul10_inv_step hinv hstep.2
      have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
        intro j hj1 hj2
        simp only [arrNext, List.getElem_set_ne (show i ≠ j by omega)]
        exact htail j (by omega) hj2
      cases r with
      | zero =>
        have hi1 : i + 1 = sv0Sz := by omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp only [envGet, List.getD_cons_zero, Val.asBool, bne_eq_false_iff_eq]) rfl ?_
        d_env
        have htkSv : bigVal (arrSv.take sv0Sz) = sv0 := by
          have h := bigVal_take_eq_of_zero_hi harrSv hsv0_len_le (Nat.le_refl 40)
            (fun j hj1 hj2 => getElem_bigArr_zero rfl hj1 hj2)
          rw [List.take_of_length_le (by omega), hvalSv] at h; exact h.symm
        have hinv_end : bigVal (arrNext.take sv0Sz) +
            (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * sv0Sz) = sv0 * 10 := by
          rw [← hi1, hinvNext, hi1, htkSv]
        have hz_hi : ∀ j, sv0Sz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
          intro j hj1 hj2
          rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero rfl hj1 hj2
        refine dragonWp_step (blkId := 29) rfl rfl ?_
        d_pure; d_pure
        apply wpOps_nil_erased
        by_cases hc0 : prod >>> ((32#64 : BitVec 64).toNat % 64) = 0#64
        · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq]; exact hc0) rfl ?_
          d_env
          have hval_n : bigVal arrNext = sv0 * 10 := by
            rw [hc0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinv_end
            have ht := bigVal_take_eq_of_zero_hi harrNext hsv0_len_le (Nat.le_refl 40) hz_hi
            rw [List.take_of_length_le (by omega)] at ht; rw [ht, hinv_end]
          exact hblk32 sv0Sz arrNext hsv0_len_pos hsv0_len_le harrNext hval_n hz_hi
        · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]; exact hc0) rfl ?_
          d_env
          have hc_pos : 0 < (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat := by
            have hne : (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat ≠ 0 :=
              fun h => hc0 (BitVec.eq_of_toNat_eq h)
            omega
          have hsz_lt40 : sv0Sz < 40 := by
            rcases Nat.lt_or_ge sv0Sz 40 with h | h
            · exact h
            · have heq40 : sv0Sz = 40 := by omega
              rw [heq40] at hinv_end
              have h1 : 1 * 2 ^ 1280 ≤ (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ (32 * 40) :=
                Nat.mul_le_mul_right _ hc_pos
              omega
          refine dragonWp_step (blkId := 30) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
                exact bv64_ne_of_lt_scale hsz_lt40 (by omega)) rfl ?_
          d_env
          refine dragonWp_step (blkId := 31) rfl rfl ?_
          iterate 5 d_pure
          let arrPush := arrNext.set sv0Sz ((prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32)
          have harrPush : arrPush.length = 40 := by simp [arrPush, harrNext]
          refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrNext) (sz := BitVec.ofNat 64 sv0Sz)
            (i := sv0Sz) (v := (prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32) harrNext hsz_lt40
            (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
                rw [bv64_shl2_40 hsv0_len_le]; rfl)
            (by simp only [envGet, List.getD_cons_zero]; rfl) ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
          d_env
          rw [show BitVec.ofNat 64 sv0Sz + 1#64 = BitVec.ofNat 64 (sv0Sz + 1) by bv_omega]
          have hz_push : ∀ j, sv0Sz + 1 ≤ j → (hj : j < 40) → arrPush[j]'(by omega) = 0#32 := by
            intro j hj1 hj2
            simp only [arrPush, List.getElem_set_ne (show sv0Sz ≠ j by omega)]
            exact hz_hi j (by omega) hj2
          have hval_push : bigVal arrPush = sv0 * 10 := by
            have ht := bigVal_take_eq_of_zero_hi harrPush (show sv0Sz + 1 ≤ 40 by omega) (Nat.le_refl 40) hz_push
            rw [List.take_of_length_le (by omega)] at ht
            rw [ht, List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
                Nat.min_eq_left (by omega),
                show arrPush.take sv0Sz = arrNext.take sv0Sz from list_take_set_of_le (Nat.le_refl _),
                show arrPush[sv0Sz]'(by omega) = (prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32 by
                  simp [arrPush, List.getElem_set_self],
                bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
            have htr : ((prod >>> ((32#64 : BitVec 64).toNat % 64)).truncate 32).toNat =
                (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat := by
              simp only [BitVec.truncate, BitVec.toNat_setWidth]
              exact Nat.mod_eq_of_lt hstep.1
            rw [htr, Nat.mul_comm]; exact hinv_end
          exact hblk32 (sv0Sz + 1) arrPush (by omega) (by omega) harrPush hval_push hz_push
      | succ r' =>
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
          exact bv64_4_ne_4_scale (by omega) (by omega)
        d_env
        have hstep_i : sv0Sz - (r' + 1) = i + 1 := by omega
        rw [bv64_4_succ_sub4 (r' + 1) (by omega), bv64_addr_add4 (ab 0) 16 i, ← hstep_i]
        exact ih (by omega) (by omega) arrNext (prod >>> ((32#64 : BitVec 64).toNat % 64)) harrNext
          hstep.1 (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
  have h0_sub : sv0Sz - sv0Sz = 0 := Nat.sub_self sv0Sz
  have h0_p : ab 0 + BitVec.ofInt 64 16 = ab 0 + 16#64 + BitVec.ofNat 64 (4 * (sv0Sz - sv0Sz)) := by
    rw [h0_sub]; bv_omega
  rw [h0_p]
  exact hmul_sv sv0Sz hsv0_len_pos (Nat.le_refl _) arrSv 0#64 harrSv (by decide)
    (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])


end VerifiedLibraries.RustStd

end
