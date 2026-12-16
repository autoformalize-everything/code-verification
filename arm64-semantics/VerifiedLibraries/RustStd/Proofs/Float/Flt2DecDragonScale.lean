/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpScale25

/-!
# `dragon::format_shortest` V4 `10^k` Scaling & `bumpK` Dispatch (`Blk11..Blk24 -> Blk49`)
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonScale`)

Internal proof module (privately imported by `Flt2DecDragon`), factored into three flat leaves:
- `dragon_blk18_to_49_ok` (`Blk18..Blk24`): compares `sc0` vs `upper = sv0 + smh0`,
  dispatches on `bumpK` to `Blk24` (`k := k0 + 1`) or `Blk25` (`dragon_blk25_to_46_ok`),
  and hands off to `dragon_blk46_to_49_ok`.
- `dragon_blk12_to_49_ok` (`Blk12..Blk17`): adds `smh0` into `upper` and jumps to `Blk18`.
- `dragon_blk11_to_49_ok` (`Blk11`): executes the final `dragon::mul_pow10` call, copies
  `sv0` into `upper`, and jumps to `Blk12`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 FloatV4

private theorem dragon_k_add1_eq_s {kBv0 : BitVec 64} {k0 : Int}
    (hk0 : (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0) :
    ((((kBv0.truncate 32 + 1#32).zeroExtend 64).truncate 32).truncate 16) = BitVec.ofInt 16 (k0 + 1) := by
  have h1 : (((kBv0.truncate 32 + 1#32).zeroExtend 64).truncate 32).truncate 16 =
      (kBv0.truncate 32).truncate 16 + 1#16 := by bv_solve
  rw [h1, hk0, BitVec.ofInt_add]; rfl

private theorem bv64_ofNat_ne_one_s {n : Nat} (h1 : 2 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 1#64 := by
  intro h
  have ht : (BitVec.ofNat 64 n).toNat = 1 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at ht; omega

private theorem bv64_ofNat_add1_s (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by bv_omega

private theorem bv64_up_limb_addr (base : BitVec 64) (i : Nat) :
    base + 1212#64 + BitVec.ofNat 64 (4 * (i + 1)) = base + 1216#64 + BitVec.ofNat 64 (4 * i) := by
  bv_omega

private theorem bv64_sc_limb_addr (base : BitVec 64) (i : Nat) :
    base + 520#64 + BitVec.ofNat 64 (4 * (i + 1)) + 0xfffffffffffffffc#64 = base + 520#64 + BitVec.ofNat 64 (4 * i) := by
  bv_omega

/-! ## 1. `Blk18..Blk24 -> Blk46/Blk25 -> Blk49` -/

private theorem dragon_blk18_to_49_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv0 sml0 smh0 sc0 upSz : Nat} {k0 : Int} {kBv0 : BitVec 64}
    {upArr : List (BitVec 32)}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsv0_pos : 0 < sv0) (hsml0_pos : 0 < sml0) (hsmh0_pos : 0 < smh0) (hsc0_pos : 0 < sc0)
    (hsv0_lt : sv0 < 2 ^ 1280) (hsml0_lt : sml0 < 2 ^ 1280) (hsmh0_lt : smh0 < 2 ^ 1280)
    (hsc0_lt : sc0 < 2 ^ 1280) (hsc8_lt : 8 * sc0 < 2 ^ 1280)
    (hk0_eq : (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0)
    (hupArr : upArr.length = 40) (hupSz_le : upSz ≤ 40)
    (hupVal : bigVal upArr = sv0 + smh0)
    (hupZero : ∀ j, upSz ≤ j → (hj : j < 40) → upArr[j]'(by omega) = 0#32)
    (hst_eq : dragonInitState mant minus plus exp inclusive =
      if (if inclusive then sc0 ≤ sv0 + smh0 else sc0 < sv0 + smh0) then
        (k0 + 1, sv0, sml0, smh0, sc0)
      else
        (k0, sv0 * 10, sml0 * 10, smh0 * 10, sc0))
    (hpostValid : dragonPostInitValid mant minus plus exp inclusive bufLen
      (dragonInitState mant minus plus exp inclusive)) :
    (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 (bigOfNat sv0).length)) ∗
     Big32x40Own (ab 0 + 16#64) sv0 ∗
     Big32x40Own (ab 0 + 184#64) sml0 ∗
     Big32x40Own (ab 0 + 352#64) smh0 ∗
     Big32x40Own (ab 0 + 520#64) sc0 ∗
     ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        18 [.int .w64 (BitVec.ofNat 64 upSz), .int .w64 (BitVec.ofNat 64 (bigOfNat smh0).length),
            .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
            .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
            .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)), .int .w64 (ab 0 + 1408#64)] := by
  let sv0Sz := (bigOfNat sv0).length
  let sml0Sz := (bigOfNat sml0).length
  let smh0Sz := (bigOfNat smh0).length
  let sc0Sz := (bigOfNat sc0).length
  have hsv0_len_pos : 1 ≤ sv0Sz := (bigOfNat_pos_bounds hsv0_pos).1
  have hsml0_len_pos : 1 ≤ sml0Sz := (bigOfNat_pos_bounds hsml0_pos).1
  have hsmh0_len_pos : 1 ≤ smh0Sz := (bigOfNat_pos_bounds hsmh0_pos).1
  have hsv0_len_le : sv0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsv0_lt)
  have hsml0_len_le : sml0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsml0_lt)
  have hsmh0_len_le : smh0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsmh0_lt)
  have hsc0_len_le : sc0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsc0_lt)
  let arrSc := bigOfNat sc0 ++ List.replicate (40 - sc0Sz) 0#32
  have harrSc : arrSc.length = 40 := by simp [arrSc, sc0Sz]; omega
  have hvalSc : bigVal arrSc = sc0 := by
    simp only [arrSc, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  -- Open Big32x40Own sc0 for reading
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 520#64).toNat + 168 ≤ 2 ^ 64 ∧ sc0Sz ≤ 40⌝ ∗
      (ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 sc0Sz)) ∗
       ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 sv0Sz)) ∗
       Big32x40Own (ab 0 + 16#64) sv0 ∗
       Big32x40Own (ab 0 + 184#64) sml0 ∗
       Big32x40Own (ab 0 + 352#64) smh0 ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 520#64) (v := sc0)) Entails.rfl) (by sep_perm))
  refine dragonWp_pure_left ?_; rintro ⟨hb_sc, _⟩
  have hclose_sc : ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 sc0Sz)) ⊢
      Big32x40Own (ab 0 + 520#64) sc0 := dragon_ptsTo_bigBuf_to_own hb_sc hsc0_len_le
  -- Blk23 handler
  have hblk23 : ∀ (ordBv : BitVec 64),
      ((sc0 < sv0 + smh0 → ordBv = 0xffffffff#64) ∧
       (sc0 = sv0 + smh0 → ordBv = 0#64) ∧
       (sv0 + smh0 < sc0 → ordBv = 1#64)) →
      (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 sc0Sz)) ∗
       Big32x40Own (ab 0 + 16#64) sv0 ∗
       Big32x40Own (ab 0 + 184#64) sml0 ∗
       Big32x40Own (ab 0 + 352#64) smh0 ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          23 [.int .w64 ordBv, .int .w64 (BitVec.ofNat 64 smh0Sz),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 sc0Sz), .int .w64 (ab 0 + 1408#64)] := by
    intro ordBv hord
    have hup_to_uninit :
        ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ⊢
          |==> ptsToUninit (ab 0 + 1216#64) 168 := by
      simpa [bigBufBytes_length hupArr] using
        (ptsTo_uninit_of_full (addr := ab 0 + 1216#64) (bs := bigBufBytes upArr (BitVec.ofNat 64 upSz)))
    have htrunc_incl : (BitVec.ofNat 64 (if inclusive then 1 else 0)).truncate 32 =
        BitVec.ofNat 32 (if inclusive then 1 else 0) := by cases inclusive <;> decide
    have hsle := dragon_ord_cond_sle inclusive sc0 (sv0 + smh0) ordBv hord
    have hpure_init : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
        dragonFormatShortestFromInit inclusive bufLen (dragonInitState mant minus plus exp inclusive) := rfl
    rw [hst_eq] at hpostValid hpure_init
    refine dragonWp_step (blkId := 23) rfl rfl ?_
    iterate 4 d_pure
    apply wpOps_nil_erased
    by_cases hbump : (if inclusive then sc0 ≤ sv0 + smh0 else sc0 < sv0 + smh0)
    · have hsle_f : (BitVec.ofNat 32 (if inclusive then 1 else 0)).sle ((ordBv.truncate 8).signExtend 32) = false := by
        rw [hsle]
        cases inclusive <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbump ⊢ <;> simp [hbump]
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]; exact hsle_f) rfl ?_
      d_env
      simp only [hbump, ↓reduceIte] at hpostValid hpure_init
      rcases hpostValid with ⟨_, _, _, hsafe0, hdlen0⟩
      refine dragonWp_step (blkId := 24) rfl rfl ?_
      iterate 5 d_pure
      refine wpOps_bupd_before_store (Q :=
          ptsToUninit (ab 0) 8 ∗
          (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ∗
           ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 sc0Sz)) ∗
           Big32x40Own (ab 0 + 16#64) sv0 ∗
           Big32x40Own (ab 0 + 184#64) sml0 ∗
           Big32x40Own (ab 0 + 352#64) smh0 ∗
           dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
           ptsToUninit bufPtr bufLen ∗
           ptsToUninit (ab 0 + 688#64) 168 ∗
           ptsToUninit (ab 0 + 864#64) 168 ∗
           ptsToUninit (ab 0 + 1040#64) 168)) ?_ ?_
      · exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono (bv64_u64_to_bupd_uninit (ptr := ab 0) (v := 0#64)) (bupd_intro _)) (bupd_sepConj _ _))
      refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 1 _ _ _ _ (ab 0)
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact BitVec.add_zero _) ?_
      apply wpOps_nil_erased
      refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      d_env
      refine dragonWp_conseq ?_
        (dragon_blk46_to_49_ok (k := k0 + 1) (kBv := (kBv0.truncate 32 + 1#32).zeroExtend 64)
          (svSz := sv0Sz) (smlSz := sml0Sz) (smhSz := smh0Sz)
          hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hsc0_pos hsc8_lt
          hsv0_len_pos hsv0_len_le hsml0_len_pos hsml0_len_le hsmh0_len_pos hsmh0_len_le
          (dragon_k_add1_eq_s hk0_eq) hsafe0 hdlen0 hpure_init hup_to_uninit)
      unfold ptsToU64
      have hr1 := dragon_own_to_raw (ptr := ab 0 + 16#64) (v := sv0)
      have hr2 := dragon_own_to_raw (ptr := ab 0 + 184#64) (v := sml0)
      have hr3 := dragon_own_to_raw (ptr := ab 0 + 352#64) (v := smh0)
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hr1 (sepConj_mono hr2 (sepConj_mono hr3 (sepConj_mono hclose_sc Entails.rfl))))
          (by sep_perm))
    · have hsle_t : (BitVec.ofNat 32 (if inclusive then 1 else 0)).sle ((ordBv.truncate 8).signExtend 32) = true := by
        rw [hsle]
        cases inclusive <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbump ⊢ <;> simp [hbump]
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp only [envGet, List.getD_cons_zero, Val.asBool, htrunc_incl]; exact hsle_t) rfl ?_
      d_env
      simp only [hbump, ↓reduceIte] at hpostValid hpure_init
      rcases hpostValid with ⟨hsv10, hsml10, hsmh10, hsafe1, hdlen1⟩
      refine dragonWp_conseq (Q :=
          ptsToU64 (ab 0) .full 0#64 ∗
          Big32x40Own (ab 0 + 16#64) sv0 ∗
          Big32x40Own (ab 0 + 184#64) sml0 ∗
          Big32x40Own (ab 0 + 352#64) smh0 ∗
          (dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
           ptsToUninit bufPtr bufLen ∗
           Big32x40Own (ab 0 + 520#64) sc0 ∗
           ptsToUninit (ab 0 + 688#64) 168 ∗
           ptsToUninit (ab 0 + 864#64) 168 ∗
           ptsToUninit (ab 0 + 1040#64) 168 ∗
           ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)))) ?_ ?_
      · exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hclose_sc Entails.rfl) (by sep_perm))
      refine dragon_blk25_to_46_ok hsv0_pos hsml0_pos hsmh0_pos hsv0_lt hsml0_lt hsmh0_lt
        hsv10 hsml10 hsmh10 ?_
      intro sv1Sz sml1Sz smh1Sz hsv1_p hsv1_le hsml1_p hsml1_le hsmh1_p hsmh1_le
      refine dragonWp_conseq (by sep_perm)
        (dragon_blk46_to_49_ok (k := k0) (kBv := kBv0)
          (svSz := sv1Sz) (smlSz := sml1Sz) (smhSz := smh1Sz)
          hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hsc0_pos hsc8_lt
          hsv1_p hsv1_le hsml1_p hsml1_le hsmh1_p hsmh1_le
          hk0_eq hsafe1 hdlen1 hpure_init hup_to_uninit)
  -- Step Blk18 -> Blk19 -> Blk20..22 -> Blk23
  refine dragonWp_step (blkId := 18) rfl rfl ?_
  d_pure
  refine wp_load_big_size (base := ab 0 + 520#64) (arr := arrSc) (sz := BitVec.ofNat 64 sc0Sz) harrSc
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_store_big_size (base := ab 0 + 1216#64) (arr := upArr)
      (sz := BitVec.ofNat 64 sv0Sz) (sz' := BitVec.ofNat 64 upSz) hupArr
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _)
      (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ]) ?_)
  iterate 4 d_pure
  apply wpOps_nil_erased
  let mCmp := max upSz sc0Sz
  have hmCmp_le : mCmp ≤ 40 := by omega
  have hmaxC := bv64_max_val_eq hupSz_le hsc0_len_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool]
    rw [hmaxC]; simp only [↓reduceIte, ↓reduceDIte, BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mCmp < 2 ^ 64)]; omega
  d_env
  rw [hmaxC]; simp only [↓reduceIte]
  refine dragonWp_step (blkId := 19) rfl rfl ?_
  iterate 7 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hmCmp_le,
      ab_sub2_eq (ab 0) 1408#64 192#64 4#64 1212#64,
      ab_add_eq_self (ab 0) (BitVec.ofInt 64 520) 520#64]
  -- Descending comparison loop at Blk20..22 (sc0 vs upper)
  have hcmp : ∀ (idx : Nat), idx ≤ mCmp →
      (∀ j, idx ≤ j → (hj : j < 40) → arrSc[j]'(by omega) = upArr[j]'(by omega)) →
      (ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 upSz)) ∗
       ptsTo (ab 0 + 520#64) .full (bigBufBytes arrSc (BitVec.ofNat 64 sc0Sz)) ∗
       Big32x40Own (ab 0 + 16#64) sv0 ∗
       Big32x40Own (ab 0 + 184#64) sml0 ∗
       Big32x40Own (ab 0 + 352#64) smh0 ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          20 [.int .w64 (BitVec.ofNat 64 (4 * idx)), .int .w64 (BitVec.ofNat 64 smh0Sz),
              .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 sc0Sz), .int .w64 (ab 0 + 1408#64)] := by
    intro idx
    induction idx with
    | zero =>
      intro _ heq_all
      have harr_eq : arrSc = upArr := List.ext_getElem (by omega) fun j hj1 _ => heq_all j (Nat.zero_le j) (by omega)
      have heq_val : sc0 = sv0 + smh0 := by rw [← hvalSc, ← hupVal, harr_eq]
      refine dragonWp_step (blkId := 20) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [envGet, Val.asBool]) rfl ?_
      d_env
      exact hblk23 0#64 ⟨fun h => by omega, fun _ => rfl, fun h => by omega⟩
    | succ i ih =>
      intro hi_le heq_hi
      have hi_lt : i < 40 := by omega
      refine dragonWp_step (blkId := 20) rfl rfl ?_
      d_pure; d_pure
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
      · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
        exact bv64_ofNat_ne_zero (by omega) (by omega)
      d_env
      refine dragonWp_step (blkId := 21) rfl rfl ?_
      d_pure; d_pure
      refine wp_load_big_limb (base := ab 0 + 1216#64) (arr := upArr) (sz := BitVec.ofNat 64 upSz)
        (i := i) hupArr hi_lt (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact bv64_up_limb_addr (ab 0) i) ?_
      iterate 4 d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 520#64) (arr := arrSc) (sz := BitVec.ofNat 64 sc0Sz)
          (i := i) harrSc hi_lt (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact bv64_sc_limb_addr (ab 0) i) ?_)
      d_pure; d_pure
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
        refine dragonWp_step (blkId := 22) rfl rfl ?_
        iterate 9 d_pure
        apply wpOps_nil_erased
        refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
        d_env
        have hne_nat : (arrSc[i]'(by omega)).toNat ≠ (upArr[i]'(by omega)).toNat :=
          fun h => heqi (BitVec.eq_of_toNat_eq h)
        by_cases hge : (upArr[i]'(by omega)).toNat ≤ (arrSc[i]'(by omega)).toNat
        · have hlt_up : sv0 + smh0 < sc0 := by
            rw [← hupVal, ← hvalSc]
            exact bigVal_lt_of_msb_lt hupArr harrSc hi_lt
              (fun j hj1 hj2 => (heq_hi j (by omega) hj2).symm) (Nat.lt_of_le_of_ne hge hne_nat.symm)
          have hule : (upArr[i]'(by omega)).ule (arrSc[i]'(by omega)) = true := by simp [BitVec.ule, hge]
          have hbeq : (arrSc[i]'(by omega) == upArr[i]'(by omega)) = false := beq_false_of_ne heqi
          simp only [hule, hbeq, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact dragonWp_conseq (by sep_perm)
            (hblk23 1#64 ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩)
        · have hlt_sc : sc0 < sv0 + smh0 := by
            rw [← hvalSc, ← hupVal]
            exact bigVal_lt_of_msb_lt harrSc hupArr hi_lt
              (fun j hj1 hj2 => heq_hi j (by omega) hj2) (Nat.lt_of_not_le hge)
          have hule : (upArr[i]'(by omega)).ule (arrSc[i]'(by omega)) = false := by simp [BitVec.ule, hge]
          simp only [hule, Bool.false_eq_true, ↓reduceIte]
          exact dragonWp_conseq (by sep_perm)
            (hblk23 0xffffffff#64 ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩)
  exact hcmp mCmp (Nat.le_refl _) fun j hj1 hj2 => by
    rw [getElem_bigArr_zero rfl (by omega) hj2, hupZero j (by omega) hj2]

/-! ## 2. `Blk12..Blk17 -> Blk18`: Compute `upper := sv0 + smh0` -/

private theorem dragon_blk12_to_49_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv0 sml0 smh0 sc0 : Nat} {k0 : Int} {kBv0 : BitVec 64}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsv0_pos : 0 < sv0) (hsml0_pos : 0 < sml0) (hsmh0_pos : 0 < smh0) (hsc0_pos : 0 < sc0)
    (hsv0_lt : sv0 < 2 ^ 1280) (hsml0_lt : sml0 < 2 ^ 1280) (hsmh0_lt : smh0 < 2 ^ 1280)
    (hsc0_lt : sc0 < 2 ^ 1280) (hup0_lt : sv0 + smh0 < 2 ^ 1280) (hsc8_lt : 8 * sc0 < 2 ^ 1280)
    (hk0_eq : (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0)
    (hst_eq : dragonInitState mant minus plus exp inclusive =
      if (if inclusive then sc0 ≤ sv0 + smh0 else sc0 < sv0 + smh0) then
        (k0 + 1, sv0, sml0, smh0, sc0)
      else
        (k0, sv0 * 10, sml0 * 10, smh0 * 10, sc0))
    (hpostValid : dragonPostInitValid mant minus plus exp inclusive bufLen
      (dragonInitState mant minus plus exp inclusive)) :
    (ptsTo (ab 0 + 1216#64) .full
        (bigBufBytes (bigOfNat sv0 ++ List.replicate (40 - (bigOfNat sv0).length) 0#32)
          (BitVec.ofNat 64 (bigOfNat sv0).length)) ∗
     Big32x40Own (ab 0 + 16#64) sv0 ∗
     Big32x40Own (ab 0 + 184#64) sml0 ∗
     Big32x40Own (ab 0 + 352#64) smh0 ∗
     Big32x40Own (ab 0 + 520#64) sc0 ∗
     ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        12 [.int .w64 (BitVec.ofNat 64 (max (bigOfNat smh0).length (bigOfNat sv0).length)),
            .int .w64 (BitVec.ofNat 64 (bigOfNat smh0).length),
            .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
            .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
            .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)), .int .w64 (ab 0 + 1408#64)] := by
  let sv0Sz := (bigOfNat sv0).length
  let smh0Sz := (bigOfNat smh0).length
  have hsv0_len_pos : 1 ≤ sv0Sz := (bigOfNat_pos_bounds hsv0_pos).1
  have hsv0_len_le : sv0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsv0_lt)
  have hsmh0_len_le : smh0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsmh0_lt)
  let mAdd := max smh0Sz sv0Sz
  have hmAdd_pos : 1 ≤ mAdd := by omega
  have hmAdd_le : mAdd ≤ 40 := by omega
  let arrSv := bigOfNat sv0 ++ List.replicate (40 - sv0Sz) 0#32
  let arrSmh := bigOfNat smh0 ++ List.replicate (40 - smh0Sz) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, sv0Sz]; omega
  have harrSmh : arrSmh.length = 40 := by simp [arrSmh, smh0Sz]; omega
  have hvalSv : bigVal arrSv = sv0 := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  have hvalSmh : bigVal arrSmh = smh0 := by
    simp only [arrSmh, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, bigVal_bigOfNat]
  -- Open smh0 for reading
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ smh0Sz ≤ 40⌝ ∗
      (ptsTo (ab 0 + 1216#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 sv0Sz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
       Big32x40Own (ab 0 + 16#64) sv0 ∗
       Big32x40Own (ab 0 + 184#64) sml0 ∗
       Big32x40Own (ab 0 + 520#64) sc0 ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 352#64) (v := smh0)) Entails.rfl) (by sep_perm))
  refine dragonWp_pure_left ?_; rintro ⟨hb_smh, _⟩
  have hclose_smh : ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ⊢
      Big32x40Own (ab 0 + 352#64) smh0 := dragon_ptsTo_bigBuf_to_own hb_smh hsmh0_len_le
  refine dragonWp_step (blkId := 12) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
    exact bv64_ofNat_ne_zero hmAdd_pos (by omega)
  d_env
  refine dragonWp_step (blkId := 13) rfl rfl ?_
  iterate 6 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [BitVec.zero_or]
  have hadd : ∀ (rem : Nat), 1 ≤ rem → rem ≤ mAdd →
      ∀ (arrCur : List (BitVec 32)) (c : BitVec 64) (harrCur : arrCur.length = 40),
        (c = 0#64 ∨ c = 1#64) →
        (∀ j, mAdd - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
        bigVal (arrCur.take (mAdd - rem)) + c.toNat * 2 ^ (32 * (mAdd - rem)) =
          bigVal (arrSv.take (mAdd - rem)) + bigVal (arrSmh.take (mAdd - rem)) →
        (ptsTo (ab 0 + 1216#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 sv0Sz)) ∗
         ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
         Big32x40Own (ab 0 + 16#64) sv0 ∗
         Big32x40Own (ab 0 + 184#64) sml0 ∗
         Big32x40Own (ab 0 + 520#64) sc0 ∗
         ptsToU64 (ab 0) .full 0#64 ∗
         dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
         ptsToUninit bufPtr bufLen ∗
         ptsToUninit (ab 0 + 688#64) 168 ∗
         ptsToUninit (ab 0 + 864#64) 168 ∗
         ptsToUninit (ab 0 + 1040#64) 168) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            14 [.int .w64 (BitVec.ofNat 64 mAdd), .int .w64 c,
                .int .w64 (BitVec.ofNat 64 smh0Sz),
                .int .w64 (ab 0 + 352#64 + BitVec.ofNat 64 (4 * (mAdd - rem))),
                .int .w64 (ab 0 + 1216#64 + BitVec.ofNat 64 (4 * (mAdd - rem))),
                .int .w64 (BitVec.ofNat 64 rem),
                .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
                .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)), .int .w64 (ab 0 + 1408#64)] := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr_le arrCur c harrCur hc htail hinv
      let i := mAdd - (r + 1)
      have hi_lt : i < 40 := by omega
      refine dragonWp_step (blkId := 14) rfl rfl ?_
      refine wp_load_big_limb (base := ab 0 + 1216#64) (arr := arrCur) (sz := BitVec.ofNat 64 sv0Sz)
        (i := i) harrCur hi_lt (by simp only [envGet, Val.as64]; rfl) ?_
      d_pure; d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 352#64) (arr := arrSmh) (sz := BitVec.ofNat 64 smh0Sz)
          (i := i) harrSmh hi_lt (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl) ?_)
      iterate 16 d_pure
      let cIn : Bool := decide (1 ≤ (c.truncate 32 &&& 1#32).toNat)
      have hcIn_eq : (1#32).ule (c.truncate 32 &&& 1#32) = cIn := dragon_sub_cIn_eq c
      let sum32 : BitVec 32 := evalAdc .w32 (arrSmh[i]'(by omega)) (arrCur[i]'(by omega)) cIn
      let cout : BitVec 64 := if evalAdcCarry .w32 (arrSmh[i]'(by omega)) (arrCur[i]'(by omega)) cIn then 1#64 else 0#64
      let arrNext := arrCur.set i sum32
      have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
      refine wpOps_conseq (by sep_perm)
        (wp_store_big_limb (base := ab 0 + 1216#64) (arr := arrCur) (sz := BitVec.ofNat 64 sv0Sz)
          (i := i) (v := sum32) harrCur hi_lt
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; rfl)
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hcIn_eq]; rfl) ?_)
      d_pure
      apply wpOps_nil_erased
      have hstep := dragon_add_step_v4 (arrSmh[i]'(by omega)) (arrCur[i]'(by omega)) c hc
      have hsum_val : sum32.toNat + cout.toNat * 2 ^ 32 =
          (arrCur[i]'(by omega)).toNat + (arrSmh[i]'(by omega)).toNat + c.toNat := by
        have hlo_eq : sum32 = evalAdc .w32 (arrCur[i]'(by omega)) (arrSmh[i]'(by omega)) cIn := by
          dsimp only [sum32, evalAdc]; rw [BitVec.add_comm (arrSmh[i]'(by omega))]
        have hcar_eq : evalAdcCarry .w32 (arrSmh[i]'(by omega)) (arrCur[i]'(by omega)) cIn =
            evalAdcCarry .w32 (arrCur[i]'(by omega)) (arrSmh[i]'(by omega)) cIn := by
          simp only [evalAdcCarry, Nat.add_comm (arrSmh[i]'(by omega)).toNat]
        have hco_eq : cout =
            BitVec.zeroExtend 64 (if !evalAdcCarry .w32 (arrCur[i]'(by omega)) (arrSmh[i]'(by omega)) cIn then 0#32 else 1#32) := by
          dsimp only [cout]; rw [hcar_eq]
          cases evalAdcCarry .w32 (arrCur[i]'(by omega)) (arrSmh[i]'(by omega)) cIn <;> decide
        have h4 := hstep.2
        rw [hlo_eq, hco_eq]
        dsimp only [cIn]; omega
      have hcur_eq : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (Nat.le_refl _) hi_lt
      have htakeNext : bigVal (arrNext.take (i + 1)) = bigVal (arrCur.take i) + 2 ^ (32 * i) * sum32.toNat := by
        rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
            Nat.min_eq_left (by omega),
            show arrNext.take i = arrCur.take i from list_take_set_of_le (Nat.le_refl i),
            show arrNext[i]'(by omega) = sum32 by simp [arrNext, List.getElem_set_self],
            bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
      have htakeSv : bigVal (arrSv.take (i + 1)) =
          bigVal (arrSv.take i) + 2 ^ (32 * i) * (arrSv[i]'(by omega)).toNat := by
        rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
            Nat.min_eq_left (by omega), bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
      have htakeSmh : bigVal (arrSmh.take (i + 1)) =
          bigVal (arrSmh.take i) + 2 ^ (32 * i) * (arrSmh[i]'(by omega)).toNat := by
        rw [List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
            Nat.min_eq_left (by omega), bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
      have hinvNext : bigVal (arrNext.take (i + 1)) + cout.toNat * 2 ^ (32 * (i + 1)) =
          bigVal (arrSv.take (i + 1)) + bigVal (arrSmh.take (i + 1)) := by
        rw [htakeNext, htakeSv, htakeSmh, show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
        rw [← hcur_eq]
        exact dragon_add_inv_step hinv hsum_val
      have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
        intro j hj1 hj2
        simp only [arrNext, List.getElem_set_ne (show i ≠ j by omega)]
        exact htail j (by omega) hj2
      have hsub1 := bv64_sub1_ofNat r
      cases r with
      | zero =>
        have hi1 : i + 1 = mAdd := by omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp only [envGet, List.getD_cons_zero, Val.asBool, bne_eq_false_iff_eq]) rfl ?_
        d_env
        have htkSv : bigVal (arrSv.take mAdd) = sv0 := by
          have h := bigVal_take_eq_of_zero_hi harrSv hmAdd_le (Nat.le_refl 40)
            (fun j hj1 hj2 => getElem_bigArr_zero rfl (by omega) hj2)
          rw [List.take_of_length_le (by omega), hvalSv] at h; exact h.symm
        have htkSmh : bigVal (arrSmh.take mAdd) = smh0 := by
          have h := bigVal_take_eq_of_zero_hi harrSmh hmAdd_le (Nat.le_refl 40)
            (fun j hj1 hj2 => getElem_bigArr_zero rfl (by omega) hj2)
          rw [List.take_of_length_le (by omega), hvalSmh] at h; exact h.symm
        have hinv_end : bigVal (arrNext.take mAdd) + cout.toNat * 2 ^ (32 * mAdd) = sv0 + smh0 := by
          rw [← hi1, hinvNext, hi1, htkSv, htkSmh]
        have hz_hi : ∀ j, mAdd ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
          intro j hj1 hj2
          rw [htailNext j (by omega) hj2]; exact getElem_bigArr_zero rfl (by omega) hj2
        refine dragonWp_step (blkId := 15) rfl rfl ?_
        iterate 3 d_pure
        apply wpOps_nil_erased
        by_cases hle_c : 2 ^ 32 ≤ (arrSmh[i]'(by omega)).toNat + (arrCur[i]'(by omega)).toNat + if cIn = true then 1 else 0
        · have hcout1 : cout = 1#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
          rw [hcout1] at hinv_end
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne, hcIn_eq]
            simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
          d_env
          have hmAdd_lt40 : mAdd < 40 := by
            rcases Nat.lt_or_ge mAdd 40 with h | h
            · exact h
            · have heq40 : mAdd = 40 := by omega
              rw [heq40] at hinv_end
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.one_mul] at hinv_end
              omega
          refine dragonWp_step (blkId := 16) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
                exact bv64_ne_of_lt_scale hmAdd_lt40 (by omega)) rfl ?_
          d_env
          refine dragonWp_step (blkId := 17) rfl rfl ?_
          iterate 6 d_pure
          let arrPush := arrNext.set mAdd 1#32
          have harrPush : arrPush.length = 40 := by simp [arrPush, harrNext]
          refine wp_store_big_limb (base := ab 0 + 1216#64) (arr := arrNext) (sz := BitVec.ofNat 64 sv0Sz)
            (i := mAdd) (v := 1#32) harrNext hmAdd_lt40
            (by simp only [envGet, List.getD_cons_zero, Val.as64]
                rw [bv64_shl2_40 hmAdd_le, ab_sub_eq (ab 0) 1408#64 192#64 1216#64])
            (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ]) ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
          d_env
          rw [bv64_ofNat_add1_s]
          have hz_push : ∀ j, mAdd + 1 ≤ j → (hj : j < 40) → arrPush[j]'(by omega) = 0#32 := by
            intro j hj1 hj2
            simp only [arrPush, List.getElem_set_ne (show mAdd ≠ j by omega)]
            exact hz_hi j (by omega) hj2
          have hval_push : bigVal arrPush = sv0 + smh0 := by
            have ht := bigVal_take_eq_of_zero_hi harrPush (show mAdd + 1 ≤ 40 by omega) (Nat.le_refl 40) hz_push
            rw [List.take_of_length_le (by omega)] at ht
            rw [ht, List.take_succ_eq_append_getElem (by omega), bigVal_append, List.length_take,
                Nat.min_eq_left (by omega),
                show arrPush.take mAdd = arrNext.take mAdd from list_take_set_of_le (Nat.le_refl _),
                show arrPush[mAdd]'(by omega) = 1#32 by simp [arrPush, List.getElem_set_self],
                bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
            simpa [BitVec.toNat_ofNat] using hinv_end
          refine dragonWp_conseq ?_
            (dragon_blk18_to_49_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64
              hsv0_pos hsml0_pos hsmh0_pos hsc0_pos hsv0_lt hsml0_lt hsmh0_lt hsc0_lt hsc8_lt
              hk0_eq harrPush (by omega) hval_push hz_push hst_eq hpostValid)
          exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hclose_smh Entails.rfl) (by sep_perm))
        · have hcout0 : cout = 0#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
          rw [hcout0] at hinv_end
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq, hcIn_eq]
            simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]; decide
          d_env
          have hval_n : bigVal arrNext = sv0 + smh0 := by
            rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinv_end
            have ht := bigVal_take_eq_of_zero_hi harrNext hmAdd_le (Nat.le_refl 40) hz_hi
            rw [List.take_of_length_le (by omega)] at ht; rw [ht, hinv_end]
          refine dragonWp_conseq ?_
            (dragon_blk18_to_49_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64
              hsv0_pos hsml0_pos hsmh0_pos hsc0_pos hsv0_lt hsml0_lt hsmh0_lt hsc0_lt hsc8_lt
              hk0_eq harrNext hmAdd_le hval_n hz_hi hst_eq hpostValid)
          exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hclose_smh Entails.rfl) (by sep_perm))
      | succ r' =>
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
          exact bv64_ofNat_ne_one_s (by omega) (by omega)
        d_env
        have hstep_i : mAdd - (r' + 1) = i + 1 := by omega
        simp only [hcIn_eq, hsub1]
        rw [bv64_addr_add4 (ab 0) 1216 i, bv64_addr_add4 (ab 0) 352 i, ← hstep_i]
        by_cases hle_c : 2 ^ 32 ≤ (arrSmh[i]'(by omega)).toNat + (arrCur[i]'(by omega)).toNat + if cIn = true then 1 else 0
        · have hcout1 : cout = 1#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
          rw [hcout1] at hinvNext
          simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact dragonWp_conseq (by sep_perm)
            (ih (by omega) (by omega) arrNext 1#64 harrNext (Or.inr rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext))
        · have hcout0 : cout = 0#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
          rw [hcout0] at hinvNext
          simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]
          exact dragonWp_conseq (by sep_perm)
            (ih (by omega) (by omega) arrNext 0#64 harrNext (Or.inl rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext))
  have h0_sub : mAdd - mAdd = 0 := Nat.sub_self mAdd
  have h0_up : ab 0 + 1408#64 - 192#64 = ab 0 + 1216#64 + BitVec.ofNat 64 (4 * (mAdd - mAdd)) := by
    rw [h0_sub, ab_sub_eq (ab 0) 1408#64 192#64 1216#64, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]
  have h0_smh : ab 0 + BitVec.ofInt 64 352 = ab 0 + 352#64 + BitVec.ofNat 64 (4 * (mAdd - mAdd)) := by
    rw [h0_sub, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl
  rw [h0_up, h0_smh]
  exact hadd mAdd hmAdd_pos (Nat.le_refl _) arrSv 0#64 harrSv (Or.inl rfl)
    (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])

/-! ## 3. `Blk11 -> Blk12`: Final `mul_pow10` Call & Copy `sv0 -> upper` -/

private def dragonBlk11TailOps : List Op :=
  [.pure (.allocaAddr 0 144) [], .load (.w128) 0, .pure (.const (.w64) 0x0000000000000010#64) [],
   .pure (.bin (.add) (.w64)) [2, 0], .load (.w128) 0, .pure (.allocaAddr 0 176) [], .load (.w64) 0,
   .pure (.allocaAddr 0 512) [], .load (.w64) 0, .pure (.const (.w64) 0xffffffffffffffe0#64) [],
   .pure (.bin (.add) (.w64)) [11, 0], .store (.w64) 0 4, .pure (.const (.w64) 0xffffffffffffffc0#64) [],
   .pure (.bin (.add) (.w64)) [13, 0], .store (.w128) 0 11, .pure (.const (.w64) 0x0000000000000010#64) [],
   .pure (.bin (.add) (.w64)) [1, 0], .store (.w128) 0 10, .pure (.allocaAddr 0 80) [], .load (.w128) 0,
   .pure (.const (.w64) 0x0000000000000010#64) [], .pure (.bin (.add) (.w64)) [2, 0], .load (.w128) 0,
   .pure (.cmp (CmpPred.ugt) (.w64)) [11, 13], .pure (.select (.int (.w64))) [0, 12, 14],
   .pure (.const (.w64) 0xffffffffffffff80#64) [], .pure (.bin (.add) (.w64)) [24, 0], .store (.w128) 0 7,
   .pure (.const (.w64) 0x0000000000000010#64) [], .pure (.bin (.add) (.w64)) [1, 0], .store (.w128) 0 6,
   .pure (.allocaAddr 0 112) [], .load (.w128) 0, .pure (.const (.w64) 0x0000000000000010#64) [],
   .pure (.bin (.add) (.w64)) [2, 0], .load (.w128) 0, .pure (.const (.w64) 0x0000000000000028#64) [],
   .pure (.const (.w64) 0xffffffffffffffa0#64) [], .pure (.bin (.add) (.w64)) [34, 0], .store (.w128) 0 6,
   .pure (.const (.w64) 0x0000000000000010#64) [], .pure (.bin (.add) (.w64)) [1, 0], .store (.w128) 0 5,
   .pure (.allocaAddr 0 16) [], .load (.w128) 0, .pure (.const (.w64) 0x0000000000000010#64) [],
   .pure (.bin (.add) (.w64)) [2, 0], .load (.w128) 0, .pure (.const (.w64) 0xffffffffffffff40#64) [],
   .pure (.bin (.add) (.w64)) [43, 0], .store (.w128) 0 5, .pure (.const (.w64) 0x0000000000000010#64) [],
   .pure (.bin (.add) (.w64)) [1, 0], .store (.w128) 0 4, .pure (.allocaAddr 0 48) [], .load (.w128) 0,
   .pure (.const (.w64) 0x0000000000000010#64) [], .pure (.bin (.add) (.w64)) [2, 0], .load (.w128) 0,
   .pure (.const (.w64) 0xffffffffffffff60#64) [], .pure (.bin (.add) (.w64)) [52, 0], .store (.w128) 0 5,
   .pure (.const (.w64) 0x0000000000000010#64) [], .pure (.bin (.add) (.w64)) [1, 0], .store (.w128) 0 4,
   .pure (.cmp (CmpPred.ugt) (.w64)) [32, 22]]

private def dragonBlk11Term : Term :=
  .condBr 0 147 [] 12 [33, 46, 61, 60, 59, 58, 57, 56]

private theorem dragon_blk11_tail_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sv0 sml0 smh0 sc0 : Nat} {k0 : Int} {kBv0 retPtr argPtr argPow : BitVec 64}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsv0_pos : 0 < sv0) (hsml0_pos : 0 < sml0) (hsmh0_pos : 0 < smh0) (hsc0_pos : 0 < sc0)
    (hsv0_lt : sv0 < 2 ^ 1280) (hsml0_lt : sml0 < 2 ^ 1280) (hsmh0_lt : smh0 < 2 ^ 1280)
    (hsc0_lt : sc0 < 2 ^ 1280) (hup0_lt : sv0 + smh0 < 2 ^ 1280) (hsc8_lt : 8 * sc0 < 2 ^ 1280)
    (hk0_eq : (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0)
    (hst_eq : dragonInitState mant minus plus exp inclusive =
      if (if inclusive then sc0 ≤ sv0 + smh0 else sc0 < sv0 + smh0) then
        (k0 + 1, sv0, sml0, smh0, sc0)
      else
        (k0, sv0 * 10, sml0 * 10, smh0 * 10, sc0))
    (hpostValid : dragonPostInitValid mant minus plus exp inclusive bufLen
      (dragonInitState mant minus plus exp inclusive)) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     Big32x40Own (ab 0 + 16#64) sv0 ∗
     Big32x40Own (ab 0 + 184#64) sml0 ∗
     Big32x40Own (ab 0 + 352#64) smh0 ∗
     Big32x40Own (ab 0 + 520#64) sc0 ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     ptsToUninit (ab 0 + 1216#64) 168) ⊢
      wpOps arm64V4Arch .erased dragonEnvCtx { tlsBase := 0#64 } ab
        (fun out _ => onExit out) dragonBlk11TailOps
        [.int .w64 retPtr, .int .w64 (ab 0 + 1408#64),
         .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
         .int .w64 (ab 0 + 520#64), .int .w64 kBv0, .int .w64 bufPtr,
         .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 argPow, .int .w64 argPtr]
        (fun env' =>
          wpTerm arm64V4Arch .erased dragonEnvCtx 11
            (dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
            (dragonPost ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
            (dragonPost ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
            dragonBlk11Term env') := by
  have hb_up : (ab 0 + 1216#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by omega)
  let sv0Sz := (bigOfNat sv0).length
  let smh0Sz := (bigOfNat smh0).length
  have hsv0_len_le : sv0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsv0_lt)
  have hsmh0_len_le : smh0Sz ≤ 40 := bigOfNat_length_le_iff.mpr (by rw [show 32 * 40 = 1280 from rfl]; exact hsmh0_lt)
  let arrSv := bigOfNat sv0 ++ List.replicate (40 - sv0Sz) 0#32
  let arrSmh := bigOfNat smh0 ++ List.replicate (40 - smh0Sz) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, sv0Sz]; omega
  have harrSmh : arrSmh.length = 40 := by simp [arrSmh, smh0Sz]; omega
  let bsSv := bigBufBytes arrSv (BitVec.ofNat 64 sv0Sz)
  have hbsSv_len : bsSv.length = 168 := bigBufBytes_length harrSv
  let mAdd := max smh0Sz sv0Sz
  have hmAdd_le : mAdd ≤ 40 := by omega
  refine wpOps_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ sv0Sz ≤ 40⌝ ∗
      ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ smh0Sz ≤ 40⌝ ∗
      (ptsTo (ab 0 + 16#64) .full bsSv ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
       ptsToUninit (ab 0 + 1216#64) 168 ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40Own (ab 0 + 184#64) sml0 ∗
       Big32x40Own (ab 0 + 520#64) sc0 ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 16#64) (v := sv0))
        (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 352#64) (v := smh0)) Entails.rfl)) (by sep_perm))
  refine wpOps_pure_left ?_; rintro ⟨hb_sv, _⟩
  refine wpOps_pure_left ?_; rintro ⟨hb_smh, _⟩
  have hclose_sv : ptsTo (ab 0 + 16#64) .full bsSv ⊢ Big32x40Own (ab 0 + 16#64) sv0 :=
    dragon_ptsTo_bigBuf_to_own hb_sv hsv0_len_le
  have hclose_smh : ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ⊢
      Big32x40Own (ab 0 + 352#64) smh0 := dragon_ptsTo_bigBuf_to_own hb_smh hsmh0_len_le
  dsimp only [dragonBlk11TailOps, dragonBlk11Term]
  d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 128) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 144) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_
  d_pure
  refine wp_load_big_size (base := ab 0 + 16#64) (arr := arrSv) (sz := BitVec.ofNat 64 sv0Sz) harrSv
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_size (base := ab 0 + 352#64) (arr := arrSmh) (sz := BitVec.ofNat 64 smh0Sz) harrSmh
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 1216#64 + 160#64) 8 ∗
      (ptsTo (ab 0 + 16#64) .full bsSv ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smh0Sz)) ∗
       ptsToUninit (ab 0 + 1216#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 16#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 32#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 80#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 96#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 112#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 128#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 144#64) 16 ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40Own (ab 0 + 184#64) sml0 ∗
       Big32x40Own (ab 0 + 520#64) sc0 ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168))
    (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_split_uninit168_11 (ab 0 + 1216#64) hb_up) Entails.rfl) (by sep_perm))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ _ _ _ (ab 0 + 1216#64 + 160#64)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 11 _ _ _ _ (ab 0 + 1216#64 + 128#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 10 _ _ _ _ (ab 0 + 1216#64 + 144#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 64) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 80) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_
  iterate 4 d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 7 _ _ _ _ (ab 0 + 1216#64 + 64#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 6 _ _ _ _ (ab 0 + 1216#64 + 80#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 96) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 112) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_
  iterate 3 d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 6 _ _ _ _ (ab 0 + 1216#64 + 96#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1216#64 + 112#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 0) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 16) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1216#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; exact ab_add_eq_self (ab 0) _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 1216#64 + 16#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 32) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 48) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1216#64 + 32#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 1216#64 + 48#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_)
  d_pure
  apply wpOps_nil_erased
  have hmax := bv64_max_val_eq hsmh0_len_le hsv0_len_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mAdd < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  have hup_join :
      ptsTo (ab 0 + 1216#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 0 16))) ∗
      ptsTo (ab 0 + 1216#64 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 16 16))) ∗
      ptsTo (ab 0 + 1216#64 + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 32 16))) ∗
      ptsTo (ab 0 + 1216#64 + 48#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 48 16))) ∗
      ptsTo (ab 0 + 1216#64 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 64 16))) ∗
      ptsTo (ab 0 + 1216#64 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 80 16))) ∗
      ptsTo (ab 0 + 1216#64 + 96#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 96 16))) ∗
      ptsTo (ab 0 + 1216#64 + 112#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 112 16))) ∗
      ptsTo (ab 0 + 1216#64 + 128#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 128 16))) ∗
      ptsTo (ab 0 + 1216#64 + 144#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 144 16))) ∗
      ptsTo (ab 0 + 1216#64 + 160#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sv0Sz))) ⊢
        ptsTo (ab 0 + 1216#64) .full bsSv := by
    rw [readSlice_bigBuf_160 arrSv (BitVec.ofNat 64 sv0Sz) harrSv]
    repeat rw [encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv _ hbsSv_len (by omega))]
    exact dragon_join_big_11 (ab 0 + 1216#64) bsSv hb_up hbsSv_len
  refine dragonWp_conseq ?_
    (dragon_blk12_to_49_ok hbase_bnd hsret_bnd hbuf_bnd hbufLen64
      hsv0_pos hsml0_pos hsmh0_pos hsc0_pos hsv0_lt hsml0_lt hsmh0_lt hsc0_lt hup0_lt hsc8_lt
      hk0_eq hst_eq hpostValid)
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono hup_join (sepConj_mono hclose_sv (sepConj_mono hclose_smh Entails.rfl))) (by sep_perm))

private theorem dragon_l2_blk11_eq :
    dragon_l2.blocks[11]? = some
      { params := List.replicate 8 (.int .w64)
        ops := .call 1 11 [7, 6] :: dragonBlk11TailOps
        term := dragonBlk11Term } := rfl

private theorem dragonInitState_of_k_pow2
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool}
    {k0 : Int} {svA smlA smhA scA : Nat}
    (hk : dragonInitK mant plus exp = k0)
    (hp : dragonInitPow2 mant minus plus exp = (svA, smlA, smhA, scA)) :
    dragonInitState mant minus plus exp inclusive =
      dragonInitFromPow2 inclusive k0 (svA, smlA, smhA, scA) := by
  show dragonInitFromPow2 inclusive (dragonInitK mant plus exp) (dragonInitPow2 mant minus plus exp) = _
  rw [hk, hp]

private theorem dragon_valid_unpack {mant minus plus : BitVec 64} {exp : BitVec 16}
    {inclusive : Bool} {bufLen : Nat} {svA smlA smhA scA : Nat} {k0 : Int}
    (hsvA_pos : 0 < svA) (hsmlA_pos : 0 < smlA) (hsmhA_pos : 0 < smhA) (hscA_pos : 0 < scA)
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    let sv0 := if 0 ≤ k0 then svA else svA * 10 ^ (-k0).toNat
    let sml0 := if 0 ≤ k0 then smlA else smlA * 10 ^ (-k0).toNat
    let smh0 := if 0 ≤ k0 then smhA else smhA * 10 ^ (-k0).toNat
    let sc0 := if 0 ≤ k0 then scA * 10 ^ k0.toNat else scA
    0 < sv0 ∧ 0 < sml0 ∧ 0 < smh0 ∧ 0 < sc0 ∧
    sv0 < 2 ^ 1280 ∧ sml0 < 2 ^ 1280 ∧ smh0 < 2 ^ 1280 ∧ sc0 < 2 ^ 1280 ∧
    sv0 + smh0 < 2 ^ 1280 ∧ 8 * sc0 < 2 ^ 1280 ∧
    (dragonInitState mant minus plus exp inclusive =
      if (if inclusive then sc0 ≤ sv0 + smh0 else sc0 < sv0 + smh0) then
        (k0 + 1, sv0, sml0, smh0, sc0)
      else
        (k0, sv0 * 10, sml0 * 10, smh0 * 10, sc0)) ∧
    dragonPostInitValid mant minus plus exp inclusive bufLen
      (dragonInitState mant minus plus exp inclusive) := by
  have hval := hvalid
  unfold DragonValid at hval
  rw [← hk0_init, ← hsvA_eq] at hval
  dsimp only at hval
  rcases hval with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hsv0_lt, hsml0_lt, hsmh0_lt, hsc0_lt, hup0_lt, hsc8_lt, hpostValid⟩
  have hinit_base := dragonInitState_of_k_pow2 (inclusive := inclusive) hk0_init.symm hsvA_eq.symm
  have hpow10_pos : ∀ n : Nat, 0 < 10 ^ n := fun n => Nat.pow_pos (by decide)
  by_cases hnn : 0 ≤ k0
  · simp only [hnn, ↓reduceIte] at hsv0_lt hsml0_lt hsmh0_lt hsc0_lt hup0_lt hsc8_lt ⊢
    refine ⟨hsvA_pos, hsmlA_pos, hsmhA_pos, Nat.mul_pos hscA_pos (hpow10_pos _),
      hsv0_lt, hsml0_lt, hsmh0_lt, hsc0_lt, hup0_lt, hsc8_lt, ?_, hpostValid⟩
    rw [hinit_base]; unfold dragonInitFromPow2; simp only [hnn, ↓reduceIte]
  · simp only [hnn, ↓reduceIte] at hsv0_lt hsml0_lt hsmh0_lt hsc0_lt hup0_lt hsc8_lt ⊢
    refine ⟨Nat.mul_pos hsvA_pos (hpow10_pos _), Nat.mul_pos hsmlA_pos (hpow10_pos _),
      Nat.mul_pos hsmhA_pos (hpow10_pos _), hscA_pos,
      hsv0_lt, hsml0_lt, hsmh0_lt, hsc0_lt, hup0_lt, hsc8_lt, ?_, hpostValid⟩
    rw [hinit_base]; unfold dragonInitFromPow2; simp only [hnn, ↓reduceIte]

/-- Complete V4 WP proof from `Blk11` through `Blk47` into `dragon_main_loop_ok` at `Blk49`. -/
theorem dragon_blk11_to_49_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {svA smlA smhA scA : Nat} {k0 : Int} {kBv0 : BitVec 64}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsvA_pos : 0 < svA) (hsmlA_pos : 0 < smlA) (hsmhA_pos : 0 < smhA) (hscA_pos : 0 < scA)
    (hk0_lo : (-511 : Int) ≤ k0) (hk0_hi : k0 ≤ 511)
    (hk0_eq : (kBv0.truncate 32).truncate 16 = BitVec.ofInt 16 k0)
    (hk0_init : k0 = dragonInitK mant plus exp)
    (hsvA_eq : (svA, smlA, smhA, scA) = dragonInitPow2 mant minus plus exp)
    (hvalid : DragonValid mant minus plus exp inclusive bufLen) :
    (ptsToU64 (ab 0) .full 0#64 ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     Big32x40Own (ab 0 + 16#64) (if 0 ≤ k0 then svA else svA * 10 ^ (-k0).toNat) ∗
     Big32x40Own (ab 0 + 184#64) (if 0 ≤ k0 then smlA else smlA * 10 ^ (-k0).toNat) ∗
     Big32x40Own (ab 0 + 352#64) smhA ∗
     Big32x40Own (ab 0 + 520#64) scA ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     ptsToUninit (ab 0 + 1216#64) 168) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        11 [.int .w64 (if 0 ≤ k0 then ab 0 + 520#64 else ab 0 + 352#64),
            .int .w64 (BitVec.ofNat 64 (if 0 ≤ k0 then k0.toNat else (-k0).toNat)),
            .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
            .int .w64 kBv0, .int .w64 (ab 0 + 520#64),
            .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
            .int .w64 (ab 0 + 1408#64)] := by
  have ⟨hsv0_pos, hsml0_pos, hsmh0_pos, hsc0_pos,
      hsv0_lt', hsml0_lt', hsmh0_lt', hsc0_lt', hup0_lt', hsc8_lt', hst_eq, hpostValid⟩ :=
    dragon_valid_unpack hsvA_pos hsmlA_pos hsmhA_pos hscA_pos hk0_init hsvA_eq hvalid
  by_cases hk0_nn : 0 ≤ k0
  · simp only [hk0_nn, ↓reduceIte] at hsv0_pos hsml0_pos hsmh0_pos hsc0_pos hsv0_lt' hsml0_lt' hsmh0_lt' hsc0_lt' hup0_lt' hsc8_lt' hst_eq ⊢
    refine dragonWp_step (blkId := 11) dragon_l2_blk11_eq (by d_env; rfl) ?_
    have hkn : k0.toNat < 512 := by omega
    refine wpOps_conseq (by sep_perm)
      (wp_dragon_mulPow10 (ptr := ab 0 + 520#64) (v := scA) (n := k0.toNat)
        rfl hkn (Or.inl hscA_pos) hsc0_lt' ?_)
    refine wpOps_conseq (by sep_perm)
      (dragon_blk11_tail_ok (sv0 := svA) (sml0 := smlA) (smh0 := smhA) (sc0 := scA * 10 ^ k0.toNat)
        (retPtr := ab 0 + 520#64) (argPtr := ab 0 + 520#64) (argPow := BitVec.ofNat 64 k0.toNat)
        hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hsv0_pos hsml0_pos hsmh0_pos hsc0_pos
        hsv0_lt' hsml0_lt' hsmh0_lt' hsc0_lt' hup0_lt' hsc8_lt' hk0_eq hst_eq hpostValid)
  · simp only [hk0_nn, ↓reduceIte] at hsv0_pos hsml0_pos hsmh0_pos hsc0_pos hsv0_lt' hsml0_lt' hsmh0_lt' hsc0_lt' hup0_lt' hsc8_lt' hst_eq ⊢
    refine dragonWp_step (blkId := 11) dragon_l2_blk11_eq (by d_env; rfl) ?_
    have hkn : (-k0).toNat < 512 := by omega
    refine wpOps_conseq (by sep_perm)
      (wp_dragon_mulPow10 (ptr := ab 0 + 352#64) (v := smhA) (n := (-k0).toNat)
        rfl hkn (Or.inl hsmhA_pos) hsmh0_lt' ?_)
    refine wpOps_conseq (by sep_perm)
      (dragon_blk11_tail_ok (sv0 := svA * 10 ^ (-k0).toNat) (sml0 := smlA * 10 ^ (-k0).toNat)
        (smh0 := smhA * 10 ^ (-k0).toNat) (sc0 := scA)
        (retPtr := ab 0 + 352#64) (argPtr := ab 0 + 352#64) (argPow := BitVec.ofNat 64 (-k0).toNat)
        hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hsv0_pos hsml0_pos hsmh0_pos hsc0_pos
        hsv0_lt' hsml0_lt' hsmh0_lt' hsc0_lt' hup0_lt' hsc8_lt' hk0_eq hst_eq hpostValid)

end VerifiedLibraries.RustStd

end
