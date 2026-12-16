/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonDigitLoop

/-!
# V4 `dragon::format_shortest` Scale-Multiples Setup (`Blk46..Blk47 -> Blk49`)
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpScale46`)

Internal proof module (privately imported by `Flt2DecDragonScale`):
- Shared O(1) `ab 0` offset-rewriting & ownership helpers (`dragon_own_to_raw`,
  `dragon_rw_to_raw_val_scale`, `readSlice_bigBuf_160`, `bv64_u64_to_bupd_uninit`,
  `list_take_set_of_le`, `bv64_ne_of_lt`).
- `dragon_blk46_to_49_ok`: copies `scale` (`ab 0 + 520`) into `scale2/4/8` (`+688/+864/+1040`),
  calls `Big32x40::mul_pow2` with `1, 2, 3`, initializes the 18 loop-invariant registers
  (`Blk47`), and hands off to `dragon_main_loop_ok` at `Blk49`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 FloatV4

/-! ## 1. Shared Helpers -/

theorem dragon_own_to_raw {ptr : BitVec 64} {v : Nat} :
    Big32x40Own ptr v ⊢ Big32x40RawOwn ptr v (bigOfNat v).length := by
  unfold Big32x40Own Big32x40RawOwn
  apply pure_sepConj_elim_left; rintro ⟨hb, hl⟩
  refine Entails.trans ?_ (sepExists_intro _ (bigOfNat v))
  have hp : ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length = (bigOfNat v).length ∧
      (bigOfNat v).length ≤ 40 ∧ bigVal (bigOfNat v) = v :=
    ⟨hb, rfl, hl, bigVal_bigOfNat v⟩
  exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)

theorem dragon_rw_to_raw_val_scale {ptr : BitVec 64} {arr : List (BitVec 32)} {sz v : Nat}
    (hbnd : ptr.toNat + 168 ≤ 2 ^ 64) (harr : arr.length = 40) (hsz : sz ≤ 40)
    (hval : bigVal arr = v)
    (hzero : ∀ j, sz ≤ j → (hj : j < 40) → arr[j]'(by omega) = 0#32) :
    ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 sz)) ⊢ Big32x40RawOwn ptr v sz := by
  have h := dragon_rw_to_raw hbnd harr hsz hzero
  have ht := bigVal_take_eq_of_zero_hi harr hsz (Nat.le_refl 40) hzero
  rw [List.take_of_length_le (by omega : arr.length ≤ 40), hval] at ht
  rwa [← ht] at h

theorem bv64_u64_to_bupd_uninit {ptr : BitVec 64} {v : BitVec 64} :
    ptsToU64 ptr .full v ⊢ |==> ptsToUninit ptr 8 := by
  unfold ptsToU64
  simpa [show (Arm64.leBytes64 v).length = 8 from rfl] using
    (ptsTo_uninit_of_full (addr := ptr) (bs := Arm64.leBytes64 v))

theorem list_take_set_of_le {α : Type} {l : List α} {n i : Nat} {v : α} (h : n ≤ i) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_take, List.length_set] at hj1
    rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]

theorem bv64_ne_of_lt_scale {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h
  have ht : (BitVec.ofNat 64 a).toNat = (BitVec.ofNat 64 b).toNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at ht
  omega

theorem readSlice_bigBuf_160 (arr : List (BitVec 32)) (sz : BitVec 64)
    (harr : arr.length = 40) :
    Val.encodeLE .w64 (.int .w64 sz) = AtomSep.Pure.readSlice (bigBufBytes arr sz) 160 8 := by
  simp only [Val.encodeLE, Val.as64, bigBufBytes, AtomSep.Pure.readSlice]
  have h160 : (u32ListBytes arr).length = 160 := by rw [u32ListBytes_length, harr]
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_of_length_le (by simp [Arm64.leBytes64])]

theorem ab_add1_eq (base a b c : BitVec 64) (h : a = b + c := by decide) :
    base + a = base + b + c := by rw [h, ← BitVec.add_assoc]

theorem ab_add2_eq (base a b c d : BitVec 64) (h : a + b = c + d := by decide) :
    base + a + b = base + c + d := by rw [BitVec.add_assoc, h, ← BitVec.add_assoc]

theorem ab_add3_eq (base a b c d e : BitVec 64) (h : a + b + c = d + e := by decide) :
    base + a + b + c = base + d + e := by
  rw [BitVec.add_assoc base a b, BitVec.add_assoc base (a + b) c, h, ← BitVec.add_assoc]

theorem ab_add_eq_self (base a b : BitVec 64) (h : a = b := by decide) :
    base + a = base + b := by rw [h]

theorem ab_sub_eq (base a b c : BitVec 64) (h : a - b = c := by decide) :
    base + a - b = base + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem ab_sub2_eq (base a b c d : BitVec 64) (h : a - b - c = d := by decide) :
    base + a - b - c = base + d := by
  rw [← h]; bv_omega

/-! ## 2. `Blk46 -> Blk47 -> Blk49`: Build `scale*{2,4,8}` and Enter Main Loop -/

@[expose] def dragonBlk46Args (base bufPtr : BitVec 64) (inclusive : Bool) (bufLen sc : Nat) :
    List Val :=
  [.int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (base + 520#64), .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length), .int .w64 (base + 1408#64)]

theorem dragon_blk46_to_49_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sc sv sml smh svSz smlSz smhSz : Nat} {k : Int} {kBv : BitVec 64} {Pup : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 18 ≤ 2 ^ 64)
    (hbuf_bnd : bufPtr.toNat + bufLen ≤ 2 ^ 64)
    (hbufLen64 : bufLen < 2 ^ 64)
    (hsc_pos : 0 < sc) (hsc8_lt : 8 * sc < 2 ^ 1280)
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hsmlSz_pos : 1 ≤ smlSz) (hsmlSz_le : smlSz ≤ 40)
    (hsmhSz_pos : 1 ≤ smhSz) (hsmhSz_le : smhSz ≤ 40)
    (hk_eq : (kBv.truncate 32).truncate 16 = BitVec.ofInt 16 k)
    (hsafe : DragonLoopSafe inclusive sc bufLen bufLen sv sml smh 0)
    (hdlen_all : ∀ ds kF,
      dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (ds, kF) →
      ds.length ≤ bufLen)
    (hpure : dragonFormatShortestPure mant minus plus exp inclusive bufLen =
      (dragonMirrorLoop inclusive sc k bufLen sv sml smh []).map fun (ds, kF) =>
        (ds, BitVec.ofInt 16 kF))
    (hpup : Pup ⊢ |==> ptsToUninit (ab 0 + 1216#64) 168) :
    (ptsToU64 (ab 0) .full kBv ∗
     dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
     ptsToUninit bufPtr bufLen ∗
     Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
     Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
     Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
     Big32x40Own (ab 0 + 520#64) sc ∗
     ptsToUninit (ab 0 + 688#64) 168 ∗
     ptsToUninit (ab 0 + 864#64) 168 ∗
     ptsToUninit (ab 0 + 1040#64) 168 ∗
     Pup) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        46 (dragonBlk46Args (ab 0) bufPtr inclusive bufLen sc) := by
  have hsc_lt : sc < 2 ^ 1280 := by omega
  have hsc_len_le : (bigOfNat sc).length ≤ 40 := bigOfNat_length_le_iff.mpr (by simpa using hsc_lt)
  have hsc2_len_le : (bigOfNat (2 * sc)).length ≤ 40 := bigOfNat_length_le_iff.mpr (by omega)
  have hsc4_len_le : (bigOfNat (4 * sc)).length ≤ 40 := bigOfNat_length_le_iff.mpr (by omega)
  have hsc8_len_le : (bigOfNat (8 * sc)).length ≤ 40 := bigOfNat_length_le_iff.mpr (by simpa using hsc8_lt)
  have hb_sc2 : (ab 0 + 688#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by omega)
  have hb_sc4 : (ab 0 + 864#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by omega)
  have hb_sc8 : (ab 0 + 1040#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by omega)
  let arrSc := bigOfNat sc ++ List.replicate (40 - (bigOfNat sc).length) 0#32
  have harrSc : arrSc.length = 40 := by simp [arrSc]; omega
  let bsSc := bigBufBytes arrSc (BitVec.ofNat 64 (bigOfNat sc).length)
  have hbsSc_len : bsSc.length = 168 := bigBufBytes_length harrSc
  -- Open Big32x40Own sc for reading
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 520#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat sc).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 520#64) .full bsSc ∗
       ptsToUninit (ab 0 + 688#64) 168 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗
       ptsToUninit (ab 0 + 1040#64) 168 ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 520#64) (v := sc)) Entails.rfl) (by sep_perm))
  refine dragonWp_pure_left ?_
  rintro ⟨hb_sc, _⟩
  have hclose_sc : ptsTo (ab 0 + 520#64) .full bsSc ⊢ Big32x40Own (ab 0 + 520#64) sc :=
    dragon_ptsTo_bigBuf_to_own hb_sc hsc_len_le
  -- Step Blk46
  unfold dragonBlk46Args
  refine dragonWp_step (blkId := 46) rfl rfl ?_
  -- === Copy 1: sc (ab 0 + 520) -> sc2 (ab 0 + 688), call mul_pow2(sc2, 1) ===
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 128) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 144) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure; d_pure
  refine wp_load_big_size (base := ab 0 + 520#64) (arr := arrSc)
    (sz := BitVec.ofNat 64 (bigOfNat sc).length) harrSc
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  iterate 4 d_pure
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 688#64 + 128#64) 16 ∗
      (ptsTo (ab 0 + 520#64) .full bsSc ∗
       ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 688#64 + 16#64) 16 ∗
       ptsToUninit (ab 0 + 688#64 + 32#64) 16 ∗ ptsToUninit (ab 0 + 688#64 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 688#64 + 64#64) 16 ∗ ptsToUninit (ab 0 + 688#64 + 80#64) 16 ∗
       ptsToUninit (ab 0 + 688#64 + 96#64) 16 ∗ ptsToUninit (ab 0 + 688#64 + 112#64) 16 ∗
       ptsToUninit (ab 0 + 688#64 + 144#64) 16 ∗ ptsToUninit (ab 0 + 688#64 + 160#64) 8 ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗ ptsToUninit (ab 0 + 1040#64) 168 ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup))
    (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_split_uninit168_11 (ab 0 + 688#64) hb_sc2) Entails.rfl) (by sep_perm))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 10 _ _ _ _ (ab 0 + 688#64 + 128#64)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 9 _ _ _ _ (ab 0 + 688#64 + 144#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 64) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 80) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 13 _ _ _ _ (ab 0 + 688#64 + 160#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 688#64 + 64#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 688#64 + 80#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 96) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 112) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 688#64 + 96#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 3 _ _ _ _ (ab 0 + 688#64 + 112#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 0) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; exact (BitVec.add_zero _).symm) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 16) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 688#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add_eq_self (ab 0) _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 3 _ _ _ _ (ab 0 + 688#64 + 16#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 32) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 48) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 688#64 + 32#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 3 _ _ _ _ (ab 0 + 688#64 + 48#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  have hsc2_join :
      ptsTo (ab 0 + 688#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 0 16))) ∗
      ptsTo (ab 0 + 688#64 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 16 16))) ∗
      ptsTo (ab 0 + 688#64 + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 32 16))) ∗
      ptsTo (ab 0 + 688#64 + 48#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 48 16))) ∗
      ptsTo (ab 0 + 688#64 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 64 16))) ∗
      ptsTo (ab 0 + 688#64 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 80 16))) ∗
      ptsTo (ab 0 + 688#64 + 96#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 96 16))) ∗
      ptsTo (ab 0 + 688#64 + 112#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 112 16))) ∗
      ptsTo (ab 0 + 688#64 + 128#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 128 16))) ∗
      ptsTo (ab 0 + 688#64 + 144#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 144 16))) ∗
      ptsTo (ab 0 + 688#64 + 160#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (bigOfNat sc).length))) ⊢
        Big32x40Own (ab 0 + 688#64) sc := by
    rw [readSlice_bigBuf_160 arrSc (BitVec.ofNat 64 (bigOfNat sc).length) harrSc]
    repeat rw [encodeLE_w128_decodeLE _ (readSlice_length_16 bsSc _ hbsSc_len (by omega))]
    exact Entails.trans (dragon_join_big_11 (ab 0 + 688#64) bsSc hb_sc2 hbsSc_len)
      (dragon_ptsTo_bigBuf_to_own hb_sc2 hsc_len_le)
  refine wpOps_conseq (Q :=
      Big32x40Own (ab 0 + 688#64) sc ∗
      (ptsTo (ab 0 + 520#64) .full bsSc ∗
       ptsToUninit (ab 0 + 864#64) 168 ∗ ptsToUninit (ab 0 + 1040#64) 168 ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hsc2_join Entails.rfl) (by sep_perm))
  refine wp_dragon_mulPow2 (ptr := ab 0 + 688#64) (v := sc) (n := 1)
    (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ]; rfl)
    (by omega) (Or.inl hsc_pos) (by omega) ?_
  -- === Copy 2: sc (ab 0 + 520) -> sc4 (ab 0 + 864), call mul_pow2(sc4, 2) ===
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 128) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 144) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure; d_pure
  refine wp_load_big_size (base := ab 0 + 520#64) (arr := arrSc)
    (sz := BitVec.ofNat 64 (bigOfNat sc).length) harrSc
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  iterate 4 d_pure
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 864#64 + 128#64) 16 ∗
      (ptsTo (ab 0 + 520#64) .full bsSc ∗
       Big32x40Own (ab 0 + 688#64) (sc * 2 ^ 1) ∗
       ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 864#64 + 16#64) 16 ∗
       ptsToUninit (ab 0 + 864#64 + 32#64) 16 ∗ ptsToUninit (ab 0 + 864#64 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 864#64 + 64#64) 16 ∗ ptsToUninit (ab 0 + 864#64 + 80#64) 16 ∗
       ptsToUninit (ab 0 + 864#64 + 96#64) 16 ∗ ptsToUninit (ab 0 + 864#64 + 112#64) 16 ∗
       ptsToUninit (ab 0 + 864#64 + 144#64) 16 ∗ ptsToUninit (ab 0 + 864#64 + 160#64) 8 ∗
       ptsToUninit (ab 0 + 1040#64) 168 ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup))
    (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_split_uninit168_11 (ab 0 + 864#64) hb_sc4) Entails.rfl) (by sep_perm))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 10 _ _ _ _ (ab 0 + 864#64 + 128#64)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 9 _ _ _ _ (ab 0 + 864#64 + 144#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 64) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 80) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 13 _ _ _ _ (ab 0 + 864#64 + 160#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 864#64 + 64#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 864#64 + 80#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 96) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 112) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 864#64 + 96#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 3 _ _ _ _ (ab 0 + 864#64 + 112#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 0) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; exact (BitVec.add_zero _).symm) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 16) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 864#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add_eq_self (ab 0) _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 3 _ _ _ _ (ab 0 + 864#64 + 16#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 32) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 48) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 864#64 + 32#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 3 _ _ _ _ (ab 0 + 864#64 + 48#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add2_eq (ab 0) _ _ _ _) ?_)
  have hsc4_join :
      ptsTo (ab 0 + 864#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 0 16))) ∗
      ptsTo (ab 0 + 864#64 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 16 16))) ∗
      ptsTo (ab 0 + 864#64 + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 32 16))) ∗
      ptsTo (ab 0 + 864#64 + 48#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 48 16))) ∗
      ptsTo (ab 0 + 864#64 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 64 16))) ∗
      ptsTo (ab 0 + 864#64 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 80 16))) ∗
      ptsTo (ab 0 + 864#64 + 96#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 96 16))) ∗
      ptsTo (ab 0 + 864#64 + 112#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 112 16))) ∗
      ptsTo (ab 0 + 864#64 + 128#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 128 16))) ∗
      ptsTo (ab 0 + 864#64 + 144#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 144 16))) ∗
      ptsTo (ab 0 + 864#64 + 160#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (bigOfNat sc).length))) ⊢
        Big32x40Own (ab 0 + 864#64) sc := by
    rw [readSlice_bigBuf_160 arrSc (BitVec.ofNat 64 (bigOfNat sc).length) harrSc]
    repeat rw [encodeLE_w128_decodeLE _ (readSlice_length_16 bsSc _ hbsSc_len (by omega))]
    exact Entails.trans (dragon_join_big_11 (ab 0 + 864#64) bsSc hb_sc4 hbsSc_len)
      (dragon_ptsTo_bigBuf_to_own hb_sc4 hsc_len_le)
  refine wpOps_conseq (Q :=
      Big32x40Own (ab 0 + 864#64) sc ∗
      (ptsTo (ab 0 + 520#64) .full bsSc ∗
       Big32x40Own (ab 0 + 688#64) (sc * 2 ^ 1) ∗
       ptsToUninit (ab 0 + 1040#64) 168 ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hsc4_join Entails.rfl) (by sep_perm))
  refine wp_dragon_mulPow2 (ptr := ab 0 + 864#64) (v := sc) (n := 2)
    (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ]; rfl)
    (by omega) (Or.inl hsc_pos) (by omega) ?_
  -- === Copy 3: sc (ab 0 + 520) -> sc8 (ab 0 + 1040), call mul_pow2(sc8, 3) ===
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 128) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 144) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure; d_pure
  refine wp_load_big_size (base := ab 0 + 520#64) (arr := arrSc)
    (sz := BitVec.ofNat 64 (bigOfNat sc).length) harrSc
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  iterate 4 d_pure
  refine wpOps_conseq (Q :=
      ptsToUninit (ab 0 + 1040#64 + 128#64) 16 ∗
      (ptsTo (ab 0 + 520#64) .full bsSc ∗
       Big32x40Own (ab 0 + 688#64) (sc * 2 ^ 1) ∗
       Big32x40Own (ab 0 + 864#64) (sc * 2 ^ 2) ∗
       ptsToUninit (ab 0 + 1040#64) 16 ∗ ptsToUninit (ab 0 + 1040#64 + 16#64) 16 ∗
       ptsToUninit (ab 0 + 1040#64 + 32#64) 16 ∗ ptsToUninit (ab 0 + 1040#64 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 1040#64 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1040#64 + 80#64) 16 ∗
       ptsToUninit (ab 0 + 1040#64 + 96#64) 16 ∗ ptsToUninit (ab 0 + 1040#64 + 112#64) 16 ∗
       ptsToUninit (ab 0 + 1040#64 + 144#64) 16 ∗ ptsToUninit (ab 0 + 1040#64 + 160#64) 8 ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup))
    (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_split_uninit168_11 (ab 0 + 1040#64) hb_sc8) Entails.rfl) (by sep_perm))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 10 _ _ _ _ (ab 0 + 1040#64 + 128#64)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 8 _ _ _ _ (ab 0 + 1040#64 + 144#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 64) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 80) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 12 _ _ _ _ (ab 0 + 1040#64 + 160#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1040#64 + 64#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 96) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 112) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 9 _ _ _ _ (ab 0 + 1040#64 + 80#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1040#64 + 96#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 0) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; exact (BitVec.add_zero _).symm) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 16) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 7 _ _ _ _ (ab 0 + 1040#64 + 112#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 2 _ _ _ _ (ab 0 + 1040#64 + 16#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 32) hbsSc_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 520#64) (bs := bsSc) (off := 48) hbsSc_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add3_eq (ab 0) _ _ _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 12 _ _ _ _ (ab 0 + 1040#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add_eq_self (ab 0) _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 2 _ _ _ _ (ab 0 + 1040#64 + 48#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 6 _ _ _ _ (ab 0 + 1040#64 + 32#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  have hsc8_join :
      ptsTo (ab 0 + 1040#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 0 16))) ∗
      ptsTo (ab 0 + 1040#64 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 16 16))) ∗
      ptsTo (ab 0 + 1040#64 + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 32 16))) ∗
      ptsTo (ab 0 + 1040#64 + 48#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 48 16))) ∗
      ptsTo (ab 0 + 1040#64 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 64 16))) ∗
      ptsTo (ab 0 + 1040#64 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 80 16))) ∗
      ptsTo (ab 0 + 1040#64 + 96#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 96 16))) ∗
      ptsTo (ab 0 + 1040#64 + 112#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 112 16))) ∗
      ptsTo (ab 0 + 1040#64 + 128#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 128 16))) ∗
      ptsTo (ab 0 + 1040#64 + 144#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSc 144 16))) ∗
      ptsTo (ab 0 + 1040#64 + 160#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (bigOfNat sc).length))) ⊢
        Big32x40Own (ab 0 + 1040#64) sc := by
    rw [readSlice_bigBuf_160 arrSc (BitVec.ofNat 64 (bigOfNat sc).length) harrSc]
    repeat rw [encodeLE_w128_decodeLE _ (readSlice_length_16 bsSc _ hbsSc_len (by omega))]
    exact Entails.trans (dragon_join_big_11 (ab 0 + 1040#64) bsSc hb_sc8 hbsSc_len)
      (dragon_ptsTo_bigBuf_to_own hb_sc8 hsc_len_le)
  refine wpOps_conseq (Q :=
      Big32x40Own (ab 0 + 1040#64) sc ∗
      (ptsTo (ab 0 + 520#64) .full bsSc ∗
       Big32x40Own (ab 0 + 688#64) (sc * 2 ^ 1) ∗
       Big32x40Own (ab 0 + 864#64) (sc * 2 ^ 2) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hsc8_join Entails.rfl) (by sep_perm))
  refine wp_dragon_mulPow2 (ptr := ab 0 + 1040#64) (v := sc) (n := 3)
    (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ]; rfl)
    (by omega) (Or.inl hsc_pos) (by omega) ?_
  have h2sc : sc * 2 ^ 1 = 2 * sc := by omega
  have h4sc : sc * 2 ^ 2 = 4 * sc := by omega
  have h8sc : sc * 2 ^ 3 = 8 * sc := by omega
  rw [h2sc, h4sc, h8sc]
  -- Load sc8Sz (ab 0 + 1200) and svSz (ab 0 + 176)
  d_pure
  refine wpOps_conseq (Q :=
      ⌜(ab 0 + 1040#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (8 * sc)).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 1040#64) .full
        (bigBufBytes (bigOfNat (8 * sc) ++ List.replicate (40 - (bigOfNat (8 * sc)).length) 0#32)
          (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
       (∃ₛ lSv : List (BitVec 32),
         ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
         ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
       ptsTo (ab 0 + 520#64) .full bsSc ∗
       Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
       Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) ?_ ?_
  · have hopen_sv : Big32x40RawOwn (ab 0 + 16#64) sv svSz ⊢
        ∃ₛ lSv : List (BitVec 32),
          ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
          ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) := by
      unfold Big32x40RawOwn
      refine sepExists_mono fun lSv => ?_
      apply pure_sepConj_elim_left; rintro ⟨hb, hl, hs, hv⟩
      rw [dragon_raw_open_eq hl hs]
      exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) ⟨hb, hl, hs, hv⟩) Entails.rfl)
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 1040#64) (v := 8 * sc))
        (sepConj_mono hopen_sv Entails.rfl)) (by sep_perm))
  refine wpOps_pure_left ?_
  rintro ⟨hb_sc8', _⟩
  refine wpOps_conseq (Q :=
      (∃ₛ lSv : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      (ptsTo (ab 0 + 1040#64) .full
        (bigBufBytes (bigOfNat (8 * sc) ++ List.replicate (40 - (bigOfNat (8 * sc)).length) 0#32)
          (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
       ptsTo (ab 0 + 520#64) .full bsSc ∗
       Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
       Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) (by sep_perm) ?_
  refine wpOps_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (wpOps_exists_left fun lSv => ?_)
  refine wpOps_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
      (ptsTo (ab 0 + 1040#64) .full
        (bigBufBytes (bigOfNat (8 * sc) ++ List.replicate (40 - (bigOfNat (8 * sc)).length) 0#32)
          (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 520#64) .full bsSc ∗
       Big32x40Own (ab 0 + 688#64) (2 * sc) ∗
       Big32x40Own (ab 0 + 864#64) (4 * sc) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) (by sep_perm) (wpOps_pure_left ?_)
  rintro ⟨hb_sv, hlSv_len, _, hlSv_val⟩
  let arrSc8 := bigOfNat (8 * sc) ++ List.replicate (40 - (bigOfNat (8 * sc)).length) 0#32
  let arrSv := lSv ++ List.replicate (40 - svSz) 0#32
  have harrSc8 : arrSc8.length = 40 := by simp [arrSc8]; omega
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlSv_len]; omega
  refine wp_load_big_size (base := ab 0 + 1040#64) (arr := arrSc8)
    (sz := BitVec.ofNat 64 (bigOfNat (8 * sc)).length) harrSc8
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_size (base := ab 0 + 16#64) (arr := arrSv) (sz := BitVec.ofNat 64 svSz) harrSv
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  iterate 4 d_pure
  apply wpOps_nil_erased
  let m8 := max (bigOfNat (8 * sc)).length svSz
  have hm8_le : m8 ≤ 40 := by omega
  have hmax := bv64_max_val_eq hsc8_len_le hsvSz_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m8 < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  -- Reclose sv and sc8, open sc4 and sc2 for Blk47 size loads
  have hclose_sv : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv (BitVec.ofNat 64 svSz)) ⊢
      Big32x40RawOwn (ab 0 + 16#64) sv svSz :=
    dragon_rw_to_raw_val_scale hb_sv harrSv hsvSz_le
      (by simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlSv_val])
      (fun j hj1 hj2 => getElem_bigArr_zero hlSv_len hj1 hj2)
  have hclose_sc8 : ptsTo (ab 0 + 1040#64) .full (bigBufBytes arrSc8 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length)) ⊢
      Big32x40Own (ab 0 + 1040#64) (8 * sc) :=
    dragon_ptsTo_bigBuf_to_own hb_sc8' hsc8_len_le
  let arrSc4 := bigOfNat (4 * sc) ++ List.replicate (40 - (bigOfNat (4 * sc)).length) 0#32
  let arrSc2 := bigOfNat (2 * sc) ++ List.replicate (40 - (bigOfNat (2 * sc)).length) 0#32
  have harrSc4 : arrSc4.length = 40 := by simp [arrSc4]; omega
  have harrSc2 : arrSc2.length = 40 := by simp [arrSc2]; omega
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 864#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (4 * sc)).length ≤ 40⌝ ∗
      ⌜(ab 0 + 688#64).toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (2 * sc)).length ≤ 40⌝ ∗
      (ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ∗
       ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ∗
       Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40Own (ab 0 + 520#64) sc ∗
       Big32x40Own (ab 0 + 1040#64) (8 * sc) ∗
       ptsToU64 (ab 0) .full kBv ∗
       dragonExitCtx (ab 0) sretPtr decodedPtr dq mant minus plus exp inclusive ∗
       ptsToUninit bufPtr bufLen ∗
       Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       Pup)) ?_ ?_
  · exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 864#64) (v := 4 * sc))
        (sepConj_mono (dragon_own_to_ptsTo (ptr := ab 0 + 688#64) (v := 2 * sc))
          (sepConj_mono hclose_sv (sepConj_mono hclose_sc (sepConj_mono hclose_sc8 Entails.rfl)))))
        (by sep_perm))
  refine dragonWp_pure_left ?_; rintro ⟨hb_sc4', _⟩
  refine dragonWp_pure_left ?_; rintro ⟨hb_sc2', _⟩
  -- Step Blk47 -> Blk49
  refine dragonWp_step (blkId := 47) rfl rfl ?_
  d_pure
  refine wp_load_big_size (base := ab 0 + 864#64) (arr := arrSc4)
    (sz := BitVec.ofNat 64 (bigOfNat (4 * sc)).length) harrSc4
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_size (base := ab 0 + 688#64) (arr := arrSc2)
      (sz := BitVec.ofNat 64 (bigOfNat (2 * sc)).length) harrSc2
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; exact ab_add1_eq (ab 0) _ _ _) ?_)
  iterate 19 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  -- Normalize all pointer expressions in O(1) without bv_omega
  rw [ab_sub_eq (ab 0) (BitVec.ofInt 64 184) 4#64 180#64,
      ab_sub2_eq (ab 0) 1408#64 192#64 4#64 1212#64,
      ab_sub_eq (ab 0) (BitVec.ofInt 64 520) 4#64 516#64,
      ab_sub_eq (ab 0) (BitVec.ofInt 64 1040) 4#64 1036#64,
      ab_sub_eq (ab 0) (BitVec.ofInt 64 864) 4#64 860#64,
      ab_sub_eq (ab 0) (BitVec.ofInt 64 688) 4#64 684#64,
      ab_add_eq_self (ab 0) (BitVec.ofInt 64 16) 16#64,
      ab_add_eq_self (ab 0) (BitVec.ofInt 64 184) 184#64,
      ab_add_eq_self (ab 0) (BitVec.ofInt 64 520) 520#64]
  have hclose_sc4 : ptsTo (ab 0 + 864#64) .full (bigBufBytes arrSc4 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length)) ⊢
      Big32x40Own (ab 0 + 864#64) (4 * sc) := dragon_ptsTo_bigBuf_to_own hb_sc4' hsc4_len_le
  have hclose_sc2 : ptsTo (ab 0 + 688#64) .full (bigBufBytes arrSc2 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length)) ⊢
      Big32x40Own (ab 0 + 688#64) (2 * sc) := dragon_ptsTo_bigBuf_to_own hb_sc2' hsc2_len_le
  have hbuf0 : ptsToUninit bufPtr bufLen ⊢
      ptsTo bufPtr .full [] ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 0) (bufLen - 0) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, ptsTo_nil]
    sep_perm
  refine dragonWp_conseq ?_
    (dragon_main_loop_ok (digits := []) (svSz := svSz) (smlSz := smlSz) (smhSz := smhSz) (Pup := Pup)
      hbase_bnd hsret_bnd hbuf_bnd hbufLen64 hsc_pos hsc8_lt hk_eq hdlen_all hsafe rfl
      hsvSz_pos hsvSz_le hsmlSz_pos hsmlSz_le hsmhSz_pos hsmhSz_le hpure hpup)
  unfold dragonScalesOwn
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono hclose_sc4 (sepConj_mono hclose_sc2 (sepConj_mono hbuf0 Entails.rfl)))
      (by sep_perm))

end VerifiedLibraries.RustStd

end
