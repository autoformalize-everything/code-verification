/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.Mallocng.Proofs.ReallocFallback
public import VerifiedLibraries.Mallocng.Proofs.ReallocMremapA
import VerifiedLibraries.Mallocng.Proofs.ReallocEntry
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceA
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlace
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64ErasedSteps

/-!
# `__libc_realloc` `MMAP_SC` (`sc = 63`) Same-Page & `mremap` V4 Proof (`ReallocMremap`)

Verifies `libc_realloc_l2` `blk 45 .. blk 53 -> blk 36` (or `blk 34` fallback) directly
in ProofLib V4 (`wpBlockTerm`), reusing `mremapMmapPrefixSpecAt` from `ReallocMremapA`,
`wp_realloc_epilogue_36_gen` from `ReallocInPlace`, and `wp_realloc_fallback_34_pqr_at`
from `ReallocFallback`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.ErasedSteps
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Mallocng.ReallocV4

/-! ## 1. Pure V4 Evaluation Helpers -/

private theorem select_bool_reduce (c a b : Bool) :
    (if (if (Val.bool c).asBool = true then Val.bool a else Val.bool b).ty = Ty.bool then
      if (Val.bool c).asBool = true then Val.bool a else Val.bool b
    else Val.default Ty.bool) = Val.bool (if c then a else b) := by
  cases c <;> simp [Val.asBool, Val.ty]

private theorem val_asInt_w32_self (v : BitVec 32) : (Val.int .w32 v).asInt .w32 = v := rfl
private theorem val_asInt_w8_self (v : BitVec 8) : (Val.int .w8 v).asInt .w8 = v := rfl

private theorem trunc32_ofNat64 (n : Nat) :
    BitVec.truncate W.w32.bits (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat % 2 ^ 32 = (BitVec.ofNat 32 n).toNat
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem zext32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, W.bits,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem add_neg3_64 (a : BitVec 64) : a + 0xfffffffffffffffd#64 = a - 3#64 := by bv_omega
private theorem add_neg4_64 (a : BitVec 64) : a + 0xfffffffffffffffc#64 = a - 4#64 := by bv_omega
private theorem add_neg5_64 (a : BitVec 64) : a + 0xfffffffffffffffb#64 = a - 5#64 := by bv_omega
private theorem bv32_add_sub_cancel_l (a b : BitVec 32) : (a + b) - a = b := by bv_omega
private theorem bv32_eq_zero_of_add_eq (a b : BitVec 32) (h : a + b = a) : b = 0#32 := by bv_omega

private theorem lshr64_12_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> ((12#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (n / 4096) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (12#64 : BitVec 64).toNat % W.w64.bits = 12 := by decide
  rw [hm, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n / 4096 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem shl32_5_mod (v : BitVec 32) :
    v <<< ((5#32 : BitVec 32).toNat % W.w32.bits) = v <<< 5 := by
  have hm : (5#32 : BitVec 32).toNat % W.w32.bits = 5 := by decide
  rw [hm]

private theorem eval_mremap_blk45_cond {sc newReq : Nat} (hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hsc_cases : sc < 48 ∨ sc = Pure.MMAP_SC) :
    let c_sc := (0x2f#32 : BitVec 32).ult (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc))
    let c_eq := (BitVec.ofNat 64 newReq == 131051#64)
    let c_uge := (131051#64 : BitVec 64).ule (BitVec.ofNat 64 newReq)
    ((if c_sc = true then c_uge else false) && !(if c_sc = true then c_eq else false)) =
      decide (sc = Pure.MMAP_SC ∧ Pure.MMAP_THRESHOLD ≤ newReq) := by
  dsimp only
  have hmax_lt : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have htr_sc : BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc) = BitVec.ofNat 32 sc := trunc32_ofNat64 sc
  rw [htr_sc]
  have hlt_sc : (0x2f#32 : BitVec 32).ult (BitVec.ofNat 32 sc) = decide (sc = Pure.MMAP_SC) := by
    rcases hsc_cases with h48 | h63
    · have hne : sc ≠ Pure.MMAP_SC := by unfold Pure.MMAP_SC; omega
      rw [decide_eq_false hne]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
      exact decide_eq_false (by omega)
    · rw [h63]; decide
  rw [hlt_sc]
  by_cases h63 : sc = Pure.MMAP_SC
  · simp only [h63, decide_true, ↓reduceIte]
    have hthr : Pure.MMAP_THRESHOLD = 131052 := rfl
    have heq : (BitVec.ofNat 64 newReq == 131051#64) = decide (newReq = 131051) := by
      cases h : decide (newReq = 131051)
      · rw [beq_eq_false_iff_ne]; intro hb
        have htn := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
        exact (decide_eq_false_iff_not.mp h) htn
      · rw [decide_eq_true_iff.mp h]; exact beq_self_eq_true _
    have huge : (131051#64 : BitVec 64).ule (BitVec.ofNat 64 newReq) = decide (131051 ≤ newReq) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)]
    rw [heq, huge, hthr]
    by_cases h1 : 131052 ≤ newReq
    · have h2 : 131051 ≤ newReq := by omega
      have h3 : newReq ≠ 131051 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : newReq = 131051
      · simp [h2]
      · have h3 : ¬(131051 ≤ newReq) := by omega
        simp [h1, h3]
  · simp [h63]

private theorem packMetaFlags_lo16_and_fc0_ne_false {lastIdx mapPages : Nat} {freeable : Bool} :
    ((BitVec.truncate W.w32.bits
        (BitVec.zeroExtend 64
          ((Pure.packMetaFlags lastIdx freeable Pure.MMAP_SC mapPages).extractLsb' 0 16)) &&&
      0xfc0#32) != 0xfc0#32) = false := by
  have heq : BitVec.truncate W.w32.bits
      (BitVec.zeroExtend 64
        ((Pure.packMetaFlags lastIdx freeable Pure.MMAP_SC mapPages).extractLsb' 0 16)) &&&
      0xfc0#32 = 0xfc0#32 :=
    realloc_packMetaFlags_lo16_and_fc0_32 (lastIdx := lastIdx) (mapPages := mapPages) (freeable := freeable)
  rw [heq]; rfl

private theorem mremap_ibHdrByte_eq_tag {newRemSlack : Nat} {tag : BitVec 32}
    (htag : BitVec.truncate 8 tag = Pure.ibHdrByte 0 newRemSlack) :
    BitVec.truncate W.w8.bits (tag + 0#32) = Pure.ibHdrByte 0 newRemSlack := by
  rw [BitVec.add_zero]; exact htag

private theorem mremap_tag0_tr8 :
    BitVec.truncate 8 (BitVec.truncate W.w32.bits 0#64) = Pure.ibHdrByte 0 0 := by
  unfold Pure.ibHdrByte Pure.ibHdrTag5; decide

private theorem mremap_tag_ge5_tr8 {newRemSlack : Nat} (hge5 : 5 ≤ newRemSlack) :
    BitVec.truncate 8 (BitVec.truncate W.w32.bits 0xa0#64) = Pure.ibHdrByte 0 newRemSlack := by
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  simp only [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte]
  decide

private theorem mremap_tag_le4_tr8 {newRemSlack : Nat} (hpos : 1 ≤ newRemSlack) (hle4 : newRemSlack ≤ 4) :
    BitVec.truncate 8
      (BitVec.truncate W.w32.bits
        (BitVec.zeroExtend W.w64.bits ((BitVec.ofNat 32 newRemSlack &&& 7#32) <<< 5))) =
    Pure.ibHdrByte 0 newRemSlack := by
  have h1 := ubfiz32_mremap_le4 hpos hle4
  rw [trunc32_ofNat64 newRemSlack, shl32_5_mod, BitVec.add_zero] at h1
  exact h1

private theorem neg1_add1_eq_zero : (-1#64 : BitVec 64) + 1#64 = 0#64 := by bv_omega

private theorem add1_eq_zero_iff_neg1 (a : BitVec 64) : (a + 1#64 == 0#64) = (a == -1#64) := by
  cases h : (a == -1#64)
  · rw [beq_eq_false_iff_ne] at h ⊢
    intro h0; apply h; bv_omega
  · rw [beq_iff_eq] at h; rw [h, neg1_add1_eq_zero]; rfl

private theorem sle32_4_ofNat {n : Nat} (hn : n < 4096) :
    (BitVec.ofNat 32 n).sle 4#32 = decide (n ≤ 4) := by
  rw [BitVec.sle_eq_decide]
  have htoInt : (BitVec.ofNat 32 n).toInt = ((n : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), show 2 * n < 2 ^ 32 by omega]
  rw [htoInt]
  change decide (((n : Nat) : Int) ≤ 4) = decide (n ≤ 4)
  by_cases h : n ≤ 4 <;> simp [h] <;> omega

local macro "v4_pure1" : tactic =>
  `(tactic| (
    apply wpOps_pure_eval
    focus (
      simp (config := { failIfUnchanged := false }) only
        [evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred, evalOvfPred,
         envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
         val_asInt_self_v4, val_asInt_w32_self, val_asInt_w8_self,
         List.getD_cons_zero, List.getD_cons_succ]
      simp (config := { failIfUnchanged := false }) only [select_bool_reduce]
      simp (config := { failIfUnchanged := false }) only [realloc_val_asBool_bool, val_asInt_self_v4]
      rfl)))

local macro "v4_pures" : tactic => `(tactic| repeat v4_pure1)

local macro "v4_rev" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [List.reverse, List.reverseAux]; rfl))

local macro "v4_args_norm" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only
      [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4])

local macro "v4_args" : tactic => `(tactic| (v4_args_norm; rfl))

local macro "v4_cond" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [envGet_zero_v4, envGet_succ_v4]; rw [realloc_val_asBool_bool]))

/-! ## 2. `blk 52 -> blk 36` & `blk 50 / blk 51 -> blk 52` Steppers -/

private theorem step_mremap_blk52_to_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {F : SepProp} {newPtr : BitVec 64} {remSlack newRemSlack : Nat} {tag64 : BitVec 64}
    (htag : BitVec.truncate 8 (BitVec.truncate W.w32.bits tag64) = Pure.ibHdrByte 0 newRemSlack)
    (hpost : (ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗ F) ⊢
      post [.int .w64 newPtr]) :
    (ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 52
      [.int .w64 newPtr, .int .w64 tag64] := by
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w8_keep (addr := newPtr - 3#64) (dq := .full) (v := Pure.ibHdrByte 0 remSlack)
    (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 newPtr)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_store_u8_erased (addr := newPtr - 3#64)
    (oldV := Pure.ibHdrByte 0 remSlack) (newV := Pure.ibHdrByte 0 newRemSlack)
    (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg3_64 newPtr)
    (by rw [envGet_zero_v4, ibHdrByte_and1f_zext32 (by decide), mremap_ibHdrByte_eq_tag htag]) ?_
  apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_br_eq (by v4_args) ?_
  exact wp_realloc_epilogue_36_gen hpost

private theorem step_mremap_slack_50_to_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {F : SepProp} {newPtr pEndNew newEndAll : BitVec 64} {remSlack newRemSlack : Nat}
    (hnr_pos : 1 ≤ newRemSlack) (hnr_lt : newRemSlack < 4096)
    (hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew)
    (hpost : (ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
      activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F) ⊢ post [.int .w64 newPtr]) :
    (ptsToUninit pEndNew newRemSlack ∗
      ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 50
      [.int .w64 (BitVec.ofNat 64 newRemSlack), .int .w64 newPtr, .int .w64 newEndAll] := by
  have hu_split : ptsToUninit pEndNew newRemSlack =
      (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
    conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  have haddr_strb : newEndAll +
      BitVec.signExtend W.w64.bits (0#32 - BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) =
      pEndNew := by
    rw [trunc32_ofNat64 newRemSlack]
    change newEndAll + (0#32 - BitVec.ofNat 32 newRemSlack).signExtend 64 = pEndNew
    rw [neg32_sxtw_mremap hnr_pos hnr_lt, hpEndNew_sub]
  rw [hu_split]
  wp_erased_enter_l2
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_uninit_u8_erased (addr := pEndNew) (newV := 0#8)
      (P := ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ F)
      (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact haddr_strb)
      (by rw [envGet_zero_v4]) ?_)
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hnr4 : newRemSlack ≤ 4
  · refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [trunc32_ofNat64 newRemSlack, sle32_4_ofNat hnr_lt, decide_eq_true hnr4])
      (by v4_args_norm; rw [trunc32_ofNat64 newRemSlack, shl32_5_mod]) ?_
    have hsuf_eq : (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
        activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      unfold activeSlotSuffixSep ptsToU8
      simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
    refine Entails.trans (by rw [← hsuf_eq]; sep_frame)
      (step_mremap_blk52_to_36 (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F)
        (mremap_tag_le4_tr8 hnr_pos hnr4) hpost)
  · have hnr5_ge : 5 ≤ newRemSlack := by omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [trunc32_ofNat64 newRemSlack, sle32_4_ofNat hnr_lt, decide_eq_false hnr4])
      (by v4_args) ?_
    wp_erased_enter_l2
    v4_pures
    have hsplit5_join : ∀ v : BitVec 32,
        (ptsToU8 (newEndAll - 5#64) .full 0#8 ∗ ptsToU32 (newEndAll - 4#64) .full v) =
        ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 v) := by
      intro v; unfold ptsToU8 ptsToU32
      have hsub4 : newEndAll - 4#64 =
          (newEndAll - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
        dsimp only [List.length]; exact (sub5_add1_eq_sub4 newEndAll).symm
      rw [hsub4]; exact (ptsTo_append (by simp)).symm
    by_cases hnr5 : newRemSlack = 5
    · have hp5 : pEndNew = newEndAll - 5#64 := by rw [← hpEndNew_sub, hnr5]
      have hu4 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) = ptsToUninit (newEndAll - 4#64) 4 := by
        rw [hp5, sub5_add1_eq_sub4 newEndAll, hnr5]
      rw [hu4, hp5]
      refine wpOps_store_u8_erased (addr := newEndAll - 5#64) (oldV := 0#8) (newV := 0#8)
        (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 newEndAll)
        (by rw [envGet_zero_v4]) ?_
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := newEndAll - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (newEndAll - 5#64) .full 0#8 ∗
            ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 newEndAll)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      apply ErasedSteps.wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args) ?_
      have hsuf5 : (ptsToU8 (newEndAll - 5#64) .full 0#8 ∗
          ptsToU32 (newEndAll - 4#64) .full (BitVec.ofNat 32 5)) =
          activeSlotSuffixSep pEndNew newEndAll 5 := by
        rw [hsplit5_join]; unfold activeSlotSuffixSep; simp
      refine Entails.trans (by rw [hnr5, ← hsuf5]; sep_frame)
        (step_mremap_blk52_to_36 (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F)
          (mremap_tag_ge5_tr8 hnr5_ge) hpost)
    · have hnr6 : 6 ≤ newRemSlack := by omega
      have hu6 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) =
          (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToUninit (newEndAll - 5#64) 1 ∗ ptsToUninit (newEndAll - 4#64) 4) := by
        have h1 : newRemSlack - 1 = (newRemSlack - 6) + 5 := by omega
        have h2 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = newEndAll - 5#64 := by
          rw [← hpEndNew_sub]; exact sub_add1_add_sub6_eq_sub5 hnr6
        rw [h1, ptsToUninit_add (by omega), h2, show (5 : Nat) = 1 + 4 from rfl,
          ptsToUninit_add (by decide), sub5_add1_eq_sub4 newEndAll]
      rw [hu6]
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u8_erased (addr := newEndAll - 5#64) (newV := 0#8)
          (P := ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToUninit (newEndAll - 4#64) 4 ∗
            ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 newEndAll)
          (by rw [envGet_zero_v4]) ?_)
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := newEndAll - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (newEndAll - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
            ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 newEndAll)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      apply ErasedSteps.wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args) ?_
      have hsuf6 :
          (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToU8 (newEndAll - 5#64) .full 0#8 ∗
            ptsToU32 (newEndAll - 4#64) .full (BitVec.ofNat 32 newRemSlack)) =
          activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
        unfold activeSlotSuffixSep
        simp only [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega,
          beq_false_of_ne (by omega : newRemSlack ≠ 5), Bool.false_eq_true, ↓reduceIte]
        rw [← hsplit5_join]; dsimp only [ptsToU8]
      refine Entails.trans (by rw [← hsuf6]; sep_frame)
        (step_mremap_blk52_to_36 (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F)
          (mremap_tag_ge5_tr8 hnr5_ge) hpost)

/-! ## 3. Shared Commit Block `blk 49 -> (blk 52 | blk 50 .. 52) -> blk 36` -/

private def mremapHeapTail (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physRem physExtra slotsRem slotsExtra : Nat) : SepProp :=
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem (physRem + physExtra) ∗ vaSlotsAt vg (slotsRem + slotsExtra)

private theorem mremapHeapTail_intro_heap {vg : VaGranularity} {R : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {st : Pure.MallocngState} {gPos allocId newReq off newPages : Nat}
    {newBase : BitVec 64} {retiredIds : List Nat}
    {physRem physExtra slotsRem slotsExtra physAvail slotsAvail oldReq : Nat}
    (hgPos : gPos < st.groups.length)
    (hinv' : Pure.MallocngStateInv (Pure.mremapResizeState st gPos newBase newPages allocId newReq off))
    (hcap' : 4096 * (Pure.mremapResizeState st gPos newBase newPages allocId newReq off).metaAreas.length +
      ((Pure.mremapResizeState st gPos newBase newPages allocId newReq off).groups.map Pure.GroupDesc.physBytes).sum +
      physRem + physExtra ≤ maxHeapPhysInit vg)
    (hR_mono : R.ShiftMono)
    (hR_next : R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem) :
    let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
    (ghostNatMapAuth γ st'.allocTable ∗
      sepList (groupSepAt vg) st'.groups ∗
      mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
    MallocngHeapPAt vg R γ pl
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (slotsAvail - Pure.reallocSlotsCost newReq) := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let g' := Pure.mremapResizeGroup g newBase newPages allocId newReq off
  have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
    dsimp only [st', Pure.mremapResizeState, g, g']
    rw [List.getElem?_eq_getElem hgPos]
  have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
    rw [hst'_eq]
    exact (mallocCtxSep_set_group (pl.atomAddr malloc_contextAtom.id) st gPos hgPos g' rfl rfl).symm
  refine Entails.trans ?_ (MallocngHeapPAt_mono hR_mono hb_phys hb_slots)
  unfold MallocngHeapPAt mremapHeapTail
  refine Entails.trans ?_ (sepExists_intro _ st')
  refine Entails.trans ?_ (sepExists_intro _ physExtra)
  refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv', hcap', hR_next⟩ ?_
  rw [hctx_eq, hst'_eq]
  sep_frame

private theorem step_mremap_commit_49_p_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos allocId oldReq newReq off newPages : Nat}
    {newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : Pure.BlockInfo} {P_suf : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hR_mono : R.ShiftMono)
    (hR_next : R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hSufBupd : P_suf ⊢ |==> ptsToUninit ((newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length)
      (newPages * 4096 - (16 + 16 * off + bs.length))) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    (mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
      P_suf ∗
      anonRange newBase newLen ∗
      vmaTokenAt vg newBase newLen ∗
      groupMetaOnlySep g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets))
      tailPost onExit 49
      [.int .w64 newBase,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 (BitVec.ofNat 64 (16 * off)),
       .int .w64 g.metaAddr,
       .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 (newReq + 4115 + 16 * off)),
       .int .w64 (BitVec.ofNat 64 newLen)] := by
  intro g remSlack newLen
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx0 hsl
  obtain ⟨hlast0, _, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmax_req_val : Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
  have hnewLen_ge := Pure.mmapAllocPageBytes_ge newReq (16 * off)
  have hnewLen_sl := Pure.mmapAllocPageBytes_slack_lt_page newReq (16 * off)
  rw [← hnew_pg] at hnewLen_ge hnewLen_sl
  have hnp_pos : 0 < newPages := by omega
  have hnp_lt52 : newPages < 2 ^ 52 := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤
        Pure.MAX_HEAP_PHYS_INIT := by
    have hvg_le : maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by cases vg <;> decide
    dsimp only [g]; omega
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    Pure.mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg haddr_min haddr_pg haddr_va hcap0
  let g' := Pure.mremapResizeGroup g newBase newPages allocId newReq off
  let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
  let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
  let newInfo : Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off)
    reqSize := newReq
    groupId := g.groupId
    slotIdx := 0
    offUnits := off
    sc := Pure.MMAP_SC
    mapPages := newPages
  }
  have hnewPtr_eq : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off) = newPtr := by
    unfold Pure.GroupDesc.slotAddr; dsimp only [g', Pure.mremapResizeGroup, newPtr]; simp
  have hstr_new : g'.stride = newLen - 16 := by
    unfold Pure.GroupDesc.stride; dsimp only [g', Pure.mremapResizeGroup, newLen]
    rw [hsc63]; exact Pure.groupStride_mmap
  let newMaxReq := (newLen - 20) - 16 * off
  let newRemSlack := newMaxReq - newReq
  have hnr_eq : newRemSlack = (g'.stride - 4) - (16 * off + newReq) := by omega
  have hnr_lt : newRemSlack < 4096 := by omega
  let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4)
  let pEndNew := newPtr + BitVec.ofNat 64 newReq
  have hslotEnd_eq : g'.slotEndAddr 0 = newEndAll := by
    unfold Pure.GroupDesc.slotEndAddr
    rw [hstr_new]; dsimp only [g', Pure.mremapResizeGroup, newEndAll]; congr 2; omega
  have hpEndNew_add : pEndNew + BitVec.ofNat 64 newRemSlack = newEndAll := by
    dsimp only [pEndNew, newPtr, newEndAll]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew := by
    rw [← hpEndNew_add, BitVec.add_sub_cancel]
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hnewPtr_nz : newPtr ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    have hmin_v : Pure.PURE_MMAP_MIN_ADDR = 65536 := rfl
    rw [hnewPtr_tn] at this
    change newBase.toNat + 16 + 16 * off = 0 at this; omega
  have hnewPtr_al : newPtr.toNat % 16 = 0 := by rw [hnewPtr_tn]; omega
  have hnewPtr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT := by
    have : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl; rw [hnewPtr_tn]; omega
  have hnewPtr_64 : newPtr.toNat + newReq ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  have huninit_split :
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        ptsToUninit pEndNew newRemSlack ∗
        ptsToUninit newEndAll 1 ∗
        ptsToUninit (newEndAll + 1#64) 3) := by
    have hlen_sum : newLen - (16 + 16 * off + bs.length) =
        (newReq - bs.length) + (newRemSlack + (1 + 3)) := by omega
    have ha1 : (newPtr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (newReq - bs.length) = pEndNew := by
      dsimp only [pEndNew]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (newReq - bs.length) = newReq by omega]
    conv => lhs; rw [hlen_sum]
    rw [ptsToUninit_add (by omega), ha1, ptsToUninit_add (by omega), hpEndNew_add, ptsToUninit_add (by decide)]
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  let newFlags := Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages
  let MetaOther : SepProp :=
    ptsToU64 g.metaAddr .full g.prevMeta ∗
    ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    ptsToU32 (g.metaAddr + 28#64) .full g.freedMask
  let HdrNew : SepProp :=
    ptsToU64 newBase .full g.metaAddr ∗
    ptsTo (newBase + 8#64) .full [activeByte] ∗
    ptsToUninit (newBase + 9#64) 3
  let SlotStatic : SepProp :=
    activeSlotOuterPrefixSep (newBase + 16#64) off ∗
    ptsToU8 (newPtr - 4#64) .full 0#8 ∗
    ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off))
  let TailRest : SepProp :=
    ptsToUninit (newEndAll + 1#64) 3 ∗ anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen
  let UserNew : SepProp :=
    ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length)
  let RestM : SepProp :=
    MetaOther ∗ HdrNew ∗ SlotStatic ∗ TailRest ∗ UserNew ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
    ghostNatMapAuth γ st'.allocTable ∗
    mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra
  -- Reassembly postcondition (each `sep_frame` sees <= 10 conjuncts!)
  have hpost_reasm :
      (ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
        ptsToU8 newEndAll .full 0#8 ∗ RestM) ⊢
      |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail [.int .w64 newPtr]) := by
    have hmeta'_in :
        (MetaOther ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags) ⊢ groupMetaOnlySep g' := by
      dsimp only [MetaOther]; unfold groupMetaOnlySep
      dsimp only [g', Pure.mremapResizeGroup, newFlags]; sep_frame
    have hhdr'_in : HdrNew ⊢ groupHdrOnlySep g' := by
      dsimp only [HdrNew]; unfold groupHdrOnlySep; dsimp only [g', Pure.mremapResizeGroup]
      refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
      exact Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
        (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (newBase + 8#64) .full [ab]) activeByte)
    have htail'_eq : (ptsToU8 newEndAll .full 0#8 ∗ TailRest) = groupTailSepAt vg g' := by
      dsimp only [TailRest]; unfold groupTailSepAt ptsToU8
      have hmp' : 0 < g'.mapPages := hnp_pos
      have hgl' : g'.lastIdx = 0 := hlast0
      have hend' : g'.groupAddr + BitVec.ofNat 64 (12 + (g'.lastIdx + 1) * g'.stride) = newEndAll := by
        rw [← hslotEnd_eq]; unfold Pure.GroupDesc.slotEndAddr; rw [hgl']
      have hrem3 : g'.mapPages * 4096 - (13 + (g'.lastIdx + 1) * g'.stride) = 3 := by
        have hmp_val : g'.mapPages = newPages := rfl
        rw [hgl', Nat.zero_add, Nat.one_mul, hstr_new, hmp_val]; omega
      simp only [hmp', ↓reduceIte, hend', hrem3]
      dsimp only [g', Pure.mremapResizeGroup, newLen]
    have hslots'_in :
        (SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
          activeSlotSuffixSep pEndNew newEndAll newRemSlack) ⊢
        sepList (slotSep g') g'.slots.zipIdx := by
      have hg's : g'.slots = [.userAlloc allocId newReq off] := rfl
      rw [hg's]; simp only [List.zipIdx, sepList, slotSep, Nat.zero_mul, sepConj_emp]
      dsimp only [SlotStatic]
      have hsa0 : g'.slotAddr 0 = newBase + 16#64 := by
        unfold Pure.GroupDesc.slotAddr; dsimp only [g', Pure.mremapResizeGroup]; simp
      rw [hsa0, hslotEnd_eq, ← hnr_eq]
      unfold activeSlotPrefixSep; dsimp only [pEndNew, newPtr]
      rw [Nat.zero_add, BitVec.add_assoc (newBase + 16#64), ← BitVec.ofNat_add]
      by_cases hoff0 : off = 0
      · subst hoff0; unfold activeSlotOuterPrefixSep; simp only [Nat.mul_zero, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
        rw [ibHeaderBytes0_split (newBase + 16#64) newRemSlack 0]; sep_frame
      · unfold activeSlotOuterPrefixSep; simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
        rw [ibHeaderBytes0_split (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) newRemSlack off]; sep_frame
    have hgroups_eq : (groupSepAt vg g' ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
        sepList (groupSepAt vg) st'.groups := by
      have hst'_g : st'.groups = st.groups.set gPos g' := by
        dsimp only [st', Pure.mremapResizeState]; rw [List.getElem?_eq_getElem hgPos]
      rw [hst'_g, ← sepList_set (groupSepAt vg) st.groups gPos hgPos g']
      exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hblk_in : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ⊢
        MallocngBlock γ newPtr newReq := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId)
      refine Entails.trans ?_ (sepExists_intro _ newInfo)
      exact pure_sepConj_intro_left ⟨hnewPtr_nz, hnewPtr_al, hnewPtr_64, hnewPtr_eq, rfl⟩ Entails.rfl
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem + physExtra ≤ maxHeapPhysInit vg := by
      have hg_phys : g.physBytes = g.mapPages * 4096 := rfl
      have hg_le_sum : g.mapPages * 4096 ≤ (st.groups.map Pure.GroupDesc.physBytes).sum := by
        rw [← hg_phys]; exact nat_le_sum_of_mem (List.mem_map_of_mem hg_mem)
      dsimp only [st']; rw [hma_len']; omega
    have hheap_in := mremapHeapTail_intro_heap (vg := vg) (R := R) (γ := γ) (pl := pl)
      (st := st) (gPos := gPos) (allocId := allocId) (newReq := newReq) (off := off)
      (newPages := newPages) (newBase := newBase) (retiredIds := retiredIds)
      (physRem := physRem) (physExtra := physExtra) (slotsRem := slotsRem) (slotsExtra := slotsExtra)
      (physAvail := physAvail) (slotsAvail := slotsAvail) (oldReq := oldReq)
      hgPos hinv' hcap' hR_mono hR_next hb_phys hb_slots
    dsimp only [RestM]
    refine Entails.trans (show _ ⊢
        (MetaOther ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags) ∗
        HdrNew ∗
        (SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 newRemSlack) ∗
          activeSlotSuffixSep pEndNew newEndAll newRemSlack) ∗
        (ptsToU8 newEndAll .full 0#8 ∗ TailRest) ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra ∗
        UserNew by sep_frame) ?_
    rw [htail'_eq]
    refine Entails.trans (sepConj_mono hmeta'_in (sepConj_mono hhdr'_in (sepConj_mono hslots'_in Entails.rfl))) ?_
    have hgrp_in :
        (groupMetaOnlySep g' ∗ groupHdrOnlySep g' ∗ sepList (slotSep g') g'.slots.zipIdx ∗
          groupTailSepAt vg g') = groupSepAt vg g' := by
      unfold groupSepAt groupMetaOnlySep groupHdrOnlySep groupTailSepAt
      simp only [sepConj_assoc]
    refine Entails.trans (show _ ⊢
        ((groupMetaOnlySep g' ∗ groupHdrOnlySep g' ∗ sepList (slotSep g') g'.slots.zipIdx ∗
          groupTailSepAt vg g') ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra ∗
        UserNew by sep_frame) ?_
    rw [hgrp_in, hgroups_eq]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hblk_in)) ?_
    refine Entails.trans (show _ ⊢
        (ghostNatMapAuth γ st'.allocTable ∗ sepList (groupSepAt vg) st'.groups ∗
          mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ∗
        (UserNew ∗ MallocngBlock γ newPtr newReq) by sep_frame) ?_
    refine Entails.trans (sepConj_mono_left _ hheap_in) ?_
    refine Entails.trans ?_ (bupd_intro _)
    have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
    rw [halloc, emp_sepConj]; unfold reallocGrowV4Post; dsimp only [UserNew]
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    exact pure_sepConj_intro_left ⟨rfl, hnewPtr_nz, hnewPtr_al, hnewPtr_va, hnewPtr_64⟩ (by sep_frame)
  -- Pure arithmetic for `blk 49`
  have hlen_sub20 : BitVec.ofNat 64 newLen - 0x14#64 = BitVec.ofNat 64 (newLen - 20) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]
  have hmaxReq_sub : BitVec.ofNat 64 newLen - 0x14#64 - BitVec.ofNat 64 (16 * off) =
      BitVec.ofNat 64 newMaxReq := by
    rw [hlen_sub20]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newMaxReq < 2 ^ 64)]
  have hnewEnd_eq : (newBase + 0x10#64) + (BitVec.ofNat 64 newLen - 0x14#64) = newEndAll := by
    rw [hlen_sub20]; dsimp only [newEndAll]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (newLen - 20) = newLen - 4 by omega]
  have hlshr_np : BitVec.ofNat 64 (newReq + 4115 + 16 * off) >>> ((0xc#64 : BitVec 64).toNat % W.w64.bits) =
      BitVec.ofNat 64 newPages := by
    rw [lshr64_12_ofNat (by omega)]
    congr 1; have hp := page_align_4115 newReq off; rw [← hnew_pg] at hp; omega
  have hsub_nr : BitVec.zeroExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newMaxReq) -
       BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) =
      BitVec.ofNat 64 newRemSlack := by
    rw [trunc32_ofNat64 newMaxReq, trunc32_ofNat64 newReq]
    have hsub32 : BitVec.ofNat 32 newMaxReq - BitVec.ofNat 32 newReq = BitVec.ofNat 32 newRemSlack := by
      have h1 : BitVec.ofNat 32 newMaxReq = BitVec.ofNat 32 newReq + BitVec.ofNat 32 newRemSlack := by
        rw [← BitVec.ofNat_add, show newReq + newRemSlack = newMaxReq by omega]
      rw [h1]; exact bv32_add_sub_cancel_l _ _
    rw [hsub32]; exact zext32_ofNat64 (by omega)
  -- `|==>` preparation before `op[11]` store (`<= 10` conjuncts!)
  have hBupd49 :
      (mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        P_suf ∗ anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗
        groupMetaOnlySep g ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
      |==> (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
          ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestM)) := by
    have hghost_upd :
        (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) := by
      rw [htbl']; exact ghostNatMap_update (γ := γ) (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo newInfo)
    have hboth := bupd_both_mr hSufBupd hghost_upd
    have hmeta_un : groupMetaOnlySep g ⊢
        (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ MetaOther) := by
      unfold groupMetaOnlySep; dsimp only [MetaOther, flags]; sep_frame
    have hpref_un : mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ⊢
        (HdrNew ∗ SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗ ptsTo newPtr .full bs) := by
      unfold mmapPrefixAt; dsimp only [HdrNew, SlotStatic, newPtr]
      rw [ibHeaderBytes0_split newPtr remSlack off]; sep_frame
    refine Entails.trans (show _ ⊢
        (P_suf ∗ (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info))) ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        groupMetaOnlySep g ∗
        anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra by sep_frame) ?_
    refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono hpref_un (sepConj_mono_left _ hmeta_un))) ?_
    dsimp only [RestM, TailRest, UserNew, newPtr, newLen]
    rw [huninit_split]; sep_frame
  -- Step `blk 49`!
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w64_keep (addr := g.metaAddr + 32#64) (dq := .full) (v := flags)
    (by rw [envGet_zero_v4, val_as64_int64])
    (by unfold groupMetaOnlySep; sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_store_w64_bupd (addr := g.metaAddr + 16#64) (oldV := g.groupAddr) (newV := newBase)
    (by rw [envGet_zero_v4, val_as64_int64])
    (by rw [envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_zero_v4])
    hBupd49 ?_
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_u64_erased (addr := g.metaAddr + 32#64) (oldV := flags) (newV := newFlags)
      (P := ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
        ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestM)
      (by rw [envGet_zero_v4, val_as64_int64])
      (by rw [envGet_succ_v4, envGet_succ_v4, envGet_zero_v4, hlshr_np]
          exact congrArg (Val.int .w64) (bvInsertBits_packMetaFlags_pages hnp_lt52)) ?_)
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_uninit_u8_erased (addr := newEndAll) (newV := 0#8)
      (P := ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
        ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
        ptsToUninit pEndNew newRemSlack ∗ RestM)
      (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact hnewEnd_eq)
      (by rw [envGet_zero_v4]) ?_)
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hnr0 : newRemSlack = 0
  · have hmax_eq_new : newMaxReq = newReq := by dsimp only [newRemSlack] at hnr0; omega
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hmaxReq_sub, hmax_eq_new, beq_self_eq_true])
      (by v4_args) ?_
    have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      rw [hnr0]; unfold activeSlotSuffixSep; simp
    refine Entails.trans (by rw [hsuf0]; dsimp only [newPtr]; sep_frame)
      (step_mremap_blk52_to_36 (remSlack := remSlack)
        (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
          ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestM)
        (by rw [hnr0]; exact mremap_tag0_tr8) hpost_reasm)
  · have hnr_pos : 1 ≤ newRemSlack := by omega
    have hneq_f : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newMaxReq) ==
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) = false := by
      rw [trunc32_ofNat64 newMaxReq, trunc32_ofNat64 newReq, beq_eq_false_iff_ne]
      intro h
      have h2 : BitVec.ofNat 32 newMaxReq = BitVec.ofNat 32 newReq + BitVec.ofNat 32 newRemSlack := by
        rw [← BitVec.ofNat_add, show newReq + newRemSlack = newMaxReq by omega]
      have h3 : BitVec.ofNat 32 newRemSlack = 0#32 :=
        bv32_eq_zero_of_add_eq (BitVec.ofNat 32 newReq) (BitVec.ofNat 32 newRemSlack) (h2.symm.trans h)
      have htn := congrArg BitVec.toNat h3
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at htn
      change newRemSlack = 0 at htn; omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hmaxReq_sub]; exact hneq_f)
      (by v4_args_norm; rw [hmaxReq_sub, hsub_nr, hnewEnd_eq]) ?_
    refine Entails.trans (by dsimp only [newPtr]; sep_frame)
      (step_mremap_slack_50_to_36 (remSlack := remSlack) hnr_pos hnr_lt hpEndNew_sub
        (F := ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestM) hpost_reasm)

/-! ## 4. Main `blk 45 .. blk 53` Dispatcher (`wp_realloc_mremap_45_pqr_at`) -/

/-- Steps `libc_realloc_l2` `blk 45 .. blk 53`, either taking fallback (`blk 34`) when
    `g.sc < 48 ∨ newReq ≤ 131051` or `__mremap` returns `MAP_FAILED`, or completing the
    `MMAP_SC` resize (same-page or `mremap` success) via `step_mremap_commit_49_p_at`. -/
public theorem wp_realloc_mremap_45_pqr_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hR_mono : R.ShiftMono)
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs oldReq)))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hCallMremap : ∀ (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off' uninitReq kRem : Nat),
      envCtx.calls symMremap ccMremap
        (v4SpecOfAbiSpec1 ccMremap cc4_1
          (mremapMmapPrefixSpecAt vg metaAddr activeByte remSlack off' uninitReq kRem bs)))
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP_cur : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hR_mremap : ∀ (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
      (newBase : BitVec 64) (newPages : Nat),
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      (st.groups[gPos]'hgPos).mapPages ≤ newPages →
      newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off) →
      Pure.MMAP_THRESHOLD ≤ newReq →
      MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % PAGE_SIZE = 0 →
      newBase.toNat + newPages * 4096 ≤ USER_VA_LIMIT →
      R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
        (physAvail - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
        physExtra
        (slotsAvail - (vmaTokenSlotCost vg (newPages * 4096) -
          vmaTokenSlotCost vg ((st.groups[gPos]'hgPos).mapPages * 4096)))
        slotsExtra)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hnew_slot : Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hva_guard : largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + slotsExtra)) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets))
      tailPost onExit 45
      [.int .w64 g.groupAddr,
       .int .w64 flags,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 (g.slotAddr idx),
       .int .w64 131051#64,
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64),
       .int .w64 (ptr + BitVec.ofNat 64 oldReq),
       .int .w64 0#64] := by
  intro g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfb34 := wp_realloc_fallback_34_pqr_at (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (tailPost := tailPost) (P := P) (Q := Q) (R := R) (γ := γ) (pl := pl)
    (retiredIds := retiredIds) (info := info)
    hR_mono hCallMalloc hCallMemcpy hCallFree hinv hcap hP_cur hgPos hidx hsl
    hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req hnew_pos hnew_max hlen_bs hle_grow
    hphys_avail hslots_avail
  -- Step `blk 45`
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hmmap : g.sc = Pure.MMAP_SC ∧ Pure.MMAP_THRESHOLD ≤ newReq
  · rcases hmmap with ⟨hsc63, hnew_thr⟩
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [select_bool_reduce, select_bool_reduce, realloc_val_asBool_bool, realloc_val_asBool_bool, realloc_val_asBool_bool,
            eval_mremap_blk45_cond hnew_max hsf.sc_cases, decide_eq_true ⟨hsc63, hnew_thr⟩])
      (by v4_args) ?_
    -- Step `blk 46`: assert `(trunc32 fl16 &&& 0xfc0#32) == 0xfc0#32`
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    refine realloc_wpTerm_condBr_false
      (by v4_cond; dsimp only [flags]; rw [hsc63]; exact packMetaFlags_lo16_and_fc0_ne_false)
      (by v4_args) ?_
    -- `MMAP_SC` structural facts (`idx = 0`, `oldLen`, `newLen`, `newPages`)
    obtain ⟨hlast0, hmp_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
    have hidx_eq0 : idx = 0 := by have := hsf.slots_len; dsimp only [g] at *; omega
    subst hidx_eq0
    obtain ⟨_, hbase_min, hbase_pg, _, hbase_va⟩ := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
    have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
    have hmax_req_val : Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
    have hstr_old : g.stride = g.mapPages * 4096 - 16 := by
      unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
    have hslack_old : (g.mapPages * 4096) - (16 + 16 * off + oldReq + 4) < 4096 := by
      have hw_sl := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 hidx
      rw [hsl] at hw_sl; exact hw_sl.2.2.2.2.2 hsc63
    let oldLen := g.mapPages * 4096
    let newLen := Pure.mmapAllocPageBytes newReq (16 * off)
    let newPages := newLen / 4096
    have hnew_pg : newPages * 4096 = newLen :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Pure.mmapAllocPageBytes_mod_page newReq (16 * off)))
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by omega
    have hoff255 : off ≤ 255 := hsf.off_ok.1 hsc63
    have ⟨hle_len, _, _, _, hcost_diff, _⟩ :=
      Pure.realloc_mremap_budget_bounds (mapPages := g.mapPages) hle_grow hnew_max hnew_thr hoff255
        (by have := hsf.fit_stride; omega) (by omega)
    have hnew_le_slot : newLen ≤ vg.maxLargeVmaBytes :=
      Nat.le_trans (mmapAllocPageBytes_mono_off hoff255) hnew_slot
    have hsub_off : ptr - g.slotAddr 0 = BitVec.ofNat 64 (16 * off) := by
      rw [hptr, add_sub_cancel_left64]
    have hadd_4115 : BitVec.ofNat 64 newReq + 0x1013#64 + BitVec.ofNat 64 (16 * off) =
        BitVec.ofNat 64 (newReq + 4115 + 16 * off) := by
      simp only [← BitVec.ofNat_add]
    have hnewLen_bv : BitVec.ofNat 64 (newReq + 4115 + 16 * off) &&& 0xfffffffffffff000#64 =
        BitVec.ofNat 64 newLen := by
      rw [realloc_and_page_mask, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : newReq + 4115 + 16 * off < 2 ^ 64), page_align_4115]
    have holdLen_bv : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 oldLen :=
      realloc_packMetaFlags_and_hi52 hmp_lt52
    have hslot0_eq : g.slotAddr 0 = g.groupAddr + 16#64 := by unfold Pure.GroupDesc.slotAddr; simp
    have hoff16_eq : offset16 = off := by dsimp only [offset16]; simp
    have herase_slots : sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) = emp := by
      have hlen1 : g.slots.length = 1 := by rw [hsf.slots_len, hlast0]
      cases hs : g.slots with
      | nil => simp [hs] at hlen1
      | cons x xs =>
        cases xs with
        | nil => simp [Pure.eraseAt]
        | cons y ys => simp [hs] at hlen1
    have hendAll_eq : g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride) =
        g.slotEndAddr 0 := by unfold Pure.GroupDesc.slotEndAddr; rw [hlast0]
    have htail_eq : groupTailSepAt vg g =
        (ptsTo (g.slotEndAddr 0) .full [0#8] ∗
          ptsToUninit (g.slotEndAddr 0 + 1#64) 3 ∗
          anonRange g.groupAddr oldLen ∗
          vmaTokenAt vg g.groupAddr oldLen) := by
      unfold groupTailSepAt
      simp only [hmp_pos, ↓reduceIte, hendAll_eq]
      have : oldLen - (13 + (g.lastIdx + 1) * g.stride) = 3 := by
        rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_old]; omega
      rw [this]
    have hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = g.slotEndAddr 0 := by
      have hfit0 := hsf.fit_stride
      unfold Pure.GroupDesc.slotEndAddr; rw [hptr, hslot0_eq]
      dsimp only [remSlack, g] at *
      simp only [Nat.zero_add, Nat.one_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    let prefLen := 16 + 16 * off + bs.length
    let sufLen := (oldReq - bs.length) + remSlack + 4
    have hlen_tot : prefLen + sufLen = oldLen := by
      have := hsf.fit_stride; dsimp only [prefLen, sufLen, remSlack]; rw [hstr_old]; omega
    have hbSuf_eq : g.groupAddr + BitVec.ofNat 64 prefLen = ptr + BitVec.ofNat 64 bs.length := by
      dsimp only [prefLen]; rw [hptr, hslot0_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsuf_assemble :
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          ptsTo (g.slotEndAddr 0) .full [0#8] ∗
          ptsToUninit (g.slotEndAddr 0 + 1#64) 3) =
        mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) := by
      unfold mmapOldSuffixAt
      have ha1 : (g.groupAddr + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 (oldReq - bs.length) =
          ptr + BitVec.ofNat 64 oldReq := by
        rw [hbSuf_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
          show bs.length + (oldReq - bs.length) = oldReq by omega]
      have ha2 : (g.groupAddr + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) =
          g.slotEndAddr 0 := by
        rw [show BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) =
            BitVec.ofNat 64 (oldReq - bs.length) + BitVec.ofNat 64 remSlack from BitVec.ofNat_add _ _,
          ← BitVec.add_assoc, ha1, hpEnd_add]
      rw [← hbSuf_eq, ha1, ha2]
    -- Bundle the unchanged heap tail once so all `sep_frame`s below stay tiny!
    let HeapCoreNoBudget : SepProp :=
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx
    let StaticGrp : SepProp :=
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      groupMetaOnlySep g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      HeapCoreNoBudget
    -- Pull `activeByte` out of `groupHdrOnlySep g` once for both branches
    refine Entails.trans (show _ ⊢ groupHdrOnlySep g ∗
        (ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt vg g ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
          StaticGrp) by dsimp only [StaticGrp, HeapCoreNoBudget]; sep_frame) ?_
    refine Entails.trans (by unfold groupHdrOnlySep; exact groupHdr_pull_activeByte g.groupAddr g.metaAddr g.activeIdx _) ?_
    refine sepExists_elim fun activeByte => pure_sepConj_elim_left fun hact_byte => ?_
    -- Assemble `mmapPrefixAt` + `mmapOldSuffixAt` once
    have hpack_io :
        (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
          ptsToUninit (g.groupAddr + 9#64) 3 ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt vg g ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
          StaticGrp) =
        (mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
          mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
          anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
          StaticGrp) := by
      rw [herase_slots, htail_eq, ← hsuf_assemble]
      unfold mmapPrefixAt
      rw [← hslot0_eq, ← hptr, hoff16_eq]
      exact Entails.antisymm (by sep_frame) (by sep_frame)
    rw [hpack_io]
    -- Step `blk 47`
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    by_cases heq_len : oldLen = newLen
    · -- Same-page branch (`oldLen = newLen`): `blk 47 -> blk 48 -> blk 49`
      refine realloc_wpTerm_condBr_false
        (by v4_cond; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv, heq_len]; exact bne_self_eq_false _)
        (by v4_args_norm; rw [hsub_off, hadd_4115, hnewLen_bv]) ?_
      have hnp_eq_mp : newPages = g.mapPages := by dsimp only [oldLen] at heq_len; omega
      have hgrp_ne_neg1 : g.groupAddr ≠ -1#64 := by
        intro hneg
        have htn := congrArg BitVec.toNat hneg
        have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        rw [this] at htn; omega
      wp_erased_enter_l2
      v4_pures; apply ErasedSteps.wpOps_nil_erased
      refine realloc_wpTerm_condBr_false
        (by v4_cond; rw [add1_eq_zero_iff_neg1, beq_false_of_ne hgrp_ne_neg1])
        (by v4_args_norm; rw [← hnew_pg]) ?_
      have hcap_same : 4096 * st.metaAreas.length +
          ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) +
          physAvail + physExtra ≤ maxHeapPhysInit vg := by
        rw [hnp_eq_mp, Nat.add_sub_cancel]; exact hcap
      have hR_same : R (Pure.mremapResizeState st gPos g.groupAddr newPages allocId newReq off)
          physAvail physExtra slotsAvail slotsExtra := by
        have hmp_le : g.mapPages ≤ newPages := by rw [hnp_eq_mp]; exact Nat.le_refl _
        have h1 := hR_mremap hidx g.groupAddr newPages hsl hsc63 hmp_le hnew_pg hnew_thr
          hbase_min hbase_pg (by rw [hnp_eq_mp]; exact hbase_va)
        rw [show newPages * 4096 - g.mapPages * 4096 = 0 by rw [hnp_eq_mp, Nat.sub_self], Nat.sub_zero,
          show vmaTokenSlotCost vg (newPages * 4096) - vmaTokenSlotCost vg (g.mapPages * 4096) = 0 by
            rw [hnp_eq_mp, Nat.sub_self], Nat.sub_zero] at h1
        exact h1
      have hSufSame :
          mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ⊢
          |==> ptsToUninit ((g.groupAddr + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length)
            (newPages * 4096 - (16 + 16 * off + bs.length)) := by
        rw [← hsuf_assemble, hnp_eq_mp, show g.groupAddr + 16#64 + BitVec.ofNat 64 (16 * off) = ptr by
          rw [hptr, hslot0_eq]]
        have hlen_eq : (oldReq - bs.length) + (remSlack + (1 + 3)) =
            g.mapPages * 4096 - (16 + 16 * off + bs.length) := by
          have := hsf.fit_stride; dsimp only [remSlack]; rw [hstr_old]; omega
        exact mmapSame_collapse_uninit hlen_bs (by omega) (by omega) hlen_eq hpEnd_add
      refine Entails.trans ?_
        (step_mremap_commit_49_p_at (vg := vg) (newBase := g.groupAddr) (newPages := newPages)
          (physRem := physAvail) (slotsRem := slotsAvail) (slotsExtra := slotsExtra)
          (retiredIds := retiredIds) (info := info)
          hinv hgPos hidx hsl hsc63 hact_byte hnew_pg hbase_min hbase_pg
          (by rw [hnp_eq_mp]; exact hbase_va) hcap_same hR_mono hR_same
          (by have h := mremap_phys_rem_le hcost_diff hphys_avail
              dsimp only [oldLen, newLen] at heq_len
              rw [← heq_len, Nat.sub_self, Nat.sub_zero] at h; exact h)
          (by omega) hlen_bs hle_grow hnew_max hSufSame)
      rw [hnp_eq_mp]
      dsimp only [StaticGrp, HeapCoreNoBudget, oldLen]; unfold mremapHeapTail; sep_frame
    · -- `mremap` branch (`oldLen < newLen`): `blk 47 -> blk 53 -> blk 48 -> (blk 34 | blk 49)`
      have hold_lt_new : oldLen < newLen := Nat.lt_of_le_of_ne hle_len heq_len
      have hne_bv : (BitVec.ofNat 64 oldLen != BitVec.ofNat 64 newLen) = true := by
        rw [bne_iff_ne]; intro hb
        have htn := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)] at htn
        exact heq_len htn
      refine realloc_wpTerm_condBr_true
        (by v4_cond; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv]; exact hne_bv)
        (by v4_args_norm; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv]) ?_
      let dPhys := newLen - oldLen
      let slotDelta := vmaTokenSlotCost vg newLen - vmaTokenSlotCost vg oldLen
      have hsc_new_le10 : vmaTokenSlotCost vg newLen ≤ 10 := vmaTokenSlotCost_le_ten vg newLen
      have hsc_old_ge2 : 2 ≤ vmaTokenSlotCost vg oldLen := vmaTokenSlotCost_ge_two vg oldLen
      have hcost_rs_ge16 : 16 ≤ Pure.reallocSlotsCost newReq := by
        unfold Pure.reallocSlotsCost Pure.mallocSlotsCost; split <;> omega
      have hdelta_le8 : slotDelta ≤ 8 := by dsimp only [slotDelta]; omega
      have hdPhys_le : dPhys ≤ physAvail := by omega
      have hdelta_le_sa : slotDelta ≤ slotsAvail := by omega
      let kRem := (slotsAvail - slotDelta) + slotsExtra
      have hk_add_delta : kRem + slotDelta = slotsAvail + slotsExtra := by dsimp only [kRem]; omega
      have hres_le_mr : vg.largeMmapReserve newLen ≤ kRem + slotDelta := by
        rw [hk_add_delta]
        exact largeMmapReserve_le_of_guard (by omega)
          (largeVaReserveGuardAt_mono hva_guard (mmapAllocPageBytes_mono_off hoff255) (Nat.le_refl _))
      have hphys_split : physMem (physAvail + physExtra) =
          (physMem dPhys ∗ physMem ((physAvail - dPhys) + physExtra)) := by
        rw [← physMem_add, show dPhys + ((physAvail - dPhys) + physExtra) = physAvail + physExtra by omega]
      have hva_eq_mr : vaSlotsAt vg (slotsAvail + slotsExtra) = vaSlotsAt vg (kRem + slotDelta) := by
        rw [hk_add_delta]
      have hold_tn : (BitVec.ofNat 64 oldLen).toNat = oldLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnew_tn : (BitVec.ofNat 64 newLen).toNat = newLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hold_pg_eq : Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat = oldLen := by
        rw [hold_tn]; exact pageAlignUp_mul_4096 g.mapPages
      have hnew_pg_eq : Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat = newLen := by
        rw [hnew_tn, ← hnew_pg]; exact pageAlignUp_mul_4096 newPages
      -- Step `blk 53`: call `__mremap(g.groupAddr, oldLen, newLen, 1)`
      wp_erased_enter_l2
      v4_pures
      let mrSpec := v4SpecOfAbiSpec1 ccMremap cc4_1
        (mremapMmapPrefixSpecAt vg g.metaAddr activeByte remSlack off (oldReq - bs.length) kRem bs)
      refine Entails.trans (Q := mrSpec.pre _ ∗ (StaticGrp ∗ physMem ((physAvail - dPhys) + physExtra))) ?_
        (wpOps_cons_call_1_erased (spec := mrSpec)
          (QPost := fun newBase =>
            ErrnoOwn ∗
            ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
                newBase.toNat % PAGE_SIZE = 0 ∧ newBase.toNat + newLen ≤ USER_VA_LIMIT⌝ ∗
              mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
              ptsToUninit (newBase + BitVec.ofNat 64 prefLen) (newLen - prefLen) ∗
              anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗ vaSlotsAt vg kRem) ∨ₛ
             (⌜newBase = -1#64⌝ ∗
              mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
              mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
              anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗
              physMem dPhys ∗ vaSlotsAt vg (kRem + slotDelta))))
          (hCallMremap g.metaAddr activeByte remSlack off (oldReq - bs.length) kRem) ?_ ?_ ?_)
      · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4, BitVec.zero_or]
        have hPreEq : mrSpec.pre
            [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 oldLen),
             .int .w64 (BitVec.ofNat 64 newLen), .int .w64 1#64] =
            (⌜g.groupAddr.toNat % PAGE_SIZE = 0 ∧
              0 < (BitVec.ofNat 64 oldLen).toNat ∧ 0 < (BitVec.ofNat 64 newLen).toNat ∧
              Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ≤
                Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ∧
              Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ≤ vg.maxLargeVmaBytes ∧
              2 ≤ kRem + (vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) -
                vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat)) ∧
              vg.largeMmapReserve (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ≤
                kRem + (vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) -
                  vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat)) ∧
              g.groupAddr.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ≤ USER_VA_LIMIT ∧
              prefLen + ((oldReq - bs.length) + remSlack + 4) =
                Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ∧
              (1#64 : BitVec 64).truncate 32 = 1#32⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
            mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
            anonRange g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            vmaTokenAt vg g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            physMem (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat -
              Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            vaSlotsAt vg (kRem + (vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) -
              vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat))) ∗
            ErrnoOwn) := rfl
        rw [hPreEq, hold_pg_eq, hnew_pg_eq, hold_tn, hnew_tn, hphys_split, hva_eq_mr]
        have hp_mr : g.groupAddr.toNat % PAGE_SIZE = 0 ∧ 0 < oldLen ∧ 0 < newLen ∧
            oldLen ≤ newLen ∧ newLen ≤ vg.maxLargeVmaBytes ∧
            2 ≤ kRem + slotDelta ∧ vg.largeMmapReserve newLen ≤ kRem + slotDelta ∧
            g.groupAddr.toNat + oldLen ≤ USER_VA_LIMIT ∧
            prefLen + ((oldReq - bs.length) + remSlack + 4) = oldLen ∧
            (1#64 : BitVec 64).truncate 32 = 1#32 :=
          ⟨hbase_pg, by omega, by omega, hle_len, hnew_le_slot, by omega, hres_le_mr, hbase_va,
           hlen_tot, rfl⟩
        dsimp only [dPhys, slotDelta]; sep_frame
      · intro newBase
        simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4, BitVec.zero_or]
        dsimp only [mrSpec, v4SpecOfAbiSpec1]
        refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
        have hrv : newBase = rv := by injection hEq with h1; injection h1
        subst hrv
        have hPostEq :
            (mremapMmapPrefixSpecAt vg g.metaAddr activeByte remSlack off (oldReq - bs.length) kRem bs).post
              (writeCallConvLocs {} cc4_1.argLocs
                [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 oldLen),
                 .int .w64 (BitVec.ofNat 64 newLen), .int .w64 1#64])
              (writeCallConvLocs {} [.x 0] [.int .w64 newBase]) =
            (ErrnoOwn ∗
              ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
                  newBase.toNat % PAGE_SIZE = 0 ∧
                  newBase.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ≤ USER_VA_LIMIT⌝ ∗
                mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
                ptsToUninit (newBase + BitVec.ofNat 64 prefLen)
                  (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat - prefLen) ∗
                anonRange newBase (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ∗
                vmaTokenAt vg newBase (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ∗
                vaSlotsAt vg kRem) ∨ₛ
               (⌜newBase = -1#64⌝ ∗
                mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
                mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
                anonRange g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                vmaTokenAt vg g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                physMem (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat -
                  Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                vaSlotsAt vg (kRem + (vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) -
                  vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat)))))) := rfl
        rw [hPostEq, hold_pg_eq, hnew_pg_eq]; exact Entails.rfl
      · intro rets hne
        dsimp only [mrSpec, v4SpecOfAbiSpec1]
        exact sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => False.elim (hne rv hEq)
      intro newBase
      apply ErasedSteps.wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args) ?_
      refine Entails.trans (show _ ⊢
          ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
              newBase.toNat % PAGE_SIZE = 0 ∧ newBase.toNat + newLen ≤ USER_VA_LIMIT⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
            ptsToUninit (newBase + BitVec.ofNat 64 prefLen) (newLen - prefLen) ∗
            anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗ vaSlotsAt vg kRem) ∨ₛ
           (⌜newBase = -1#64⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
            mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
            anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗
            physMem dPhys ∗ vaSlotsAt vg (kRem + slotDelta))) ∗
          (ErrnoOwn ∗ StaticGrp ∗ physMem ((physAvail - dPhys) + physExtra)) by sep_frame) ?_
      rw [sepOr_sepConj_left]
      refine sepOr_elim ?_ ?_
      · -- `mremap` SUCCESS (`newBase ≠ -1#64`): `blk 48 -> blk 49`
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hne1, hnb_min, hnb_pg, hnb_va⟩ => ?_
        wp_erased_enter_l2
        v4_pures; apply ErasedSteps.wpOps_nil_erased
        refine realloc_wpTerm_condBr_false
          (by v4_cond; rw [add1_eq_zero_iff_neg1, beq_false_of_ne hne1])
          (by v4_args_norm; rw [← hnew_pg]) ?_
        have hcap_mr : 4096 * st.metaAreas.length +
            ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) +
            (physAvail - dPhys) + physExtra ≤ maxHeapPhysInit vg := by
          have hg_phys : g.physBytes = oldLen := rfl
          have hg_le_sum : oldLen ≤ (st.groups.map Pure.GroupDesc.physBytes).sum := by
            rw [← hg_phys]; exact nat_le_sum_of_mem (List.mem_map_of_mem hg_mem)
          rw [hnew_pg]; exact mremap_cap_le hcap hg_le_sum hle_len hdPhys_le
        have hR_mr : R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
            (physAvail - dPhys) physExtra (slotsAvail - slotDelta) slotsExtra := by
          have hmp_le_np : g.mapPages ≤ newPages := by
            have := Nat.le_trans hle_len (Nat.le_of_eq hnew_pg.symm); omega
          have hd_eq : dPhys = newPages * 4096 - g.mapPages * 4096 := by
            dsimp only [dPhys, oldLen]; rw [hnew_pg]
          have hsd_eq : slotDelta = vmaTokenSlotCost vg (newPages * 4096) -
              vmaTokenSlotCost vg (g.mapPages * 4096) := by
            dsimp only [slotDelta, oldLen]; rw [hnew_pg]
          rw [hd_eq, hsd_eq]
          exact hR_mremap hidx newBase newPages hsl hsc63 hmp_le_np hnew_pg hnew_thr
            hnb_min hnb_pg (by rw [hnew_pg]; exact hnb_va)
        have hnewPtr_bs : newBase + BitVec.ofNat 64 prefLen =
            (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length := by
          dsimp only [prefLen]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hSufMr :
            ptsToUninit (newBase + BitVec.ofNat 64 prefLen) (newLen - prefLen) ⊢
            |==> ptsToUninit ((newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length)
              (newPages * 4096 - (16 + 16 * off + bs.length)) := by
          rw [hnewPtr_bs, hnew_pg]; exact bupd_intro _
        refine Entails.trans ?_
          (step_mremap_commit_49_p_at (vg := vg) (newBase := newBase) (newPages := newPages)
            (physRem := physAvail - dPhys) (slotsRem := slotsAvail - slotDelta)
            (slotsExtra := slotsExtra) (retiredIds := retiredIds) (info := info)
            hinv hgPos hidx hsl hsc63 hact_byte hnew_pg hnb_min hnb_pg
            (by rw [hnew_pg]; exact hnb_va) hcap_mr hR_mono hR_mr
            (mremap_phys_rem_le hcost_diff hphys_avail) (by omega)
            hlen_bs hle_grow hnew_max hSufMr)
        rw [hnew_pg]
        dsimp only [StaticGrp, HeapCoreNoBudget, kRem]; unfold mremapHeapTail; sep_frame
      · -- `mremap` `MAP_FAILED` (`newBase = -1#64`): `blk 48 -> blk 34` fallback
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hneg1 => ?_
        wp_erased_enter_l2
        v4_pures; apply ErasedSteps.wpOps_nil_erased
        refine realloc_wpTerm_condBr_true
          (by v4_cond; rw [hneg1, neg1_add1_eq_zero]; rfl)
          (by v4_args) ?_
        refine Entails.trans ?_ hfb34
        have hhdr_in :
            (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
              ptsToUninit (g.groupAddr + 9#64) 3) ⊢ groupHdrOnlySep g := by
          unfold groupHdrOnlySep
          refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
          exact Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
            (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
              ptsTo (g.groupAddr + 8#64) .full [ab]) activeByte)
        refine Entails.trans (show _ ⊢
            (mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
              mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
              anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗
              ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
              StaticGrp) by rw [hphys_split, hva_eq_mr]; sep_frame) ?_
        rw [← hpack_io]
        refine Entails.trans (show _ ⊢
            (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
              ptsToUninit (g.groupAddr + 9#64) 3) ∗
            (ptsTo ptr .full bs ∗
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack offset16) ∗
              activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
              activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
              sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt vg g ∗
              ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
              StaticGrp) by sep_frame) ?_
        refine Entails.trans (sepConj_mono_left _ hhdr_in) ?_
        dsimp only [StaticGrp, HeapCoreNoBudget]; sep_frame
  · -- Not `MMAP_SC` or `newReq ≤ 131051`: `blk 45 -> blk 34` fallback
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [select_bool_reduce, select_bool_reduce, realloc_val_asBool_bool, realloc_val_asBool_bool, realloc_val_asBool_bool,
            eval_mremap_blk45_cond hnew_max hsf.sc_cases, decide_eq_false hmmap])
      (by v4_args) ?_
    exact hfb34

end VerifiedLibraries.Mallocng
