/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.ReallocEntry
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64ErasedSteps

/-!
# `__libc_realloc` V4 IB Slack, Canary Verification, & `size_to_class` (`ReallocInPlaceA`)

Verifies `libc_realloc_l2` across:
1. `blk 21 .. blk 28` (`+0x158 .. +0x1cc`): IB slack decoding, canary checks (`[p + oldReq] == 0`,
   `[slotEnd] == 0`), and dispatch on `newReq ≤ min(maxReq, 131051)` (`blk 29` vs `blk 45`).
2. `blk 29 .. blk 33` (`+0x1d0 .. +0x25c`): `size_to_class(newReq)` via `.rodata` De Bruijn /
   `__malloc_size_classes` tables and `sc ≤ newSc + 1` dispatch (`blk 40` vs `blk 34`).
3. `mallocCtxSep_set_group` for in-place / `mremap` group updates.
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
open VerifiedLibraries.Mallocng.ReallocV4
open VerifiedLibraries.MuslRust

private theorem select_int_reduce (w : W) (c : Bool) (a b : BitVec w.bits) :
    (if (if (Val.bool c).asBool = true then Val.int w a else Val.int w b).ty = Ty.int w then
      if (Val.bool c).asBool = true then Val.int w a else Val.int w b
     else Val.default (Ty.int w)) = Val.int w (if c then a else b) := by
  cases c <;> simp [Val.asBool, Val.ty]

local macro "v4_pure1" : tactic =>
  `(tactic| (
    apply wpOps_pure_eval
    focus (
      simp (config := { failIfUnchanged := false }) only
        [evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred, evalOvfPred,
         envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
         List.getD_cons_zero, List.getD_cons_succ,
         val_asInt_self_v4, List.reverse, List.reverseAux]
      simp (config := { failIfUnchanged := false }) only
        [select_int_reduce, val_asInt_self_v4]
      rfl)))

local macro "v4_pures" : tactic => `(tactic| repeat v4_pure1)

local macro "v4_rev" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [List.reverse, List.reverseAux]; rfl))

local macro "v4_args" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only
      [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4]; try rfl))

local macro "v4_args_norm" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only
      [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4])

local macro "v4_cond" : tactic =>
  `(tactic| rw [envGet_zero_v4, realloc_val_asBool_bool])

/-! ## 1. Pure Helpers & `mallocCtxSep_set_group` -/

public theorem list_find_map_set_eq {α β : Type} (xs : List α) (i : Nat) (hi : i < xs.length)
    (x' : α) (p : α → Bool) (f : α → β)
    (hp : p x' = p (xs[i]'hi)) (hf : f x' = f (xs[i]'hi)) :
    ((xs.set i x').find? p).map f = (xs.find? p).map f := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero] at hp hf ⊢
      cases hpa : p a <;> simp [List.find?, hp, hpa, hf]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.set_cons_succ, List.getElem_cons_succ] at hp hf ⊢
      cases hpa : p a <;> simp [List.find?, hpa, ih j hj hp hf]

public theorem activeHeadMetaAddr_set_group (st : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st.groups.length) (g' : Pure.GroupDesc)
    (hgid : g'.groupId = (st.groups[gPos]'hgPos).groupId)
    (hmeta : g'.metaAddr = (st.groups[gPos]'hgPos).metaAddr) (sc : Nat) :
    activeHeadMetaAddr { st with groups := st.groups.set gPos g' } sc =
      activeHeadMetaAddr st sc := by
  unfold activeHeadMetaAddr
  dsimp only
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some gid =>
    dsimp only
    have hmap := list_find_map_set_eq st.groups gPos hgPos g'
      (fun g => g.groupId == gid) Pure.GroupDesc.metaAddr
      (by simp [hgid]) hmeta
    match h1 : (st.groups.set gPos g').find? (fun g => g.groupId == gid),
          h2 : st.groups.find? (fun g => g.groupId == gid) with
    | none, none => rw [h1, h2]
    | none, some _ => rw [h1, h2] at hmap; nomatch hmap
    | some _, none => rw [h1, h2] at hmap; nomatch hmap
    | some _, some _ => rw [h1, h2] at hmap ⊢; exact Option.some.inj hmap

public theorem mallocCtxSep_set_group (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (gPos : Nat) (hgPos : gPos < st.groups.length) (g' : Pure.GroupDesc)
    (hgid : g'.groupId = (st.groups[gPos]'hgPos).groupId)
    (hmeta : g'.metaAddr = (st.groups[gPos]'hgPos).metaAddr) :
    mallocCtxSep ctxAddr { st with groups := st.groups.set gPos g' } =
      mallocCtxSep ctxAddr st := by
  unfold mallocCtxSep
  have hhd : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr { st with groups := st.groups.set gPos g' } sc)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
        (activeHeadMetaAddr st sc)) := by
    funext sc; rw [activeHeadMetaAddr_set_group st gPos hgPos g' hgid hmeta sc]
  dsimp only; rw [hhd]

private theorem ibHdrByte_toNat_eq {idx remSlack : Nat} (hidx : idx < 32) :
    (Pure.ibHdrByte idx remSlack).toNat = idx + 32 * Pure.ibHdrTag5 remSlack := by
  have htag : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  unfold Pure.ibHdrByte
  rw [Nat.mod_eq_of_lt hidx]
  have hor : (idx ||| (Pure.ibHdrTag5 remSlack <<< 5)) = idx + 32 * Pure.ibHdrTag5 remSlack := by
    have : ∀ (a : Fin 32) (b : Fin 6), (a.val ||| (b.val <<< 5)) = a.val + 32 * b.val := by decide
    exact this ⟨idx, hidx⟩ ⟨Pure.ibHdrTag5 remSlack, by omega⟩
  rw [BitVec.toNat_ofNat, hor, Nat.mod_eq_of_lt (by omega)]

private theorem ibHdrByte_ubfx5_3 {idx remSlack : Nat} (hidx : idx < 32) :
    (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> ((5#64 : BitVec 64).toNat % W.w64.bits)) &&&
      7#64 = BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
  have htag : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  have htn := ibHdrByte_toNat_eq (remSlack := remSlack) hidx
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> 5) &&& 7#64).toNat = _
  dsimp only [BitVec.zeroExtend]
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (Pure.ibHdrByte idx remSlack).isLt (by decide : 2 ^ 8 < 2 ^ 64)),
    htn, Nat.shiftRight_eq_div_pow]
  change ((idx + 32 * Pure.ibHdrTag5 remSlack) / 32 &&& 7) = Pure.ibHdrTag5 remSlack % 2 ^ 64
  have hdiv : (idx + 32 * Pure.ibHdrTag5 remSlack) / 32 = Pure.ibHdrTag5 remSlack := by omega
  rw [hdiv, show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 8),
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 64)]

private theorem ibHdrByte_lsr5_32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) >>>
        ((5#32 : BitVec 32).toNat % W.w32.bits)) =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
  have htag : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  have htn := ibHdrByte_toNat_eq (remSlack := remSlack) hidx
  apply BitVec.eq_of_toNat_eq
  change (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) >>> 5)).toNat = _
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htn,
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 64)]; omega

private theorem activeSlotSuffix_ge5_split (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hge5 : 5 ≤ remSlack) :
    ∃ Mid : SepProp,
      activeSlotSuffixSep pEnd slotEnd remSlack =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
         ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗ Mid) := by
  have hsub4 : (slotEnd - 5#64) + 1#64 = slotEnd - 4#64 := sub5_add1_eq_sub4 slotEnd
  have hsplit5 : ∀ v : BitVec 32,
      ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) := by
    intro v
    have ha := ptsTo_append (addr := slotEnd - 5#64) (dq := .full) (bs1 := [0#8]) (bs2 := leBytes32 v) (by simp)
    dsimp only [ptsToU8, ptsToU32]; rw [ha]; dsimp only [List.length]; rw [hsub4]
  unfold activeSlotSuffixSep
  simp only [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : remSlack == 5
  · have hr := beq_iff_eq.mp h5; subst hr
    simp only [beq_self_eq_true, ↓reduceIte]; rw [hsplit5]; exact ⟨emp, by simp⟩
  · simp only [h5, Bool.false_eq_true, ↓reduceIte]; rw [hsplit5]
    exact ⟨ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6),
      Entails.antisymm (by sep_frame) (by sep_frame)⟩

private theorem activeSlotSuffix_pEnd_canary (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hpos : 1 ≤ remSlack) (hadd : pEnd + BitVec.ofNat 64 remSlack = slotEnd) :
    ∃ Mid : SepProp,
      activeSlotSuffixSep pEnd slotEnd remSlack = (ptsToU8 pEnd .full 0#8 ∗ Mid) := by
  unfold activeSlotSuffixSep
  simp only [beq_false_of_ne (by omega : remSlack ≠ 0), Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : remSlack ≤ 4
  · simp only [h4, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h4, ↓reduceIte]
    by_cases h5 : remSlack == 5
    · have hr := beq_iff_eq.mp h5; subst hr
      simp only [beq_self_eq_true, ↓reduceIte]
      have hp5 : slotEnd - 5#64 = pEnd := by rw [← hadd, BitVec.add_sub_cancel]
      have ha := ptsTo_append (addr := slotEnd - 5#64) (dq := .full) (bs1 := [0#8])
        (bs2 := leBytes32 (BitVec.ofNat 32 5)) (by simp)
      rw [ha, hp5]; exact ⟨_, rfl⟩
    · simp only [h5, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩

private theorem add_neg4_64 (p : BitVec 64) : p + 0xfffffffffffffffc#64 = p - 4#64 := by bv_omega
private theorem add_neg5_64 (p : BitVec 64) : p + 0xfffffffffffffffb#64 = p - 5#64 := by bv_omega

private theorem zext32_zero8_ne_false : (BitVec.zeroExtend W.w32.bits 0#8 != 0#32) = false := by
  have h : BitVec.zeroExtend W.w32.bits 0#8 = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  rw [h, bne_self_eq_false]

private theorem zext64_zero8_eq : BitVec.zeroExtend W.w64.bits 0#8 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]

private theorem hins_131051 :
    bvInsertBits 16 16 0x000000000000ffeb#64 0x0000000000000001#64 = 131051#64 := by
  unfold bvInsertBits
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  revert hi; decide +revert

private theorem hins_debruijn32 :
    bvInsertBits 16 16 0x0000e629#32 0x0000076b#32 = 0x076be629#32 := by
  unfold bvInsertBits
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  revert hi; decide +revert

private theorem adrp_add_cancel64 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := by
    change (a.toNat &&& (2 ^ 12 - 1)) = a.toNat % 4096
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [realloc_and_page_mask a]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hlo,
    Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat / 4096 * 4096 < 2 ^ 64)]
  have hdiv : a.toNat / 4096 * 4096 + a.toNat % 4096 = a.toNat := by omega
  rw [hdiv, Nat.mod_eq_of_lt a.isLt]

private theorem zext32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem zext16_toNat64 (u : BitVec 16) :
    BitVec.zeroExtend W.w64.bits u = BitVec.ofNat 64 u.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend,
    Nat.mod_eq_of_lt (Nat.lt_trans u.isLt (by decide : 2 ^ 16 < 2 ^ 64))]

private theorem trunc32_ofNat64 (n : Nat) :
    BitVec.truncate W.w32.bits (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  change BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

private theorem bv32_toNat_mod32 {k : Nat} (hk : k < 32) :
    (BitVec.ofNat 32 k).toNat % W.w32.bits = k := by
  change (BitVec.ofNat 32 k).toNat % 32 = k
  simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk]

private theorem bv64_toNat_mod64 {k : Nat} (hk : k < 64) :
    (BitVec.ofNat 64 k).toNat % W.w64.bits = k := by
  change (BitVec.ofNat 64 k).toNat % 64 = k
  simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

private theorem sxtw32_lsl1_v4 {k : Nat} (hk : k < 48) :
    BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 k)) <<<
      ((1#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (2 * k) := by
  rw [bv64_toNat_mod64 (by omega : 1 < 64)]
  exact realloc_sxtw32_lsl1_ofNat hk

/-! ## 2. IB Slack Decoding & Canary Verification (`blk 21 .. blk 28`) -/

private theorem step_slack_21_to_25 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {gAddr flags ptr metaAddr slotAddr slotEnd pEnd : BitVec 64}
    {stride idx sc newReq remSlack : Nat} {F : SepProp}
    (hidx_lt32 : idx < 32) (hstr_ge4 : 4 ≤ stride) (hstr_lt64 : stride < 2 ^ 64)
    (hrem_lt32 : remSlack < 2 ^ 32)
    (hslotAddr : slotAddr = gAddr + 16#64 + BitVec.ofNat 64 idx * BitVec.ofNat 64 stride)
    (hslotEnd : slotEnd = slotAddr + BitVec.ofNat 64 (stride - 4))
    (hcont25 :
      (activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 25
        [.int .w64 gAddr,
         .int .w64 flags,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 slotAddr,
         .int .w64 (BitVec.ofNat 64 remSlack),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 metaAddr,
         .int .w64 slotEnd,
         .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 (stride - 4))]) :
    (activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 21
      [.int .w64 gAddr,
       .int .w64 flags,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 stride),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 metaAddr,
       .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)] := by
  have hidx_and : BitVec.ofNat 64 idx &&& 0xff#64 = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 idx).toNat &&& (2 ^ 8 - 1) = (BitVec.ofNat 64 idx).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 256)]
  have hstr4 : BitVec.ofNat 64 stride - 4#64 = BitVec.ofNat 64 (stride - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [Nat.mod_eq_of_lt hstr_lt64]; omega))]
    simp [Nat.mod_eq_of_lt hstr_lt64, Nat.mod_eq_of_lt (by omega : stride - 4 < 2 ^ 64)]
  have htn_ib := ibHdrByte_toNat_eq (remSlack := remSlack) hidx_lt32
  have htr_ib : (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack))).toNat =
      idx + 32 * Pure.ibHdrTag5 remSlack := by
    change (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack))).toNat = _
    have hlt8 := (Pure.ibHdrByte idx remSlack).isLt
    simp [BitVec.truncate, BitVec.zeroExtend, htn_ib]
    omega
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hle4 : remSlack ≤ 4
  · have htag_eq : Pure.ibHdrTag5 remSlack = remSlack := by
      unfold Pure.ibHdrTag5; by_cases h0 : remSlack == 0
      · have := beq_iff_eq.mp h0; subst this; simp
      · simp [h0, hle4]
    have hule : BitVec.ule
        (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)))
        0x9f#32 = true := by
      rw [BitVec.ule, decide_eq_true_iff, htr_ib, htag_eq]
      change idx + 32 * remSlack ≤ 159; omega
    refine realloc_wpTerm_condBr_true (by v4_cond; exact hule)
      (by v4_args_norm
          rw [hidx_and, hstr4, ibHdrByte_ubfx5_3 hidx_lt32, htag_eq, ← hslotAddr, ← hslotEnd])
      hcont25
  · have hge5 : 5 ≤ remSlack := by omega
    have htag5 : Pure.ibHdrTag5 remSlack = 5 := by
      unfold Pure.ibHdrTag5
      simp [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega]
    have hule : BitVec.ule
        (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)))
        0x9f#32 = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, htr_ib, htag5]
      change ¬(idx + 32 * 5 ≤ 159); omega
    refine realloc_wpTerm_condBr_false (by v4_cond; exact hule)
      (by v4_args_norm
          rw [hidx_and, hstr4, ibHdrByte_lsr5_32 hidx_lt32, htag5, ← hslotAddr, ← hslotEnd]) ?_
    -- `blk 22 -> blk 23` (`tag5 == 5`)
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [trunc32_ofNat64 5]; exact bne_self_eq_false 5#32)
      (by v4_args) ?_
    -- Split `activeSlotSuffixSep` for `[slotEnd - 4]` (w32) and `[slotEnd - 5]` (w8)
    obtain ⟨Mid, hmid⟩ := activeSlotSuffix_ge5_split pEnd slotEnd hge5
    rw [hmid]
    -- `blk 23 -> blk 24` (`[slotEnd - 4] = remSlack > 4`)
    wp_erased_enter_l2
    v4_pures
    refine wpOps_load_w32_keep (addr := slotEnd - 4#64) (dq := .full) (v := BitVec.ofNat 32 remSlack)
      (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg4_64 slotEnd)
      (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hule4 : BitVec.ule (BitVec.ofNat 64 remSlack) 4#64 = false := by
      rw [BitVec.ule, decide_eq_false_iff_not]
      change ¬((BitVec.ofNat 64 remSlack).toNat ≤ 4)
      simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [zext32_ofNat64 hrem_lt32]; exact hule4)
      (by v4_args_norm; rw [zext32_ofNat64 hrem_lt32]) ?_
    -- `blk 24 -> blk 25` (`[slotEnd - 5] == 0`)
    wp_erased_enter_l2
    v4_pures
    refine wpOps_load_w8_keep (addr := slotEnd - 5#64) (dq := .full) (v := 0#8)
      (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg5_64 slotEnd)
      (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    refine realloc_wpTerm_condBr_false (by v4_cond; exact zext32_zero8_ne_false)
      (by v4_args) ?_
    rw [← hmid]; exact hcont25

private theorem step_slack_25_to_28 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {gAddr flags ptr metaAddr slotAddr slotEnd pEnd : BitVec 64}
    {stride idx sc oldReq newReq remSlack maxReq : Nat} {CanRest F : SepProp}
    (hmax_eq : maxReq = oldReq + remSlack)
    (hmax_lt64 : maxReq < 2 ^ 64) (hnew_lt64 : newReq < 2 ^ 64)
    (hslotEnd_eq : slotEnd = slotAddr + BitVec.ofNat 64 (stride - 4))
    (hpEnd_add : pEnd + BitVec.ofNat 64 remSlack = slotEnd)
    (hsub_max : slotEnd - ptr = BitVec.ofNat 64 maxReq)
    (hcont29 :
      newReq ≤ maxReq → newReq ≤ 131051 →
      (activeSlotSuffixSep pEnd slotEnd remSlack ∗ ptsTo slotEnd .full [0#8] ∗ CanRest ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 29
        [.int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 maxReq),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 slotEnd,
         .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 pEnd])
    (hcont45 :
      (maxReq < newReq ∨ 131051 < newReq) →
      (activeSlotSuffixSep pEnd slotEnd remSlack ∗ ptsTo slotEnd .full [0#8] ∗ CanRest ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 45
        [.int .w64 gAddr,
         .int .w64 flags,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 slotAddr,
         .int .w64 131051#64,
         .int .w64 metaAddr,
         .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64),
         .int .w64 pEnd,
         .int .w64 0#64]) :
    (activeSlotSuffixSep pEnd slotEnd remSlack ∗ ptsTo slotEnd .full [0#8] ∗ CanRest ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 25
      [.int .w64 gAddr,
       .int .w64 flags,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 slotAddr,
       .int .w64 (BitVec.ofNat 64 remSlack),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 metaAddr,
       .int .w64 slotEnd,
       .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 (stride - 4))] := by
  have hult_rem : (BitVec.ofNat 64 maxReq).ult (BitVec.ofNat 64 remSlack) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not]
    simp [Nat.mod_eq_of_lt hmax_lt64, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega
  have hsub_pEnd : slotEnd - BitVec.ofNat 64 remSlack = pEnd := by
    rw [← hpEnd_add, BitVec.add_sub_cancel]
  -- `blk 25 -> blk 26`
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false
    (by v4_cond; rw [hsub_max]; exact hult_rem)
    (by v4_args_norm; rw [hsub_max]) ?_
  -- `blk 26 -> blk 27` (`[pEnd] == 0`)
  wp_erased_enter_l2
  v4_pures
  have hhas_pEnd :
      (activeSlotSuffixSep pEnd slotEnd remSlack ∗ ptsTo slotEnd .full [0#8] ∗ CanRest ∗ F) ⊢
      ptsToU8 pEnd .full 0#8 ∗
        (ptsToU8 pEnd .full 0#8 -∗
          (activeSlotSuffixSep pEnd slotEnd remSlack ∗ ptsTo slotEnd .full [0#8] ∗ CanRest ∗ F)) := by
    by_cases hr0 : remSlack = 0
    · have hp_eq : pEnd = slotEnd := by rw [← hpEnd_add, hr0]; simp
      rw [hp_eq]; dsimp only [ptsToU8]; sep_frame; exact sepImp_intro (by sep_frame)
    · obtain ⟨Mid, hmid⟩ := activeSlotSuffix_pEnd_canary pEnd slotEnd (by omega) hpEnd_add
      rw [hmid]; sep_frame; exact sepImp_intro (by sep_frame)
  refine wpOps_load_w8_keep (addr := pEnd) (dq := .full) (v := 0#8)
    (by rw [envGet_zero_v4, val_as64_int64]; exact hsub_pEnd) hhas_pEnd ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false (by v4_cond; exact zext32_zero8_ne_false)
    (by v4_args_norm; rw [hsub_pEnd]) ?_
  -- `blk 27 -> blk 28` (`[slotEnd] == 0`)
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w8_keep (addr := slotEnd) (dq := .full) (v := 0#8)
    (by rw [envGet_zero_v4, val_as64_int64]; exact hslotEnd_eq.symm)
    (by dsimp only [ptsToU8]; sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false (by v4_cond; exact zext32_zero8_ne_false)
    (by v4_args_norm; rw [zext64_zero8_eq]) ?_
  -- `blk 28 -> (blk 45 | blk 29)`
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  have hsel_eq :
      (if BitVec.ule (BitVec.ofNat 64 maxReq) 131051#64 then
        BitVec.ofNat 64 maxReq else 131051#64) = BitVec.ofNat 64 (min maxReq 131051) := by
    by_cases hm : maxReq ≤ 131051
    · have ht : BitVec.ule (BitVec.ofNat 64 maxReq) 131051#64 = true := by
        rw [BitVec.ule, decide_eq_true_iff]
        change (BitVec.ofNat 64 maxReq).toNat ≤ 131051
        simp [Nat.mod_eq_of_lt hmax_lt64]; omega
      rw [ht]; simp [Nat.min_eq_left hm]
    · have hf : BitVec.ule (BitVec.ofNat 64 maxReq) 131051#64 = false := by
        rw [BitVec.ule, decide_eq_false_iff_not]
        change ¬((BitVec.ofNat 64 maxReq).toNat ≤ 131051)
        simp [Nat.mod_eq_of_lt hmax_lt64]; omega
      rw [hf]; simp [Nat.min_eq_right (by omega : 131051 ≤ maxReq)]
  by_cases hfit : newReq ≤ maxReq ∧ newReq ≤ 131051
  · have hugt_f : (BitVec.ofNat 64 (min maxReq 131051)).ult (BitVec.ofNat 64 newReq) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]
      simp [Nat.mod_eq_of_lt (by omega : min maxReq 131051 < 2 ^ 64),
        Nat.mod_eq_of_lt hnew_lt64]; omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hins_131051, select_int_reduce, val_asInt_self_v4, hsel_eq]; exact hugt_f)
      (by v4_args) (hcont29 hfit.1 hfit.2)
  · have hor : maxReq < newReq ∨ 131051 < newReq := by omega
    have hugt_t : (BitVec.ofNat 64 (min maxReq 131051)).ult (BitVec.ofNat 64 newReq) = true := by
      rw [BitVec.ult, decide_eq_true_iff]
      simp [Nat.mod_eq_of_lt (by omega : min maxReq 131051 < 2 ^ 64),
        Nat.mod_eq_of_lt hnew_lt64]; omega
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hins_131051, select_int_reduce, val_asInt_self_v4, hsel_eq]; exact hugt_t)
      (by v4_args_norm; rw [hins_131051]) (hcont45 hor)

/-- V4 stepper for `libc_realloc_l2` `blk 21 .. blk 28`: decodes `remSlack`, checks both canaries
    (`[ptr + oldReq] == 0` and `[slotEnd] == 0`), and dispatches to `blk 29` (`newReq ≤ min(maxReq, 131051)`)
    or `blk 45` (`maxReq < newReq ∨ 131051 < newReq`). -/
public theorem wp_realloc_slack_21_to_28_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat} {ptr : BitVec 64}
    {F : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hnewReq_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont29 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let maxReq := (g.stride - 4) - 16 * off
      newReq ≤ maxReq → newReq ≤ 131051 →
      (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 29
        [.int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 maxReq),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (g.slotEndAddr idx),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (ptr + BitVec.ofNat 64 oldReq)])
    (hcont45 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let maxReq := (g.stride - 4) - 16 * off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (maxReq < newReq ∨ 131051 < newReq) →
      (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 45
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
         .int .w64 0#64]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 21
      [.int .w64 g.groupAddr,
       .int .w64 flags,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 g.stride),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)] := by
  intro g remSlack flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hrem_lt : remSlack < 2 ^ 31 := hsf.remSlack_lt_2p31 (hinv.stride_lt_2pow31 g hg_mem)
  let maxReq := (g.stride - 4) - 16 * off
  have hfit := hsf.fit_stride
  have hmax_eq : maxReq = oldReq + remSlack := by omega
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmax_req_val : Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
  have hva_end := hsf.va_end_le
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  have hstr_ge4 : 4 ≤ g.stride := by have := hsf.stride_mod16; omega
  have hstr_lt64 : g.stride < 2 ^ 64 := by omega
  have hslotAddr : g.slotAddr idx =
      g.groupAddr + 16#64 + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride := by
    unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hslotEnd_eq : g.slotEndAddr idx = g.slotAddr idx + BitVec.ofNat 64 (g.stride - 4) := by
    unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = g.slotEndAddr idx := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, hslotEnd_eq]
    dsimp only [g, remSlack] at *; congr 2; omega
  have hsub_max : g.slotEndAddr idx - ptr = BitVec.ofNat 64 maxReq := by
    rw [← hpEnd_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← hmax_eq, add_sub_cancel_left64]
  refine step_slack_21_to_25 hidx_lt32 hstr_ge4 hstr_lt64 (by omega) hslotAddr hslotEnd_eq ?_
  obtain ⟨CanRest, hcan⟩ := slotEndCanary_extract (vg := vg) hinv hgPos hidx
  change (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
    (ptsTo (g.slotEndAddr idx) .full [0#8] ∗ CanRest) at hcan
  have hrew :
      (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) =
      (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        ptsTo (g.slotEndAddr idx) .full [0#8] ∗ CanRest ∗ F) := by
    have h1 :
        (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) =
        (ptsTo (g.slotEndAddr idx) .full [0#8] ∗ CanRest ∗ F) := by
      have hcf := congrArg (· ∗ F) hcan
      exact Entails.antisymm
        (Entails.trans (by sep_frame) (Entails.trans (Entails.of_eq hcf) (by sep_frame)))
        (Entails.trans (by sep_frame) (Entails.trans (Entails.of_eq hcf.symm) (by sep_frame)))
    rw [h1]
  rw [hrew]
  exact step_slack_25_to_28 hmax_eq (by omega) (by omega) hslotEnd_eq hpEnd_add hsub_max
    (fun h1 h2 => by rw [← hrew]; exact hcont29 h1 h2)
    (fun hor => by rw [← hrew]; exact hcont45 hor)

/-! ## 3. `size_to_class` Dispatch (`blk 29 .. blk 33`) -/

private theorem debruijn_smear_eq {q : Nat} {u32 s1 s2 s3 s4 : BitVec 32}
    (hu : u32 = BitVec.ofNat 32 (q + 1))
    (hs1 : s1 = (u32 >>> ((2#32 : BitVec 32).toNat % W.w32.bits)) |||
                (u32 >>> ((1#32 : BitVec 32).toNat % W.w32.bits)))
    (hs2 : s2 = s1 ||| (s1 >>> ((2#32 : BitVec 32).toNat % W.w32.bits)))
    (hs3 : s3 = s2 ||| (s2 >>> ((4#32 : BitVec 32).toNat % W.w32.bits)))
    (hs4 : s4 = s3 ||| (s3 >>> ((8#32 : BitVec 32).toNat % W.w32.bits))) :
    BitVec.zeroExtend W.w64.bits
      ((((s4 + 1#32) &&& ~~~s4) * 0x076be629#32) >>> ((0x1b#32 : BitVec 32).toNat % W.w32.bits)) =
      BitVec.ofNat 64 (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1))) := by
  have hm1 : (1#32 : BitVec 32).toNat % W.w32.bits = 1 := bv32_toNat_mod32 (by omega)
  have hm2 : (2#32 : BitVec 32).toNat % W.w32.bits = 2 := bv32_toNat_mod32 (by omega)
  have hm4 : (4#32 : BitVec 32).toNat % W.w32.bits = 4 := bv32_toNat_mod32 (by omega)
  have hm8 : (8#32 : BitVec 32).toNat % W.w32.bits = 8 := bv32_toNat_mod32 (by omega)
  have hm27 : (0x1b#32 : BitVec 32).toNat % W.w32.bits = 27 := bv32_toNat_mod32 (by omega)
  have hs4_eq : s4 = Pure.sizeClassBitSmear (BitVec.ofNat 32 (q + 1)) := by
    rw [hs4, hs3, hs2, hs1, hu, hm1, hm2, hm4, hm8]; rfl
  have hp2 : (s4 + 1#32) &&& ~~~s4 = Pure.sizeClassBitSmearP2 (BitVec.ofNat 32 (q + 1)) := by
    rw [hs4_eq]; rfl
  rw [hp2, hm27]
  have hv : (Pure.sizeClassBitSmearP2 (BitVec.ofNat 32 (q + 1)) * 0x076be629#32) >>> 27 =
      BitVec.ofNat 32 (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1))) := by
    apply BitVec.eq_of_toNat_eq
    unfold Pure.sizeClassDebruijnIdx
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (((Pure.sizeClassBitSmearP2 (BitVec.ofNat 32 (q + 1)) * 0x076be629#32) >>> 27).isLt)).symm
  rw [hv]
  exact zext32_ofNat64 (by
    unfold Pure.sizeClassDebruijnIdx
    exact ((Pure.sizeClassBitSmearP2 (BitVec.ofNat 32 (q + 1)) * 0x076be629#32) >>> 27).isLt)

set_option maxRecDepth 2048 in
private theorem step_sizeToClass_large_30_to_33 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp} {pl : LinkPlacement}
    {maxReqVal idxVal slotEndVal scVal ptrVal newReqVal oldEndVal : BitVec 64}
    {q debIdx k base cur : Nat} {bDeb : BitVec 8} {u1 uCur : BitVec 16} {F : SepProp}
    (hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id)
    (hq_hi : q < 8191)
    (hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = debIdx)
    (hk_eq : bDeb.toNat = k) (hk_lo : 3 ≤ k) (hk_hi : k ≤ 12)
    (hbase : base = (k - 1) * 4)
    (hcur : cur = if u1.toNat < q + 1 then base + 2 else base)
    (hcont33 :
      (ptsToU8 (pl.atomAddr debruijn32_5048Atom.id + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 33
        [.int .w64 newReqVal,
         .int .w64 ptrVal,
         .int .w64 (BitVec.ofNat 64 ((if uCur.toNat < q + 1 then cur + 1 else cur) + 1)),
         .int .w64 maxReqVal,
         .int .w64 idxVal,
         .int .w64 slotEndVal,
         .int .w64 scVal,
         .int .w64 oldEndVal]) :
    (ptsToU8 (pl.atomAddr debruijn32_5048Atom.id + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
      ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
      ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 30
      [.int .w64 (BitVec.ofNat 64 q),
       .int .w64 newReqVal,
       .int .w64 ptrVal,
       .int .w64 maxReqVal,
       .int .w64 idxVal,
       .int .w64 slotEndVal,
       .int .w64 scVal,
       .int .w64 oldEndVal] := by
  let uNeed := q + 1
  have hcur_lt : cur < 48 := by rw [hcur]; split <;> omega
  have hSymSc11 : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id := hSymSc
  have hSymDeb12 : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id := hSymDeb
  let debAddr := pl.atomAddr debruijn32_5048Atom.id
  let scAddr := pl.atomAddr malloc_size_classesAtom.id
  let scPage := scAddr &&& 0xfffffffffffff000#64
  -- Pre-name intermediate smear values to keep term size O(1)
  let u32 := BitVec.ofNat 32 uNeed
  let s1 := (u32 >>> ((2#32 : BitVec 32).toNat % W.w32.bits)) |||
            (u32 >>> ((1#32 : BitVec 32).toNat % W.w32.bits))
  let s2 := s1 ||| (s1 >>> ((2#32 : BitVec 32).toNat % W.w32.bits))
  let s3 := s2 ||| (s2 >>> ((4#32 : BitVec 32).toNat % W.w32.bits))
  let s4 := s3 ||| (s3 >>> ((8#32 : BitVec 32).toNat % W.w32.bits))
  have hq1_64 : BitVec.ofNat 64 q + 1#64 = BitVec.ofNat 64 uNeed := by
    apply BitVec.eq_of_toNat_eq
    simp [uNeed, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
  have hsym12_0 : envCtx.symAddr symDebruijn5048 + BitVec.ofInt 64 (Int.ofNat 0) = debAddr := by
    rw [hSymDeb12]; change debAddr + 0#64 = debAddr; rw [BitVec.add_zero]
  have hsym11_0 : envCtx.symAddr symSizeClasses + BitVec.ofInt 64 (Int.ofNat 0) = scAddr := by
    rw [hSymSc11]; change scAddr + 0#64 = scAddr; rw [BitVec.add_zero]
  -- Shared `blk 32 -> blk 33` stepper once `cur` and `cur + 1` are in params
  have hstep32 :
      (ptsToU8 (debAddr + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
        ptsToU16 (scAddr + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
        ptsToU16 (scAddr + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 32
        [.int .w64 (BitVec.ofNat 64 cur),
         .int .w64 (BitVec.ofNat 64 uNeed),
         .int .w64 newReqVal,
         .int .w64 ptrVal,
         .int .w64 (BitVec.ofNat 64 (cur + 1)),
         .int .w64 maxReqVal,
         .int .w64 idxVal,
         .int .w64 slotEndVal,
         .int .w64 scVal,
         .int .w64 scPage,
         .int .w64 oldEndVal] := by
    wp_erased_enter_l2
    v4_pures
    refine wpOps_load_w16_keep (addr := scAddr + BitVec.ofNat 64 (2 * cur)) (dq := .discarded) (v := uCur)
      (by rw [envGet_zero_v4, val_as64_int64, hsym11_0, adrp_add_cancel64 scAddr,
              sxtw32_lsl1_v4 hcur_lt])
      (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hout :
        BitVec.zeroExtend W.w64.bits
          (if BitVec.ule (BitVec.ofNat 64 uNeed) (BitVec.zeroExtend W.w64.bits uCur) then
            BitVec.truncate W.w32.bits (BitVec.ofNat 64 (cur + 1))
          else
            BitVec.truncate W.w32.bits (BitVec.ofNat 64 (cur + 1)) + 1#32) =
        BitVec.ofNat 64 ((if uCur.toNat < q + 1 then cur + 1 else cur) + 1) := by
      have hule_iff : BitVec.ule (BitVec.ofNat 64 uNeed) (BitVec.zeroExtend W.w64.bits uCur) =
          decide (uNeed ≤ uCur.toNat) := by
        rw [BitVec.ule, zext16_toNat64 uCur]
        simp [Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64),
          Nat.mod_eq_of_lt (Nat.lt_trans uCur.isLt (by decide : 2 ^ 16 < 2 ^ 64))]
      rw [hule_iff]
      by_cases hc : uCur.toNat < q + 1
      · simp only [show ¬(uNeed ≤ uCur.toNat) by omega, decide_false, hc, ↓reduceIte]
        rw [trunc32_ofNat64 (cur + 1)]
        have hadd : BitVec.ofNat 32 (cur + 1) + 1#32 = BitVec.ofNat 32 (cur + 2) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : cur + 2 < 2 ^ 32)]
        rw [hadd]; exact zext32_ofNat64 (by omega)
      · simp only [show uNeed ≤ uCur.toNat by omega, decide_true, hc, ↓reduceIte]
        rw [trunc32_ofNat64 (cur + 1)]; exact zext32_ofNat64 (by omega)
    refine realloc_wpTerm_br_eq (by v4_args_norm; rw [select_int_reduce, val_asInt_self_v4, hout]) hcont33
  -- `blk 30`: step ops 0..43 with named `let` milestones to keep O(1) term size
  wp_erased_enter_l2
  -- op[0] (const 1#64), op[1] (uNeed), op[2] (0xe629#32), op[3] (0x76b#32), op[4] (0x076be629#32)
  v4_pure1
  refine wpOps_pure_eval (v := .int .w64 (BitVec.ofNat 64 uNeed))
    (by simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]; exact congrArg (Val.int .w64) hq1_64) ?_
  v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w32 0x076be629#32)
    (by simp only [evalCorePureOp, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]
        exact congrArg (Val.int .w32) hins_debruijn32) ?_
  -- op[5..7]: symAddr 12, page mask
  v4_pure1; v4_pure1; v4_pure1
  -- op[8] (trunc uNeed = u32), op[9] (2#32), op[10] (u32 >>> 2)
  refine wpOps_pure_eval (v := .int .w32 u32)
    (by simp only [evalCorePureOp, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]
        exact congrArg (Val.int .w32) (trunc32_ofNat64 uNeed)) ?_
  v4_pure1; v4_pure1
  -- op[11..14]: debAddr
  v4_pure1; v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w64 debAddr)
    (by simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, hsym12_0]
        exact congrArg (Val.int .w64) (adrp_add_cancel64 debAddr)) ?_
  -- op[15..18]: u32, 1#32, u32 >>> 1, s1
  refine wpOps_pure_eval (v := .int .w32 u32)
    (by simp only [evalCorePureOp, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]
        exact congrArg (Val.int .w32) (trunc32_ofNat64 uNeed)) ?_
  v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w32 s1) (by
    simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]; rfl) ?_
  -- op[19..25]: scPage, scAddr
  v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w64 scPage)
    (by simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, hsym11_0]; rfl) ?_
  v4_pure1; v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w64 scAddr)
    (by simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, hsym11_0]
        exact congrArg (Val.int .w64) (adrp_add_cancel64 scAddr)) ?_
  -- op[26..28]: s2
  v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w32 s2) (by
    simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]; rfl) ?_
  -- op[29..31]: s3
  v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w32 s3) (by
    simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]; rfl) ?_
  -- op[32..34]: s4
  v4_pure1; v4_pure1
  refine wpOps_pure_eval (v := .int .w32 s4) (by
    simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4]; rfl) ?_
  -- op[35..43]: debIdx + debAddr
  v4_pures
  refine wpOps_load_w8_keep (addr := debAddr + BitVec.ofNat 64 debIdx) (dq := .discarded) (v := bDeb)
    (by rw [envGet_zero_v4, val_as64_int64, debruijn_smear_eq rfl rfl rfl rfl rfl, hidx_eq])
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  -- op[45..57]: base = (k - 1) * 4, base + 1, scAddr + 2 * (base + 1)
  v4_pures
  have hb8_32 : BitVec.zeroExtend W.w32.bits bDeb = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, hk_eq, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have hbase32 : (BitVec.zeroExtend W.w32.bits bDeb - 1#32) <<< ((2#32 : BitVec 32).toNat % W.w32.bits) =
      BitVec.ofNat 32 base := by
    rw [hb8_32, hbase]; apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 32 k - 1#32) <<< 2).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]; omega))]
    simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (k - 1) * 4 < 2 ^ 32)]
  have hbase1_32 : BitVec.ofNat 32 base + 1#32 = BitVec.ofNat 32 (base + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : base + 1 < 2 ^ 32)]
  have hsh_b1 : BitVec.signExtend W.w64.bits (BitVec.ofNat 32 (base + 1)) <<<
      ((1#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (2 * (base + 1)) := by
    rw [← trunc32_ofNat64 (base + 1)]
    exact sxtw32_lsl1_v4 (by omega)
  refine wpOps_load_w16_keep (addr := scAddr + BitVec.ofNat 64 (2 * (base + 1))) (dq := .discarded) (v := u1)
    (by rw [envGet_zero_v4, val_as64_int64, hbase32, hbase1_32, hsh_b1])
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  have hule_u1 : BitVec.ule (BitVec.ofNat 64 uNeed) (BitVec.zeroExtend W.w64.bits u1) =
      decide (uNeed ≤ u1.toNat) := by
    rw [BitVec.ule, zext16_toNat64 u1]
    simp [Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_trans u1.isLt (by decide : 2 ^ 16 < 2 ^ 64))]
  by_cases hlt1 : u1.toNat < q + 1
  · -- `u1 < q + 1`: `blk 30 -> blk 31 -> blk 32` (`cur = base + 2`)
    have hcur_eq : cur = base + 2 := by rw [hcur]; simp [hlt1]
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hule_u1]; simp [show ¬(uNeed ≤ u1.toNat) by omega])
      (by v4_args_norm; rw [hbase32, zext32_ofNat64 (by omega : base < 2 ^ 32)]) ?_
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hb2 : BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 base) + 2#32) =
        BitVec.ofNat 64 cur := by
      rw [trunc32_ofNat64 base, hcur_eq]
      have h : BitVec.ofNat 32 base + 2#32 = BitVec.ofNat 32 (base + 2) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : base + 2 < 2 ^ 32)]
      rw [h]; exact zext32_ofNat64 (by omega)
    have hb3 : BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 base) + 3#32) =
        BitVec.ofNat 64 (cur + 1) := by
      rw [trunc32_ofNat64 base, hcur_eq]
      have h : BitVec.ofNat 32 base + 3#32 = BitVec.ofNat 32 (base + 3) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : base + 3 < 2 ^ 32)]
      rw [h]; exact zext32_ofNat64 (by omega)
    refine realloc_wpTerm_br_eq (by v4_args_norm; rw [hb2, hb3]) hstep32
  · -- `q + 1 ≤ u1`: `blk 30 -> blk 32` (`cur = base`)
    have hcur_eq : cur = base := by rw [hcur]; simp [hlt1]
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hule_u1]; simp [show uNeed ≤ u1.toNat by omega])
      (by v4_args_norm
          rw [hbase32, hbase1_32, zext32_ofNat64 (by omega : base < 2 ^ 32),
              zext32_ofNat64 (by omega : base + 1 < 2 ^ 32), hcur_eq]) hstep32

/-- V4 stepper for `libc_realloc_l2` `blk 29 .. blk 33` (`size_to_class(newReq)` + `sc ≤ newSc + 1`),
    dispatching to `blk 40` (in-place, with `sc < 48`) or `blk 34` (fallback). -/
public theorem wp_realloc_sizeToClass_29_to_33 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp} {pl : LinkPlacement}
    {maxReqVal idxVal slotEndVal ptrVal oldEndVal : BitVec 64} {sc newReq : Nat} {F : SepProp}
    (hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id)
    (hreq_hi : newReq ≤ 131051)
    (hsc_cases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hcont40 :
      sc < 48 →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        RODataAtomLoaded debruijn32_5048Atom pl ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 40
        [.int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptrVal,
         .int .w64 maxReqVal,
         .int .w64 idxVal,
         .int .w64 slotEndVal])
    (hcont34 :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        RODataAtomLoaded debruijn32_5048Atom pl ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 34
        [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptrVal, .int .w64 oldEndVal]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      RODataAtomLoaded debruijn32_5048Atom pl ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 29
      [.int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptrVal,
       .int .w64 maxReqVal,
       .int .w64 idxVal,
       .int .w64 slotEndVal,
       .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 oldEndVal] := by
  have hth : newReq < Pure.MMAP_THRESHOLD := by change newReq < 131052; omega
  let q := (newReq + 3) / 16
  have hq_hi : q < 8191 := by omega
  let newSc := Pure.sizeToClass newReq
  have hnewSc_lt48 : newSc < 48 := Pure.sizeToClass_lt_48 hth
  -- Join point `blk 33`: `sc ≤ newSc + 1` -> `blk 40` (with `sc < 48`) else `blk 34`
  have hstep33 :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        RODataAtomLoaded debruijn32_5048Atom pl ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 33
        [.int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptrVal,
         .int .w64 (BitVec.ofNat 64 (newSc + 1)),
         .int .w64 maxReqVal,
         .int .w64 idxVal,
         .int .w64 slotEndVal,
         .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 oldEndVal] := by
    have hsc_le63 : sc ≤ 63 := by
      rcases hsc_cases with h | h
      · omega
      · change sc = 63 at h; omega
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    by_cases hle : sc ≤ newSc + 1
    · have hsc48 : sc < 48 := by
        rcases hsc_cases with h | h
        · exact h
        · change sc = 63 at h; omega
      have hsle_t : BitVec.sle (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc))
          (BitVec.truncate W.w32.bits (BitVec.ofNat 64 (newSc + 1))) = true := by
        rw [trunc32_ofNat64 sc, trunc32_ofNat64 (newSc + 1), BitVec.sle_eq_decide, decide_eq_true_iff]
        have h1 : (BitVec.ofNat 32 sc).toInt = (sc : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]
          simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32), show 2 * sc < 2 ^ 32 by omega]
        have h2 : (BitVec.ofNat 32 (newSc + 1)).toInt = ((newSc + 1 : Nat) : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]
          simp [Nat.mod_eq_of_lt (by omega : newSc + 1 < 2 ^ 32),
            show 2 * (newSc + 1) < 2 ^ 32 by omega]
        rw [h1, h2]; omega
      refine realloc_wpTerm_condBr_true (by v4_cond; exact hsle_t) (by v4_args) (hcont40 hsc48)
    · have hsle_f : BitVec.sle (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc))
          (BitVec.truncate W.w32.bits (BitVec.ofNat 64 (newSc + 1))) = false :=
        sle32_ofNat_false_of_lt (by omega) (by omega) (by omega)
      refine realloc_wpTerm_condBr_false (by v4_cond; exact hsle_f) (by v4_args) hcont34
  -- `blk 29`
  have hadd3 : BitVec.ofNat 64 newReq + 3#64 = BitVec.ofNat 64 (newReq + 3) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)]
  have hlsr_q : (BitVec.ofNat 64 newReq + 3#64) >>> ((4#64 : BitVec 64).toNat % W.w64.bits) =
      BitVec.ofNat 64 q := by
    rw [hadd3]; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (newReq + 3) >>> 4).toNat = _
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hq9 : q ≤ 9
  · have hsc_eq : newSc = q := by
      dsimp only [newSc]; unfold Pure.sizeToClass Pure.sizeToClassFromQ; simp [q, hq9]
    have hule9 : BitVec.ule (BitVec.ofNat 64 newReq + 3#64) 0x9f#64 = true := by
      rw [hadd3, BitVec.ule, decide_eq_true_iff]
      change (BitVec.ofNat 64 (newReq + 3)).toNat ≤ 159
      simp [Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)]; omega
    have hq1_eq : BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 q) + 1#32) =
        BitVec.ofNat 64 (newSc + 1) := by
      rw [trunc32_ofNat64 q, hsc_eq]
      have h : BitVec.ofNat 32 q + 1#32 = BitVec.ofNat 32 (q + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32)]
      rw [h]; exact zext32_ofNat64 (by omega)
    refine realloc_wpTerm_condBr_true (by v4_cond; exact hule9)
      (by v4_args_norm; rw [hlsr_q, hq1_eq]) hstep33
  · have hq_gt9 : 9 < q := by omega
    have hule9 : BitVec.ule (BitVec.ofNat 64 newReq + 3#64) 0x9f#64 = false := by
      rw [hadd3, BitVec.ule, decide_eq_false_iff_not]
      change ¬((BitVec.ofNat 64 (newReq + 3)).toNat ≤ 159)
      simp [Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)]; omega
    refine realloc_wpTerm_condBr_false (by v4_cond; exact hule9)
      (by v4_args_norm; rw [hlsr_q]) ?_
    -- Extract the 3 `.rodata` points-tos from persistent `RODataAtomLoaded`
    have ⟨hidx_lt, hk_lo, hk_hi, hb3_lt, _, _⟩ := Pure.sizeToClassFromQ_large_bounds hq_gt9 hq_hi
    generalize hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = debIdx at hidx_lt hk_lo hk_hi hb3_lt
    generalize hbDeb_eq : Pure.debruijn32Bytes.getD debIdx 0#8 = bDeb at hk_lo hk_hi hb3_lt
    generalize hk_eq : bDeb.toNat = k at hk_lo hk_hi hb3_lt
    generalize hbase_eq : (k - 1) * 4 = base at hb3_lt
    generalize hcur_raw : (if Pure.sizeClassUnits (base + 1) < q + 1 then base + 2 else base) = cur
    have hcur_lt : cur < 48 := by rw [← hcur_raw]; split <;> omega
    generalize hu1_eq : BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)) = u1
    generalize huCur_eq : BitVec.ofNat 16 (Pure.sizeClassUnits cur) = uCur
    have hu1_tn : u1.toNat = Pure.sizeClassUnits (base + 1) := by
      have := (Pure.sizeClassStride_bounds (show base + 1 < 48 by omega)).2
      unfold Pure.sizeClassStride Pure.UNIT at this
      rw [← hu1_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits (base + 1) < 65536)]
    have huCur_tn : uCur.toNat = Pure.sizeClassUnits cur := by
      have := (Pure.sizeClassStride_bounds hcur_lt).2
      unfold Pure.sizeClassStride Pure.UNIT at this
      rw [← huCur_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits cur < 65536)]
    have hsc_eq : newSc = if uCur.toNat < q + 1 then cur + 1 else cur := by
      change Pure.sizeToClassFromQ q = _; unfold Pure.sizeToClassFromQ
      simp only [show ¬(q ≤ 9) by omega, ↓reduceIte]
      rw [hidx_eq, hbDeb_eq, hk_eq, hbase_eq, hcur_raw, huCur_tn]
    have hcur_eq : cur = if u1.toNat < q + 1 then base + 2 else base := by rw [← hcur_raw, hu1_tn]
    have hro0 : RODataAtomLoaded debruijn32_5048Atom pl ⊢
        RODataAtomLoaded debruijn32_5048Atom pl ∗
        ptsToU8 (pl.atomAddr debruijn32_5048Atom.id + BitVec.ofNat 64 debIdx) .discarded bDeb := by
      rw [← hbDeb_eq]
      conv => lhs; rw [← sepConj_emp (RODataAtomLoaded debruijn32_5048Atom pl),
        pers_dup_left, sepConj_emp]
      exact sepConj_mono_right _ (roData_debruijn5048_u8 hidx_lt)
    have hro1 : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 := by
      rw [← hu1_eq]
      conv => lhs; rw [← sepConj_emp (RODataAtomLoaded malloc_size_classesAtom pl),
        pers_dup_left, sepConj_emp]
      exact sepConj_mono_right _ (roData_sizeClass_u16 (by omega))
    have hro2 : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * cur)) .discarded uCur := by
      rw [← huCur_eq]
      conv => lhs; rw [← sepConj_emp (RODataAtomLoaded malloc_size_classesAtom pl),
        pers_dup_left, sepConj_emp]
      exact sepConj_mono_right _ (roData_sizeClass_u16 hcur_lt)
    have hdup :
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl ∗ F) ⊢
        (ptsToU8 (pl.atomAddr debruijn32_5048Atom.id + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗
          (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl ∗ F)) := by
      have hsc_both : RODataAtomLoaded malloc_size_classesAtom pl ⊢
          RODataAtomLoaded malloc_size_classesAtom pl ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * cur)) .discarded uCur :=
        Entails.trans hro1 (Entails.trans (sepConj_mono_left _ hro2) (by sep_frame))
      refine Entails.trans (sepConj_mono hsc_both (sepConj_mono_left F hro0)) (by sep_frame)
    refine Entails.trans hdup
      (step_sizeToClass_large_30_to_33 hSymSc hSymDeb hq_hi hidx_eq hk_eq hk_lo hk_hi
        hbase_eq.symm hcur_eq ?_)
    rw [← hsc_eq]
    exact Entails.trans (by sep_frame) hstep33

end VerifiedLibraries.Mallocng
