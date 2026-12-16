/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.FreeFastMid
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedQueue

import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# `__libc_free` Slot Vacating & Fast-Path `freedMask` Update (`FreeFast`)

Verifies blocks `38 -> 39 -> 41 -> 42 -> (50 | 43 -> 48 -> 47)` (`+0x200 .. +0x29c`) of
`libcFreeV4Fn` (`libc_freeAtom`) in ProofLib V4:
1. Writes `[p - 3] = 0xff` and `[p - 2 .. p) = 0` (block `38`).
2. Checks `((availMask | freedMask) & (1 << idx)) == 0` (block `39`).
3. Branches to the block `50` (`+0x2a0`) `nontrivial_free` slow-path continuation when
   `freedMask == 0` (block `41`) or `(1 << idx) + (availMask | freedMask) == (2 << lastIdx) - 1`
   (block `42`), and otherwise fires `vacateSlot_state_bupd` inside `ErasedSteps.wpOps_cons_store_bupd_erased`
   at block `48` to update `g->freed_mask = freedMask | (1 << idx)` (preserved in the active ring
   by `vacated_fastpath_in_ring` + `Pure.markVacatedSlotFreed_inv` with `freePhysRefund req = 0`)
   and returns via block `47`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

local macro "v4_pure" : tactic =>
  `(tactic| (
    try dsimp only [List.reverse, List.reverseAux]
    repeat (refine wpOps_pure_cons_eq (by
      simp only [evalCorePureOp, evalBinOp, evalCmpPred, envGetList, envGet, argAt,
        Val.asBool, Val.as64, Val.asInt, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        W.bits, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ↓reduceDIte]; rfl) ?_)))

/-! ## 1. Bitwise & Spatial Slot-Vacating Helpers -/

private theorem self_and_fm_zero {idx : Nat} {fm : BitVec 32}
    (hidx : idx < 32) (hfm : fm.getLsbD idx = false) :
    (1#32 <<< idx) &&& fm = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases heq : i = idx
  · subst heq; simp [hfm]
  · have hb : (1#32 <<< idx).getLsbD i = false := by
      rw [Pure.getLsbD_one_shift32 hidx i]; simp [heq]
    simp [hb]

private theorem self_and_or_mask_zero {idx : Nat} {av fm : BitVec 32}
    (hidx : idx < 32) (hav : av.getLsbD idx = false) (hfm : fm.getLsbD idx = false) :
    (1#32 <<< idx) &&& (av ||| fm) = 0#32 := by
  apply self_and_fm_zero hidx
  simp [BitVec.getLsbD_or, hav, hfm]

private theorem self_add_fm_eq_or {idx : Nat} {fm : BitVec 32}
    (hidx : idx < 32) (hfm : fm.getLsbD idx = false) :
    (1#32 <<< idx) + fm = fm ||| (1#32 <<< idx) := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ (self_and_fm_zero hidx hfm), BitVec.or_comm]

private theorem trunc32_ofNat64_mod32 {n : Nat} (hn : n < 32) :
    (BitVec.truncate 32 (BitVec.ofNat 64 n)).toNat % 32 = n := by
  simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt hn]

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp

private theorem page_mask_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  exact pageOf_add_lo12Of a

private theorem vacated_ibHdr_reassemble (ptr : BitVec 64) :
    (ptsToU8 (ptr - 4#64) .full 0#8 ∗
      ptsToU8 (ptr - 3#64) .full 0xff#8 ∗
      ptsToU16 (ptr - 2#64) .full 0#16) =
    ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) := by
  unfold ptsToU8 ptsToU16
  have h1 : [0#8, 0xff#8] ++ leBytes16 0#16 = [0#8] ++ ([0xff#8] ++ leBytes16 0#16) := rfl
  rw [h1, ptsTo_append (by simp), ptsTo_append (by simp)]
  have a1 : (ptr - 4#64) + BitVec.ofNat 64 [0#8].length = ptr - 3#64 := by dsimp; bv_omega
  have a2 : (ptr - 3#64) + BitVec.ofNat 64 [0xff#8].length = ptr - 2#64 := by dsimp; bv_omega
  rw [a1, a2]

private theorem bupd_left_ff {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

private theorem bupd_both_ff {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

private theorem ptsToU32_to_uninit_bupd (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 := by
  simpa [ptsToU32, leBytes32] using
    bupd_reclaim_ptsTo (L := arm64V4Arch.logic) addr (leBytes32 v)

private def groupMetaNonMasksSepAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  ptsToU64 g.metaAddr .full g.prevMeta ∗
  ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  groupHdrOnlySep g ∗
  sepList (slotSep g) g.slots.zipIdx ∗
  groupTailSepAt vg g

private theorem groupSepAt_eq_masks {vg : VaGranularity} (g : Pure.GroupDesc) (av fm : BitVec 32) :
    groupSepAt vg { g with availMask := av, freedMask := fm } =
      (ptsToU32 (g.metaAddr + 24#64) .full av ∗
        ptsToU32 (g.metaAddr + 28#64) .full fm ∗
        groupMetaNonMasksSepAt vg g) := by
  rw [groupSepAt_eq_parts, (by funext _; rfl : slotSep _ = slotSep g)]
  change (groupMetaOnlySep _ ∗ groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) = _
  unfold groupMetaOnlySep groupMetaNonMasksSepAt; dsimp only; ac_rfl

public section

/-- Collapses the `[ptr - 4, ptr)` vacated header + user payload + outer/inner slack into
    `sepList (groupSepAt vg) st1.groups` and retires `allocId` in `ghostNatMapAuth`. -/
theorem vacateSlot_state_bupd {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {gPos idx allocId req off physB slotsB : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo} {retiredIds : List Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hfit : 16 * off + req + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hstr64 : (st.groups[gPos]'hgPos).stride ≤ 2 ^ 64)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (htbl1 : (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).allocTable =
      fun k' => if k' = allocId then some [] else st.allocTable k') :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
    (ghostNatMapAuth γ st.allocTable ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      allocMetaStateSepAt vg pl st physB slotsB ∗
      ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      ptsToUninit ptr req ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ⊢
    |==> (ghostNatMapAuth γ st1.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
      allocMetaStateSepAt vg pl st1 physB slotsB ∗
      sepList (groupSepAt vg) st1.groups) := by
  intro g remSlack st1
  let g1 : Pure.GroupDesc := { g with slots := g.slots.set idx (.free (some (vacatedHdr3 off))) }
  have hst1_eq : st1 = { st with groups := st.groups.set gPos g1 } := by
    dsimp only [st1, Pure.vacateSlotState, g, g1]; rw [List.getElem?_eq_getElem hgPos]
  have hpEnd_eq : ptr + BitVec.ofNat 64 req = g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hvac_sep :
      (ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        ptsToUninit ptr req ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack) ⊢
      |==> slotSep g (.free (some (vacatedHdr3 off)), idx) := by
    rw [hpEnd_eq]; rw [hptr]
    exact vacateSlot_sep g idx req off hfit hstr64
  have hgmap :
      (ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ⊢
      |==> (ghostNatMapAuth γ st1.allocTable ∗ ghostNatMapFrag γ allocId .full []) := by
    rw [htbl1]; exact ghostNatMap_update (Pure.encodeBlockInfo info) []
  have hmeta_eq : allocMetaStateSepAt vg pl st physB slotsB = allocMetaStateSepAt vg pl st1 physB slotsB := by
    rw [hst1_eq]; exact allocMetaStateSepAt_set_group pl st gPos g1 hgPos rfl rfl physB slotsB
  have hgrp_reasm :
      (slotSep g (.free (some (vacatedHdr3 off)), idx) ∗
        (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos))) =
      sepList (groupSepAt vg) st1.groups := by
    have h1 : (slotSep g (.free (some (vacatedHdr3 off)), idx) ∗
        (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos))) =
      (groupSepAt vg g1 ∗ sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
      rw [← groupSepAt_replace_slot (vg := vg) g idx hidx (.free (some (vacatedHdr3 off)))]
      unfold Pure.eraseAt; ac_rfl
    rw [h1, show st1.groups = st.groups.set gPos g1 by rw [hst1_eq]]
    exact sepList_set (groupSepAt vg) st.groups gPos hgPos g1
  refine Entails.trans
    (Q := ((ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
      (ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        ptsToUninit ptr req ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack)) ∗
      (sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos))))
    (Entails.of_eq (by ac_rfl)) ?_
  refine Entails.trans (bupd_left_ff (bupd_both_ff hgmap hvac_sep)) (bupd_mono ?_)
  rw [hmeta_eq]
  refine Entails.trans
    (Q := ghostNatMapAuth γ st1.allocTable ∗
      (ghostNatMapFrag γ allocId .full [] ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds) ∗
      allocMetaStateSepAt vg pl st1 physB slotsB ∗
      (slotSep g (.free (some (vacatedHdr3 off)), idx) ∗
        (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos))))
    (Entails.of_eq (by ac_rfl)) ?_
  rw [hgrp_reasm]; change _ ⊢ _ ∗ sepList _ (allocId :: retiredIds) ∗ _; rw [sepList_cons]
  exact Entails.rfl

theorem userAllocCount_set_free_of_userAlloc {slots : List Pure.SlotStatus}
    {idx allocId req off : Nat} (hdr : Option (BitVec 8 × BitVec 16))
    (hidx : idx < slots.length)
    (hsl : slots[idx]'hidx = .userAlloc allocId req off) :
    ((slots.set idx (.free hdr)).map Pure.slotUserAllocCount).sum + 1 =
      (slots.map Pure.slotUserAllocCount).sum := by
  induction slots generalizing idx with
  | nil => nomatch hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hsl
      subst hsl
      simp [Pure.slotUserAllocCount, Nat.add_comm]
    | succ i =>
      dsimp only [List.getElem_cons_succ] at hsl
      have hi := ih (Nat.lt_of_succ_lt_succ hidx) hsl
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem vacateSlot_group_props {st : Pure.MallocngState}
    {gPos idx allocId req off : Nat} (hdr3 : BitVec 8 × BitVec 16)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    let st1 := Pure.vacateSlotState st gPos idx hdr3
    ∃ h1 : gPos < st1.groups.length,
      let g0 := st.groups[gPos]'hgPos
      let g1 := st1.groups[gPos]'h1
      g1.sc = g0.sc ∧
      g1.lastIdx = g0.lastIdx ∧
      g1.mapPages = g0.mapPages ∧
      g1.stride = g0.stride ∧
      g1.userAllocCount + 1 = g0.userAllocCount ∧
      st1.nextGroupId = st.nextGroupId ∧
      st1.availMetaCount = st.availMetaCount ∧
      st1.groups.length = st.groups.length ∧
      st1.freeMetaRing = st.freeMetaRing ∧
      (Pure.PoolStructInv st → Pure.PoolStructInv st1) := by
  dsimp only
  let g0 := st.groups[gPos]'hgPos
  let g1_def : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.free (some hdr3)) }
  have hst1 : Pure.vacateSlotState st gPos idx hdr3 = { st with groups := st.groups.set gPos g1_def } := by
    unfold Pure.vacateSlotState; rw [List.getElem?_eq_getElem hgPos]
  have hlen1 : gPos < (Pure.vacateSlotState st gPos idx hdr3).groups.length := by
    rw [hst1]; simpa using hgPos
  refine ⟨hlen1, ?_⟩
  have hg1_eq : (Pure.vacateSlotState st gPos idx hdr3).groups[gPos]'hlen1 = g1_def := by
    have hgrps : (Pure.vacateSlotState st gPos idx hdr3).groups = st.groups.set gPos g1_def := by rw [hst1]
    have hlen_s : gPos < (st.groups.set gPos g1_def).length := by simpa using hgPos
    have hget : ∀ {α} {l1 l2 : List α} (h : l1 = l2) (ha : gPos < l1.length) (hb : gPos < l2.length),
        l1[gPos]'ha = l2[gPos]'hb := by intro _ _ _ h _ _; subst h; rfl
    exact (hget hgrps hlen1 hlen_s).trans (List.getElem_set_self hlen_s)
  refine ⟨by rw [hg1_eq], by rw [hg1_eq], by rw [hg1_eq], by rw [hg1_eq]; rfl, ?_,
    by rw [hst1], by rw [hst1], by rw [hst1]; simp, by rw [hst1],
    fun hp => (Pure.PoolStructInv_vacateSlot hdr3 hp hgPos hidx hsl).1⟩
  rw [hg1_eq]
  exact userAllocCount_set_free_of_userAlloc (some hdr3) hidx hsl

theorem filter_length_set_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (hp : p v = p (xs[i]'hi)) :
    ((xs.set i v).filter p).length = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x tl ih =>
    cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hp
      simp only [List.set_cons_zero, List.filter_cons, hp]
      split <;> rfl
    | succ j =>
      dsimp only [List.getElem_cons_succ] at hp
      have hih := ih (Nat.lt_of_succ_lt_succ hi) hp
      simp only [List.set_cons_succ, List.filter_cons]
      split <;> simp [hih]

/-- Open-state postcondition facts relating pre-state `st` (where `(gPos, idx)` held
    `.userAlloc allocId req off`) to post-state `st'` and `unmapPages` after `free(ptr)`. -/
structure FreeBlockOpenPost (st : Pure.MallocngState) (gPos idx allocId req off : Nat)
    (st' : Pure.MallocngState) (unmapPages : Nat) : Prop where
  hgPos : gPos < st.groups.length
  inv : Pure.MallocngStateInv st'
  pool_inv : Pure.PoolStructInv st → Pure.PoolStructInv st'
  allocTable_eq : st'.allocTable = (fun k' => if k' = allocId then some [] else st.allocTable k')
  meta_next : st'.metaAreas.length = st.metaAreas.length ∧ st'.nextGroupId = st.nextGroupId
  meta_budget_eq :
    st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount =
      st.groups.length + st.freeMetaRing.length + st.availMetaCount
  vac_counts_sub :
    let stVac := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
    UserAllocCountsEq st' stVac ∧ GroupsSubPreserved st'.groups stVac.groups
  phys_sum :
    (st'.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
      (st.groups.map Pure.GroupDesc.physBytes).sum
  mapped_count_eq :
    (st'.groups.filter (fun g => decide (0 < g.mapPages))).length +
      (if 0 < unmapPages then 1 else 0) =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length
  mmap_and_refund :
    let g0 := st.groups[gPos]'hgPos
    (g0.sc = Pure.MMAP_SC → unmapPages = g0.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g0.groupId) ∧
      Pure.freePhysRefund req ≤ unmapPages * 4096
  singleton_short_unmap :
    let g0 := st.groups[gPos]'hgPos
    g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc →
      unmapPages = g0.mapPages
  large_last_unmap :
    let g0 := st.groups[gPos]'hgPos
    Pure.PoolStructInv st →
      39 ≤ g0.sc ∧ g0.sc < 48 ∧ g0.userAllocCount = 1 →
      0 < g0.mapPages ∧ unmapPages = g0.mapPages
  unmapped_erased :
    0 < unmapPages →
      ∃ g ∈ (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).groups,
        0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g.groupId

/-- Granularity-parameterized open spatial postcondition of `free(ptr)` for a resolved slot. -/
@[expose] def freeBlockSlotOpenPostSepAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (gPos idx allocId req off : Nat)
    (retiredIds : List Nat) (physB slotsB : Nat) : SepProp :=
  ∃ₛ (st' : Pure.MallocngState) (unmapPages : Nat),
    ⌜FreeBlockOpenPost st gPos idx allocId req off st' unmapPages⌝ ∗
    ghostNatMapAuth γ st'.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSepAt vg pl st' (physB + unmapPages * 4096)
      (slotsB + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)) ∗
    sepList (groupSepAt vg) st'.groups

/-- Open spatial postcondition of `free(ptr)` for a resolved slot `(gPos, idx, off)` (`.gib64`). -/
abbrev freeBlockSlotOpenPostSep (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (gPos idx allocId req off : Nat)
    (retiredIds : List Nat) (physB slotsB : Nat) : SepProp :=
  freeBlockSlotOpenPostSepAt .gib64 γ pl st gPos idx allocId req off retiredIds physB slotsB

@[simp] theorem freeBlockSlotOpenPostSepAt_gib64 :
    freeBlockSlotOpenPostSepAt .gib64 = freeBlockSlotOpenPostSep := rfl

/-- Granularity-parameterized open spatial postcondition of `libc_free_block_open_ok_at`. -/
@[expose] def freeBlockOpenPostSepAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (ptr : BitVec 64) (allocId req : Nat)
    (retiredIds : List Nat) (physB slotsB : Nat) : SepProp :=
  ∃ₛ (gPos idx off : Nat) (hgPos : gPos < st.groups.length)
     (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
     (st' : Pure.MallocngState) (unmapPages : Nat),
    ⌜(st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off ∧
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
      FreeBlockOpenPost st gPos idx allocId req off st' unmapPages⌝ ∗
    ghostNatMapAuth γ st'.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSepAt vg pl st' (physB + unmapPages * 4096)
      (slotsB + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)) ∗
    sepList (groupSepAt vg) st'.groups

/-- Open spatial postcondition of `libc_free_block_open_ok` / `free_block_open_ok` (`.gib64`). -/
abbrev freeBlockOpenPostSep (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (ptr : BitVec 64) (allocId req : Nat)
    (retiredIds : List Nat) (physB slotsB : Nat) : SepProp :=
  freeBlockOpenPostSepAt .gib64 γ pl st ptr allocId req retiredIds physB slotsB

@[simp] theorem freeBlockOpenPostSepAt_gib64 :
    freeBlockOpenPostSepAt .gib64 = freeBlockOpenPostSep := rfl

/-! ## 2. ProofLib V4 Slot Vacating & Fast-Path `freedMask` Update (Blocks `38 -> 47 / 50`) -/

/-- Steps blocks `38 -> 39 -> 41 -> 42 -> (50 | 43 -> 48 -> 47)` of `libcFreeV4Fn`:
    writes `[ptr - 3] = 0xff, [ptr - 2] = 0`, checks double-free and fast-path eligibility,
    either hands control to `hcont50` at block `50` (`nontrivial_free` slow path) or fires
    `vacateSlot_state_bupd` inside `ErasedSteps.wpOps_cons_store_bupd_erased` at block `48` to store
    `g.freedMask ||| (1#32 <<< idx)` and returns via block `47`. -/
theorem wp_libc_free_fast_38 {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off physB slotsB : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo} {retiredIds : List Nat} {F : SepProp}
    (hSymLibc : envCtx.symAddr lfSymLibc = pl.symAddr "__libc")
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hRet :
      (freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F) ⊢ post [])
    (hcont50 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      (ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        ptsToUninit ptr req ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 50
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
      ghostNatMapAuth γ st.allocTable ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      allocMetaStateSepAt vg pl st physB slotsB ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      ptsToUninit ptr req ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 38
      [.int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 g.lastIdx),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack offset16
  dsimp only [lfSymLibc] at hSymLibc
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr64 : g.stride ≤ 2 ^ 64 := Nat.le_of_lt (Pure.groupStride_lt_pow64 hgw)
  let selfMask : BitVec 32 := 1#32 <<< idx
  let fullMask : BitVec 32 := Pure.fullSlotMask32 g.lastIdx
  -- Block 38 (`+0x200 .. +0x224`): store `[ptr - 3] := 0xff#8`, `[ptr - 2] := 0#16`, jump to 39
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[38]) rfl ?_
  rw [ibHeaderBytes_split_free ptr idx remSlack offset16]
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_store_u8_erased (addr := ptr - 3#64) (oldV := Pure.ibHdrByte idx remSlack) (newV := 0xff#8)
      (by
        dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact (BitVec.sub_eq_add_neg ptr 3#64).symm)
      rfl ?_)
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_store_u16_erased (addr := ptr - 2#64) (oldV := BitVec.ofNat 16 offset16) (newV := 0#16)
      (by
        dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact (BitVec.sub_eq_add_neg ptr 2#64).symm)
      rfl ?_)
  have hself_eq : (1#32 : BitVec 32) <<< ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32) = selfMask := by
    rw [trunc32_ofNat64_mod32 hidx_lt32]
  have hfull_eq : (2#32 : BitVec 32) <<< ((BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx)).toNat % 32) - 1#32 = fullMask := by
    rw [trunc32_ofNat64_mod32 hsf.last_lt32]
    unfold fullMask Pure.fullSlotMask32
    have hlt32 := hsf.last_lt32
    have htoNat : (BitVec.ofNat 32 g.lastIdx).toNat = g.lastIdx := by
      simp [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32)]
    change 2#32 <<< g.lastIdx - 1#32 = 2#32 <<< (BitVec.ofNat 32 g.lastIdx).toNat - 1#32
    rw [htoNat]
  have hlibc_eq :
      (envCtx.symAddr 2 + BitVec.ofInt 64 0 &&& 0xfffffffffffff000#64) +
        (envCtx.symAddr 2 + BitVec.ofInt 64 0 &&& 0xfff#64) = pl.symAddr "__libc" := by
    rw [page_mask_add_lo12, hSymLibc]; bv_omega
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) (wpBlockTerm_args_eq
    (args2 :=
      [.int .w64 (selfMask.zeroExtend 64),
       .int .w64 (fullMask.zeroExtend 64),
       .int .w64 (pl.symAddr "__libc"),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)])
    (by
      conv =>
        lhs
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hself_eq, hfull_eq, hlibc_eq]) ?_))
  -- Reassemble vacated `[ptr - 4 .. ptr)` header and expose `g.availMask` / `g.freedMask`:
  have hre_hdr :
      (ptsToU16 (ptr - 2#64) .full 0#16 ∗
        ptsToU8 (ptr - 3#64) .full 0xff#8 ∗
        ptsToU8 (ptr - 4#64) .full 0#8) =
      ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) := by
    rw [← vacated_ibHdr_reassemble ptr]; ac_rfl
  obtain ⟨MetaRest, hmeta_split⟩ : ∃ R,
      groupMetaOnlySep g = (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ R) := by
    refine ⟨ptsToU64 g.metaAddr .full g.prevMeta ∗
      ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages), ?_⟩
    unfold groupMetaOnlySep; ac_rfl
  let VacPre : SepProp :=
    ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
    ghostNatMapAuth γ st.allocTable ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSepAt vg pl st physB slotsB ∗
    ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    ptsToUninit ptr req ∗
    activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
    groupHdrOnlySep g ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F
  refine Entails.trans
    (Q := ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ MetaRest ∗ VacPre)
    (by
      dsimp only [VacPre]
      rw [← hre_hdr, hmeta_split]
      sep_perm) ?_
  -- Block 39 (`+0x228 .. +0x238`): load `freedMask` and `availMask`, verify slot not already free -> Block 41
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[39]) rfl ?_
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u32_erased (addr := g.metaAddr + 28#64) (dq := .full) (v := g.freedMask) rfl ?_)
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u32_erased (addr := g.metaAddr + 24#64) (dq := .full) (v := g.availMask) rfl ?_)
  v4_pure
  have htst0 : selfMask &&& (g.availMask ||| g.freedMask) = 0#32 :=
    self_and_or_mask_zero hidx_lt32 hsf.avail_false hsf.freed_false
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
    (by
      simp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some,
        trunc32_zext64, htst0, beq_self_eq_true])
    (wpBlockTerm_args_eq
      (args2 :=
        [.int .w64 ((g.availMask ||| g.freedMask).zeroExtend 64),
         .int .w64 (g.freedMask.zeroExtend 64),
         .int .w64 (selfMask.zeroExtend 64),
         .int .w64 (fullMask.zeroExtend 64),
         .int .w64 (pl.symAddr "__libc"),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)])
      rfl ?_))
  -- Helper to hand off to `hcont50`:
  have hgo50 :
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ MetaRest ∗ VacPre) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 50
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)] := by
    refine Entails.trans ?_ hcont50
    dsimp only [VacPre]; rw [hmeta_split]; sep_perm
  -- Block 41 (`+0x248`): `freedMask == 0` -> Block 50, else Block 42
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[41]) rfl ?_
  v4_pure
  by_cases hfm0 : g.freedMask = 0#32
  · refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some,
            trunc32_zext64, hfm0, beq_self_eq_true])
      (wpBlockTerm_args_eq (args2 := [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)]) rfl ?_))
    exact Entails.trans (by sep_perm) hgo50
  · refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some,
            trunc32_zext64, beq_false_of_ne hfm0])
      (wpBlockTerm_args_eq
        (args2 :=
          [.int .w64 ((g.availMask ||| g.freedMask).zeroExtend 64),
           .int .w64 (g.freedMask.zeroExtend 64),
           .int .w64 (selfMask.zeroExtend 64),
           .int .w64 (fullMask.zeroExtend 64),
           .int .w64 (pl.symAddr "__libc"),
           .int .w64 g.metaAddr,
           .int .w64 (BitVec.ofNat 64 idx)])
        rfl ?_))
    -- Block 42 (`+0x24c .. +0x254`): `(1 << idx) + (availMask | freedMask) == fullMask` -> Block 50, else Block 43
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[42]) rfl ?_
    v4_pure
    by_cases hall : selfMask + (g.availMask ||| g.freedMask) = fullMask
    · refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some,
              trunc32_zext64, hall, beq_self_eq_true])
        (wpBlockTerm_args_eq (args2 := [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)]) rfl ?_))
      exact Entails.trans (by sep_perm) hgo50
    · refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some,
              trunc32_zext64, beq_false_of_ne hall])
        (wpBlockTerm_args_eq
          (args2 :=
            [.int .w64 (g.freedMask.zeroExtend 64),
             .int .w64 (selfMask.zeroExtend 64),
             .int .w64 (fullMask.zeroExtend 64),
             .int .w64 (pl.symAddr "__libc"),
             .int .w64 g.metaAddr,
             .int .w64 (BitVec.ofNat 64 idx)])
          rfl ?_))
      -- Block 43 (`+0x258 .. +0x264`): load `[__libc + 3] = 0#8`, compute `fm2 = selfMask + freedMask`, branch to Block 48
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[43]) rfl ?_
      v4_pure
      refine Entails.trans (by dsimp only [VacPre]; sep_perm)
        (ShallowHelpers.wpOps_load_u8_erased (addr := pl.symAddr "__libc" + 3#64) (dq := .discarded) (v := 0#8) rfl ?_)
      v4_pure
      let fm2 : BitVec 32 := g.freedMask ||| selfMask
      have hfm2_eq : BitVec.truncate 32 (selfMask.zeroExtend 64) +
          BitVec.truncate 32 (g.freedMask.zeroExtend 64) = fm2 := by
        rw [trunc32_zext64, trunc32_zext64]
        exact self_add_fm_eq_or hidx_lt32 hsf.freed_false
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) rfl
        (wpBlockTerm_args_eq
          (args2 := [.int .w64 (fm2.zeroExtend 64), .int .w64 g.metaAddr])
          (by
            conv =>
              lhs
              dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]
              rw [hfm2_eq]) ?_))
      -- Pure fast-path invariant & postcondition facts (`st -> st1 -> st2`):
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
      obtain ⟨hvac, htbl1, hphys1⟩ := Pure.vacateUserAlloc_inv (vacatedHdr3 off) hinv hgPos hidx hsl
      let g1 : Pure.GroupDesc := st1.groups[gPos]'hvac.1
      let g1_def : Pure.GroupDesc := { g with slots := g.slots.set idx (.free (some (vacatedHdr3 off))) }
      have hst1_eq : st1 = { st with groups := st.groups.set gPos g1_def } := by
        dsimp only [st1, Pure.vacateSlotState, g, g1_def]; rw [List.getElem?_eq_getElem hgPos]
      have hg1_eq : g1 = g1_def := by
        have hgrps : st1.groups = st.groups.set gPos g1_def := by rw [hst1_eq]
        have hidx_eq : ∀ {α} {l1 l2 : List α} (h : l1 = l2) {i} (h1 : i < l1.length) (h2 : i < l2.length),
            l1[i]'h1 = l2[i]'h2 := by intro _ _ _ h _ _ _; subst h; rfl
        have hlen : gPos < (st.groups.set gPos g1_def).length := by simpa using hgPos
        exact (hidx_eq hgrps hvac.1 hlen).trans (List.getElem_set_self hlen)
      have hma1 : st1.metaAreas = st.metaAreas := by rw [hst1_eq]
      have hg1_meta : g1.metaAddr = g.metaAddr := by rw [hg1_eq]
      have hg1_av : g1.availMask = g.availMask := by rw [hg1_eq]
      have hg1_fm : g1.freedMask = g.freedMask := by rw [hg1_eq]
      have hg1_sc : g1.sc = g.sc := by rw [hg1_eq]
      have hg1_mp : g1.mapPages = g.mapPages := by rw [hg1_eq]
      have hg1_last : g1.lastIdx = g.lastIdx := by rw [hg1_eq]
      obtain ⟨hsc_in_ring, href0⟩ := vacated_fastpath_in_ring hinv hgPos hidx hsl hvac hfm0
      obtain ⟨hinv2, htbl2, hma2, _, _, hphys2⟩ := Pure.markVacatedSlotFreed_inv hvac hsc_in_ring
      let st2 := Pure.markVacatedSlotFreedState st1 gPos idx
      let g2 : Pure.GroupDesc := { g1 with freedMask := fm2 }
      have hst2_eq : st2 = { st1 with groups := st1.groups.set gPos g2 } := by
        have hg2_fm : { g1 with freedMask := g1.freedMask ||| (1#32 <<< idx) } = g2 := by
          dsimp only [g2, fm2, selfMask]; rw [hg1_fm]
        dsimp only [st2, Pure.markVacatedSlotFreedState]
        rw [List.getElem?_eq_getElem hvac.1]
        dsimp only
        exact congrArg (fun x => { st1 with groups := st1.groups.set gPos x }) hg2_fm
      have hmeta2 :
          allocMetaStateSepAt vg pl st1 physB slotsB =
          allocMetaStateSepAt vg pl st2 physB slotsB := by
        rw [hst2_eq]
        exact allocMetaStateSepAt_set_group pl st1 gPos g2 hvac.1 rfl rfl _ _
      let GRest : SepProp := sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))
      have hsplit_g1 : sepList (groupSepAt vg) st1.groups =
          (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            groupMetaNonMasksSepAt vg g1 ∗ GRest) := by
        have hg1_masks : groupSepAt vg g1 =
            (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              groupMetaNonMasksSepAt vg g1) := by
          have hself : g1 = { g1 with availMask := g.availMask, freedMask := g.freedMask } := by
            rw [← hg1_av, ← hg1_fm]
          conv => lhs; rw [hself]
          rw [groupSepAt_eq_masks, hg1_meta]
        rw [sepList_extract (groupSepAt vg) st1.groups gPos hvac.1]
        change (groupSepAt vg g1 ∗ GRest) = _
        rw [hg1_masks]; ac_rfl
      have hgrp2 :
          (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            ptsToU32 (g.metaAddr + 28#64) .full fm2 ∗
            groupMetaNonMasksSepAt vg g1 ∗ GRest) = sepList (groupSepAt vg) st2.groups := by
        have hg2_masks : groupSepAt vg g2 =
            (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              ptsToU32 (g.metaAddr + 28#64) .full fm2 ∗
              groupMetaNonMasksSepAt vg g1) := by
          have hg2_eq : g2 = { g1 with availMask := g.availMask, freedMask := fm2 } := by
            dsimp only [g2]; rw [← hg1_av]
          rw [hg2_eq, groupSepAt_eq_masks, hg1_meta]
        have h1 : (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            ptsToU32 (g.metaAddr + 28#64) .full fm2 ∗
            groupMetaNonMasksSepAt vg g1 ∗ GRest) = (groupSepAt vg g2 ∗ GRest) := by
          rw [hg2_masks]; ac_rfl
        rw [h1, show st2.groups = st1.groups.set gPos g2 by rw [hst2_eq]]
        exact sepList_set (groupSepAt vg) st1.groups gPos hvac.1 g2
      have hnall : (1#32 <<< idx) + (g1.freedMask ||| g1.availMask) ≠
          Pure.fullSlotMask32 g1.lastIdx := by
        rw [hg1_fm, hg1_av, hg1_last, BitVec.or_comm]
        exact hall
      obtain ⟨his_af, _, hnot_mmap, hlast_ne0, _, hno39⟩ := vacated_not_allfree_props hvac hnall
      have hpost2 : FreeBlockOpenPost st gPos idx allocId req off st2 0 := by
        have hmp_cnt : (st2.groups.filter (fun x => decide (0 < x.mapPages))).length +
            (if 0 < 0 then 1 else 0) =
            (st.groups.filter (fun x => decide (0 < x.mapPages))).length := by
          have hc2 : (st2.groups.filter (fun x => decide (0 < x.mapPages))).length =
              (st1.groups.filter (fun x => decide (0 < x.mapPages))).length := by
            rw [show st2.groups = st1.groups.set gPos g2 by rw [hst2_eq]]
            exact filter_length_set_eq st1.groups hvac.1 g2 _ rfl
          have hc1 : (st1.groups.filter (fun x => decide (0 < x.mapPages))).length =
              (st.groups.filter (fun x => decide (0 < x.mapPages))).length := by
            rw [show st1.groups = st.groups.set gPos g1_def by rw [hst1_eq]]
            exact filter_length_set_eq st.groups hgPos g1_def _ rfl
          simp [hc2, hc1]
        refine {
          hgPos := hgPos
          inv := hinv2
          pool_inv := fun hp0 => by
            have hp1 := (Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hp0 hgPos hidx hsl).1
            dsimp only [st2]; rw [markVacatedSlotFreedState_eq_freeSlotInGroupState]
            exact (Pure.PoolStructInv_freeSlotInGroup_notAllFree hp1 hvac.1 his_af).1
          allocTable_eq := htbl2.trans htbl1
          meta_next := ⟨by rw [hma2, hma1], by rw [hst2_eq, hst1_eq]⟩
          meta_budget_eq := by rw [hst2_eq, hst1_eq]; simp [List.length_set]
          vac_counts_sub := ⟨UserAllocCountsEq_markVacatedSlotFreed st1 gPos idx,
            GroupsSubPreserved_markVacatedSlotFreed st1 gPos idx⟩
          phys_sum := by rw [Nat.zero_mul, Nat.add_zero, hphys2, hphys1]
          mapped_count_eq := hmp_cnt
          mmap_and_refund := ⟨fun h63 => absurd (hg1_sc.trans h63) hnot_mmap, by rw [href0]; omega⟩
          singleton_short_unmap := fun h => absurd (hg1_last.trans h.2.1) hlast_ne0
          large_last_unmap := fun hp0 ⟨h39, h48, huac1⟩ => by
            exfalso
            change 39 ≤ g.sc at h39
            change g.sc < 48 at h48
            change g.userAllocCount = 1 at huac1
            have hp1 := (Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hp0 hgPos hidx hsl).1
            have hmp_pos : 0 < g.mapPages := by
              cases hmp : g.mapPages with
              | zero => have := hp0.nested_sc_bound g hg_mem hmp; omega
              | succ _ => omega
            have huac0 : g1.userAllocCount = 0 := by
              have hc := userAllocCount_set_free_of_userAlloc (some (vacatedHdr3 off)) hidx hsl
              change ((g.slots.set idx (.free (some (vacatedHdr3 off)))).map
                Pure.slotUserAllocCount).sum + 1 = (g.slots.map Pure.slotUserAllocCount).sum at hc
              rw [hg1_eq]; dsimp only [g1_def, Pure.GroupDesc.userAllocCount]
              change ((g.slots.set idx (.free (some (vacatedHdr3 off)))).map
                Pure.slotUserAllocCount).sum = 0
              change (g.slots.map Pure.slotUserAllocCount).sum = 1 at huac1
              omega
            exact hno39 0 (hp1.toInFlight 0)
              ⟨hg1_sc ▸ h39, hg1_sc ▸ h48, hg1_mp ▸ hmp_pos, huac0⟩
          unmapped_erased := fun hpos => absurd hpos (Nat.lt_irrefl 0)
        }
      -- Block 48 (`+0x290`): fire `vacateSlot_state_bupd` via `ErasedSteps.wpOps_cons_store_bupd_erased`, store `fm2` at `[meta + 28]`, jump to Block 47
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[48]) rfl ?_
      v4_pure
      let F_const : SepProp :=
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F
      refine ErasedSteps.wpOps_cons_store_bupd_erased _ _ _ _ _ _ _ _ _ _ _
        (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          groupMetaNonMasksSepAt vg g1 ∗ GRest ∗
          ghostNatMapAuth γ st1.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
          allocMetaStateSepAt vg pl st2 physB slotsB ∗ F_const)
        (g.metaAddr + 28#64) rfl ?_ ?_
      · have hbupd := vacateSlot_state_bupd (vg := vg) (γ := γ) (pl := pl) (info := info)
          (retiredIds := retiredIds) (physB := physB) (slotsB := slotsB)
          hgPos hidx hsf.fit_stride hstr64 hptr htbl1
        dsimp only at hbupd
        refine Entails.trans
          (Q := (ghostNatMapAuth γ st.allocTable ∗
              ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
              sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
              allocMetaStateSepAt vg pl st physB slotsB ∗
              ptsTo (ptr - 4#64) .full ([0#8, 0xff#8] ++ leBytes16 0#16) ∗
              activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
              ptsToUninit ptr req ∗
              activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
              groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
              sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
              sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗ F_const)
          (by dsimp only [F_const]; rw [hmeta_split]; sep_perm) ?_
        refine Entails.trans (bupd_left_ff hbupd)
          (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _)))
        dsimp only [st1] at hsplit_g1 hmeta2 ⊢
        rw [hsplit_g1, hmeta2]
        refine Entails.trans
          (Q := ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              groupMetaNonMasksSepAt vg g1 ∗ GRest ∗
              ghostNatMapAuth γ st1.allocTable ∗
              sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
              allocMetaStateSepAt vg pl st2 physB slotsB ∗ F_const))
          (by sep_perm) ?_
        exact bupd_left_ff (ptsToU32_to_uninit_bupd (g.metaAddr + 28#64) g.freedMask)
      have hval_enc :
          ptsTo (g.metaAddr + 28#64) .full
            (Val.encodeLE .w32 (envGet
              [.int .w32 (BitVec.truncate 32 (fm2.zeroExtend 64)),
               .int .w64 (g.metaAddr + 28#64),
               .int .w64 28#64,
               .int .w64 g.metaAddr,
               .int .w64 (fm2.zeroExtend 64)] 0)) =
          ptsToU32 (g.metaAddr + 28#64) .full fm2 := by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          trunc32_zext64, Val.encodeLE, Val.asInt]
        rfl
      rw [hval_enc]
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
      -- Block 47 (`+0x280`): `ret []`
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[47]) rfl ?_
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_erased (A := arm64V4Arch) ?_)
      refine Entails.trans ?_ hRet
      have hout2 :
          (ghostNatMapAuth γ st2.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            allocMetaStateSepAt vg pl st2 physB slotsB ∗
            sepList (groupSepAt vg) st2.groups) ⊢
          freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB := by
        unfold freeBlockSlotOpenPostSepAt
        refine Entails.trans ?_ (sepExists_intro _ st2)
        refine Entails.trans ?_ (sepExists_intro _ 0)
        simp only [Nat.zero_mul, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
        exact pure_sepConj_intro_left hpost2 Entails.rfl
      refine Entails.trans
        (Q := (ghostNatMapAuth γ st2.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            allocMetaStateSepAt vg pl st2 physB slotsB ∗
            (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              ptsToU32 (g.metaAddr + 28#64) .full fm2 ∗
              groupMetaNonMasksSepAt vg g1 ∗ GRest)) ∗
          (ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F))
        (by rw [htbl2]; dsimp only [F_const]; sep_perm) ?_
      rw [hgrp2]
      exact sepConj_mono_left _ hout2

end

end VerifiedLibraries.Mallocng
