/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.FreeFast
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFree
public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
public import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# `__libc_free` Slow-Path Verification & `nontrivial_free` Call Lift (`FreeBase`)

Provides the pure physical-refund and open-pool conservation lemmas, the `AbiCallOk` wrapper
`nontrivial_free_call_ok` around `nontrivial_free_sym_ok` (`stackNeed := 1568`), ProofLib V4
callee specifications (`nontrivialFreeBupdV4Spec`, `unlockNoopV4Spec`, `errnoLocationV4Spec`,
`munmapVmaExactV4Spec`), and the ProofLib V4 slow-path proof `wp_libc_free_slow_50_at`
(blocks `50 -> 51 -> (47 | 52 -> 47)` of `libcFreeV4Fn`: `__libc.need_locks == 0`,
`nontrivial_free`, `__unlock`, conditional `___errno_location` + `munmap` + `errno` save/restore).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust
open ProofLib.V4
open ProofLib.Arm64.V4
open AtomSep.ABI.V2

private theorem pageAlignUp_mul_4096_free (k : Nat) : Arm64.pageAlignUp (k * 4096) = k * 4096 := by
  unfold Arm64.pageAlignUp PAGE_SIZE; omega

private theorem errnoOwn_intro_free (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private theorem filter_mp_zero_of_phys_sum_zero {xs : List Pure.GroupDesc}
    (hsum : (xs.map Pure.GroupDesc.physBytes).sum = 0) :
    (xs.filter (fun g => decide (0 < g.mapPages))).length = 0 := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, Pure.GroupDesc.physBytes] at hsum
    have hx0 : ¬(0 < x.mapPages) := by omega
    simp [hx0, ih (by omega)]

private theorem nodup_remove_mid {α : Type} (f : α → Nat) (l1 : List α) (g : α) (l2 : List α)
    (hnd : ((l1 ++ g :: l2).map f).Nodup) :
    ((l1 ++ l2).map f).Nodup ∧ ∀ x ∈ l1 ++ l2, f x ≠ f g := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnd ⊢
    exact ⟨hnd.2, fun x hx heq => hnd.1 (heq ▸ List.mem_map_of_mem hx)⟩
  | cons a tl ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd ⊢
    obtain ⟨hnd_rem, hne_rem⟩ := ih hnd.2
    refine ⟨⟨fun hm => hnd.1 ?_, hnd_rem⟩, fun x hx => ?_⟩
    · rw [List.map_append, List.mem_append] at hm
      rw [List.map_append, List.map_cons, List.mem_append]
      exact hm.elim Or.inl fun h => Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp hx with rfl | htl
      · intro heq; apply hnd.1
        rw [heq, List.map_append, List.map_cons, List.mem_append]
        exact Or.inr List.mem_cons_self
      · exact hne_rem x htl

private theorem groups_phys_and_mapped_split {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    (st.groups.map Pure.GroupDesc.physBytes).sum = Pure.slottedRootPhysUsed st + Pure.mmap63PhysUsed st ∧
    Pure.mappedGroupCount st = Pure.slottedMappedGroupCount st + (st.groups.filter (·.sc == Pure.MMAP_SC)).length := by
  have hwf : ∀ g ∈ st.groups, (g.sc < 48 ∨ g.sc = Pure.MMAP_SC) ∧ (g.sc = Pure.MMAP_SC → 0 < g.mapPages) :=
    fun g hg =>
      let hgw := inv_groups_wf hinv g hg
      ⟨hgw.2.2.2.2.2.2.2.2.1, fun h63 => (hgw.2.2.2.2.2.2.2.2.2.1 h63).2.1⟩
  unfold Pure.slottedRootPhysUsed Pure.mmap63PhysUsed Pure.mappedGroupCount Pure.slottedMappedGroupCount
  generalize st.groups = gs at hwf
  induction gs with
  | nil => simp
  | cons g tl ih =>
    obtain ⟨hsc_or, hmp63⟩ := hwf g List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    rcases hsc_or with h48 | h63
    · have hn63 : (g.sc == Pure.MMAP_SC) = false := by simp [Pure.MMAP_SC]; omega
      by_cases hmp : 0 < g.mapPages <;> simp [h48, hn63, hmp, ih1, ih2] <;> omega
    · have hn48 : ¬ g.sc < 48 := by rw [h63, Pure.MMAP_SC]; decide
      have hb63 : (g.sc == Pure.MMAP_SC) = true := by simp [h63]
      have hmp := hmp63 h63
      simp [hn48, hb63, hmp, ih1, ih2]; omega

private theorem mmap63_len_eq_userAllocCount {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st) :
    (st.groups.filter (·.sc == Pure.MMAP_SC)).length = Pure.mmap63UserAllocCount st := by
  have hle1 : (st.groups.filter (·.sc == Pure.MMAP_SC)).length ≤ Pure.mmap63UserAllocCount st := by
    have hfilt : st.groups.filter (·.sc == Pure.MMAP_SC) =
        st.groups.filter (fun g => !g.isAllFree && (g.sc == Pure.MMAP_SC)) := by
      refine List.filter_congr fun g hg => ?_
      by_cases h63 : (g.sc == Pure.MMAP_SC) = true
      · have hsc : g.sc = Pure.MMAP_SC := beq_iff_eq.mp h63
        have hnaf : g.isAllFree = false := by
          cases haf : g.isAllFree with
          | false => rfl
          | true => have hlt39 := (hp.all_free_ring g hg haf).2.2.2.1; rw [hsc, Pure.MMAP_SC] at hlt39; omega
        simp [h63, hnaf]
      · simp [h63]
    rw [hfilt]; exact Pure.nonAllFree_mmap63_groups_length_le hinv
  have hle2 : Pure.mmap63UserAllocCount st ≤ (st.groups.filter (·.sc == Pure.MMAP_SC)).length := by
    have huac_le1 : ∀ g ∈ st.groups.filter (·.sc == Pure.MMAP_SC), g.userAllocCount ≤ 1 := by
      intro g hg
      have hg_mem := (List.mem_filter.mp hg).1
      have h63 : g.sc = Pure.MMAP_SC := beq_iff_eq.mp (List.mem_filter.mp hg).2
      have hgw := inv_groups_wf hinv g hg_mem
      have hli0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 h63).1
      have hsl_len : g.slots.length = 1 := by have := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      unfold Pure.GroupDesc.userAllocCount
      cases hsls : g.slots with
      | nil => simp [hsls] at hsl_len
      | cons s0 rest =>
        simp only [hsls, List.length_cons] at hsl_len
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; cases s0 <;> simp [Pure.slotUserAllocCount]
    unfold Pure.mmap63UserAllocCount
    generalize st.groups.filter (·.sc == Pure.MMAP_SC) = ms at huac_le1
    induction ms with
    | nil => simp
    | cons m tl ih =>
      have hm1 := huac_le1 m List.mem_cons_self
      have htl := ih (fun x hx => huac_le1 x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

private theorem bupd_left_fb {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

private theorem page_mask_add_lo12_fb (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a :=
  pageOf_add_lo12Of a

private theorem trunc32_zext64_fb (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp

private theorem zext64_trunc32_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem zero_or_bv64 (x : BitVec 64) : (0#64 : BitVec 64) ||| x = x := by
  ext i hi; simp

public section

/-! ## 1. Pure Conservation Helpers & `nontrivial_free` `AbiCallOk` Wrapper -/

theorem stepPull_free {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ A ∗ B ∗ R2 :=
  Entails.trans h1 (sepConj_mono_right A h2)

theorem transR_free {P Q R : SepProp} (h1 : Q ⊢ R) (h2 : P ⊢ Q) : P ⊢ R :=
  Entails.trans h2 h1

theorem ReallocStateInvExtra_vacateSlot {st : Pure.MallocngState}
    {gPos idx : Nat} {hdr3 : BitVec 8 × BitVec 16}
    (hgPos : gPos < st.groups.length) (hex : ReallocStateInvExtra st) :
    ReallocStateInvExtra (Pure.vacateSlotState st gPos idx hdr3) := by
  let g := st.groups[gPos]'hgPos
  have hst1 : (Pure.vacateSlotState st gPos idx hdr3).groups =
      st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    unfold Pure.vacateSlotState; rw [List.getElem?_eq_getElem hgPos]
  have hmem : ∀ gx ∈ (Pure.vacateSlotState st gPos idx hdr3).groups,
      gx ∈ st.groups ∨ gx = { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    intro gx hgx; rw [hst1] at hgx
    rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
    · exact Or.inl hm
    · exact Or.inr rfl
  refine ⟨fun gx hgx h0 => ?_, fun gx hgx h48 hl0 hmp => ?_, fun gx hgx h48 => ?_⟩
  · rcases hmem gx hgx with hm | rfl
    · exact hex.1 gx hm h0
    · exact hex.1 g (List.getElem_mem hgPos) h0
  · rcases hmem gx hgx with hm | rfl
    · exact hex.2.1 gx hm h48 hl0 hmp
    · exact hex.2.1 g (List.getElem_mem hgPos) h48 hl0 hmp
  · rcases hmem gx hgx with hm | rfl
    · exact hex.2.2 gx hm h48
    · exact hex.2.2 g (List.getElem_mem hgPos) h48

/-- Any `.userAlloc allocId req off` slot freed through `nontrivial_free` unmaps at least
    `Pure.freePhysRefund req` physical bytes (`0` for `req < MMAP_THRESHOLD`, and
    `pageAlignUp (req + 20) ≤ mapPages * 4096` for `sc = MMAP_SC`). -/
theorem freePhysRefund_le_unmap {st : Pure.MallocngState}
    {gPos idx allocId req off unmapPages : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hmm : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      unmapPages = (st.groups[gPos]'hgPos).mapPages) :
    Pure.freePhysRefund req ≤ unmapPages * 4096 := by
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · unfold Pure.freePhysRefund; simp [hlt]
  · have hge : Pure.MMAP_THRESHOLD ≤ req := by omega
    let g := st.groups[gPos]'hgPos
    have hgw : Pure.GroupWf st g := inv_groups_wf hinv g (List.getElem_mem hgPos)
    have hw_slot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    rw [hsl] at hw_slot
    have h63 : g.sc = Pure.MMAP_SC := hw_slot.2.2.2.2.1 hge
    have hunm : unmapPages = g.mapPages := hmm h63
    have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
    have hfit : 16 * off + req + 4 ≤ g.stride := hsf.fit_stride
    have hstr : g.stride = g.mapPages * 4096 - 16 := by
      change Pure.groupStride g.sc g.lastIdx g.mapPages = _
      rw [h63, Pure.groupStride_mmap]
    have hreq20 : req + 20 ≤ unmapPages * 4096 := by omega
    unfold Pure.freePhysRefund Arm64.Process.pageAlignUp Obj.pageSize
    simp only [hlt, ↓reduceIte]
    omega

theorem mallocngHeap_intro_free_at {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    (st : Pure.MallocngState) (physAvail slotsAvail physExtra slotsExtra : Nat)
    (retiredIds : List Nat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg) :
    (ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      allocMetaStateSepAt vg pl st (physAvail + physExtra) (slotsAvail + slotsExtra) ∗
      sepList (groupSepAt vg) st.groups) ⊢
    MallocngHeapAt vg γ pl physAvail slotsAvail := by
  unfold MallocngHeapAt allocMetaStateSepAt
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ physExtra)
  refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap⟩ (by sep_frame)

theorem mallocngHeap_intro_free {γ : GName} {pl : LinkPlacement}
    (st : Pure.MallocngState) (physAvail slotsAvail physExtra slotsExtra : Nat)
    (retiredIds : List Nat) (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT) :
    (ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      allocMetaStateSep pl st (physAvail + physExtra) (slotsAvail + slotsExtra) ∗
      sepList groupSep st.groups) ⊢
    MallocngHeap γ pl physAvail slotsAvail := by
  simpa only [MallocngHeapAt_gib64, allocMetaStateSepAt_gib64, groupSepAt_gib64] using
    mallocngHeap_intro_free_at (vg := .gib64) st physAvail slotsAvail physExtra slotsExtra retiredIds hinv hcap

theorem mapped_count_of_sub_erased {gs' gs : List Pure.GroupDesc} {unmapPages : Nat}
    (hnd' : (gs'.map Pure.GroupDesc.groupId).Nodup)
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup)
    (hsub : GroupsSubPreserved gs' gs)
    (hsum : (gs'.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
      (gs.map Pure.GroupDesc.physBytes).sum)
    (herase : 0 < unmapPages →
      ∃ g ∈ gs, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ gs', g'.groupId ≠ g.groupId) :
    (gs'.filter (fun g => decide (0 < g.mapPages))).length +
      (if 0 < unmapPages then 1 else 0) =
      (gs.filter (fun g => decide (0 < g.mapPages))).length := by
  induction gs' generalizing gs with
  | nil =>
    simp only [List.filter_nil, List.length_nil, Nat.zero_add, List.map_nil, List.sum_nil] at hsum ⊢
    by_cases hpos : 0 < unmapPages
    · simp only [hpos, ↓reduceIte]
      obtain ⟨gu, hgu_mem, hgu_mp, hgu_eq, _⟩ := herase hpos
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hgu_mem
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        Pure.GroupDesc.physBytes] at hsum
      have hs1 : (l1.map Pure.GroupDesc.physBytes).sum = 0 := by omega
      have hs2 : (l2.map Pure.GroupDesc.physBytes).sum = 0 := by omega
      simp only [List.filter_append, List.filter_cons, hgu_mp, decide_true, ↓reduceIte,
        List.length_append, List.length_cons,
        filter_mp_zero_of_phys_sum_zero hs1, filter_mp_zero_of_phys_sum_zero hs2]
    · have hz : unmapPages = 0 := by omega
      subst hz; simp only [Nat.lt_irrefl, ↓reduceIte]
      exact (filter_mp_zero_of_phys_sum_zero hsum.symm).symm
  | cons g' tl' ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd'
    obtain ⟨hg'_notin, hnd_tl'⟩ := hnd'
    obtain ⟨g, hg_mem, hg_id, _, _, hg_mp, _, _, _⟩ := hsub g' List.mem_cons_self
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hg_mem
    obtain ⟨hnd_rem, _⟩ := nodup_remove_mid Pure.GroupDesc.groupId l1 g l2 hnd
    have hsub_rem : GroupsSubPreserved tl' (l1 ++ l2) := fun x' hx' => by
      obtain ⟨x, hx_mem, hx_pres⟩ := hsub x' (List.mem_cons_of_mem _ hx')
      rw [List.mem_append] at hx_mem
      rcases hx_mem with h1 | hcons
      · exact ⟨x, List.mem_append_left l2 h1, hx_pres⟩
      · rcases List.mem_cons.mp hcons with rfl | h2
        · exfalso; apply hg'_notin
          rw [hg_id, ← hx_pres.1]; exact List.mem_map_of_mem hx'
        · exact ⟨x, List.mem_append_right l1 h2, hx_pres⟩
    have hsum_rem : (tl'.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
        ((l1 ++ l2).map Pure.GroupDesc.physBytes).sum := by
      have hpb : g'.physBytes = g.physBytes := by simp [Pure.GroupDesc.physBytes, hg_mp]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hsum ⊢
      omega
    have herase_rem : 0 < unmapPages → ∃ gu ∈ l1 ++ l2,
        0 < gu.mapPages ∧ unmapPages = gu.mapPages ∧ ∀ y' ∈ tl', y'.groupId ≠ gu.groupId := by
      intro hpos
      obtain ⟨gu, hgu_mem, hgu_mp, hgu_eq, hgu_ne⟩ := herase hpos
      have hgu_in : gu ∈ l1 ++ l2 := by
        rw [List.mem_append] at hgu_mem ⊢
        rcases hgu_mem with h1 | hcons
        · exact Or.inl h1
        · rcases List.mem_cons.mp hcons with rfl | h2
          · exact absurd hg_id (hgu_ne g' List.mem_cons_self)
          · exact Or.inr h2
      exact ⟨gu, hgu_in, hgu_mp, hgu_eq, fun y' hy' => hgu_ne y' (List.mem_cons_of_mem _ hy')⟩
    have hih := ih hnd_tl' hnd_rem hsub_rem hsum_rem herase_rem
    simp only [List.filter_cons, List.filter_append, List.length_append, hg_mp] at hih ⊢
    by_cases hmp : 0 < g.mapPages <;>
      simp only [hmp, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

/-- Pure postcondition facts returned by `nontrivial_free(g0.metaAddr, idx)` on vacated state `st`. -/
structure NontrivialFreeCallPost (st : Pure.MallocngState) (g0 : Pure.GroupDesc)
    (st' : Pure.MallocngState) (unmapPages : Nat) : Prop where
  inv : Pure.MallocngStateInv st'
  pool_inv : Pure.PoolStructInv st → Pure.PoolStructInv st'
  allocTable_eq : st'.allocTable = st.allocTable
  meta_len : st'.metaAreas.length = st.metaAreas.length
  counts_eq : UserAllocCountsEq st' st
  next_avail : st'.nextGroupId = st.nextGroupId ∧ st'.availMetaCount = st.availMetaCount
  groups_ring_len :
    st'.groups.length + st'.freeMetaRing.length = st.groups.length + st.freeMetaRing.length
  sub_preserved : GroupsSubPreserved st'.groups st.groups
  phys_sum :
    (st'.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
      (st.groups.map Pure.GroupDesc.physBytes).sum
  mmap_unmap : g0.sc = Pure.MMAP_SC →
    unmapPages = g0.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g0.groupId
  singleton_short_unmap :
    g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc →
      unmapPages = g0.mapPages
  large_last_unmap :
    Pure.PoolStructInv st →
      39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0 →
      unmapPages = g0.mapPages
  unmapped_erased :
    0 < unmapPages →
      ∃ g ∈ st.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧
        ∀ g' ∈ st'.groups, g'.groupId ≠ g.groupId

/-- `VaGranularity`-parameterized `AbiSpec` wrapper for `nontrivial_free(g, i)` (`stackNeed := 1568`). -/
@[expose] def nontrivialFreeSpecAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (gPos idx physB slotsB : Nat) (hvac : Pure.VacatedSlotState st gPos idx) : AbiSpec where
  stackNeed := 1568
  pre := fun rb =>
    ⌜rb.x0 = (st.groups[gPos]'hvac.1).metaAddr ∧
      rb.x1.truncate 32 = BitVec.ofNat 32 idx⌝ ∗
    allocMetaStateSepAt vg pl st physB slotsB ∗
    sepList (groupSepAt vg) st.groups
  post := fun _rb rb' =>
    ∃ₛ (st' : Pure.MallocngState) (unmapPages : Nat),
      ⌜NontrivialFreeCallPost st (st.groups[gPos]'hvac.1) st' unmapPages⌝ ∗
      nontrivialFreeUnmapPayloadAt vg unmapPages rb'.x0 rb'.x1 ∗
      allocMetaStateSepAt vg pl st' physB slotsB ∗
      sepList (groupSepAt vg) st'.groups

abbrev nontrivialFreeSpec (pl : LinkPlacement) (st : Pure.MallocngState)
    (gPos idx physB slotsB : Nat) (hvac : Pure.VacatedSlotState st gPos idx) : AbiSpec :=
  nontrivialFreeSpecAt .gib64 pl st gPos idx physB slotsB hvac

#derive_abi_frames nontrivialFreeSpecAt

#derive_abi_frames nontrivialFreeSpec

/-- Lifts `nontrivial_free_sym_ok` (`stackRem := 1536`) into `AbiCallOk` (`stackNeed := 1568`) at `vg`. -/
theorem nontrivial_free_call_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {st : Pure.MallocngState} {gPos idx physB slotsB : Nat}
    (hpl : MallocngPlacement pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx) :
    AbiCallOk onExit (pl.symAddr "nontrivial_free") ctx
      (nontrivialFreeSpecAt vg pl st gPos idx physB slotsB hvac) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [nontrivialFreeSpecAt]
  apply Reaches.assert_pure
    (φ := (rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr ∧
      rb0.x1.truncate 32 = BitVec.ofNat 32 idx) ∧ 1568 ≤ rb0.sp.toNat)
    (by unfold StackBelow; sep_frame)
  rintro ⟨⟨hx0, hx1⟩, hsp_bound⟩
  have hpre :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1568 ∗
        (⌜rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr ∧
          rb0.x1.truncate 32 = BitVec.ofNat 32 idx⌝ ∗
          allocMetaStateSepAt vg pl st physB slotsB ∗ sepList (groupSepAt vg) st.groups)) ⊢
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (1536 + 32)) (1536 + 32) ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗ sepList (groupSepAt vg) st.groups) := by
    unfold StackBelow
    change (ctx ∗ regsOwn rb0 ∗ (⌜1568 ≤ rb0.sp.toNat⌝ ∗ ptsToUninit (rb0.sp - 1568#64) 1568) ∗ _) ⊢
      (ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 1568#64) 1568 ∗ _)
    sep_frame
  refine Reaches.mono_post ?_
    (Reaches.mono_pre hpre
      (nontrivial_free_sym_ok (vg := vg) (stackRem := 1536) hpl hcode_nf hsc_ro hvac hsp0
        (by omega) (Nat.le_refl 1536) hx0 hx1))
  intro pc; unfold nontrivialFreeRetPostAt; refine sepConj_mono_right _ ?_
  refine sepExists_elim fun rb' => sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
  apply pure_sepConj_elim_left
  rintro ⟨hcs,
    hinv', hpool', htbl', hma', hsl', hm63', hsla', hngid', hamc', hlen', _hlast0',
    hsub', hphys', hmm', hsing', h39', herase'⟩
  have hnf_post : NontrivialFreeCallPost st (st.groups[gPos]'hvac.1) st' unmapPages :=
    ⟨hinv', hpool', htbl', hma', ⟨hsl', hm63', hsla'⟩, ⟨hngid', hamc'⟩,
      hlen', hsub', hphys', hmm', hsing', h39', herase'⟩
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs ?_
  have hstk : ptsToUninit (rb0.sp - BitVec.ofNat 64 (1536 + 32)) (1536 + 32) ⊢ StackBelow rb0.sp 1568 :=
    pure_sepConj_intro_left hsp_bound Entails.rfl
  have hbody :
      (nontrivialFreeUnmapPayloadAt vg unmapPages rb'.x0 rb'.x1 ∗
        allocMetaStateSepAt vg pl st' physB slotsB ∗ sepList (groupSepAt vg) st'.groups) ⊢
      (∃ₛ (s : Pure.MallocngState) (u : Nat),
        ⌜NontrivialFreeCallPost st (st.groups[gPos]'hvac.1) s u⌝ ∗
        nontrivialFreeUnmapPayloadAt vg u rb'.x0 rb'.x1 ∗
        allocMetaStateSepAt vg pl s physB slotsB ∗ sepList (groupSepAt vg) s.groups) := by
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ unmapPages)
    exact pure_sepConj_intro_left hnf_post Entails.rfl
  exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn rb') (sepConj_mono hstk hbody))

theorem nontrivial_free_call_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {st : Pure.MallocngState} {gPos idx physB slotsB : Nat}
    (hpl : MallocngPlacement pl) (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx) :
    AbiCallOk onExit (pl.symAddr "nontrivial_free") ctx
      (nontrivialFreeSpec pl st gPos idx physB slotsB hvac) :=
  nontrivial_free_call_ok_at (vg := .gib64) hpl hcode_nf hsc_ro hvac

theorem freeBlockOpenPost_of_nontrivialFree
    {st st' : Pure.MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hvac : Pure.VacatedSlotState (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)) gPos idx)
    (htbl1 : (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).allocTable =
      fun k' => if k' = allocId then some [] else st.allocTable k')
    (hphys1 : ((Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum)
    (hma1 : (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).metaAreas = st.metaAreas)
    (hnf : NontrivialFreeCallPost (Pure.vacateSlotState st gPos idx (vacatedHdr3 off))
      ((Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).groups[gPos]'hvac.1) st' unmapPages) :
    FreeBlockOpenPost st gPos idx allocId req off st' unmapPages := by
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  let g0 := st.groups[gPos]'hgPos
  let g1_def : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) }
  have hst1_grps : st1.groups = st.groups.set gPos g1_def := by
    dsimp only [st1, Pure.vacateSlotState, g0, g1_def]; rw [List.getElem?_eq_getElem hgPos]
  obtain ⟨h1_len, hg1_sc, hg1_last, hg1_mp, hg1_stride, hg1_uac,
    hst1_ngid, hst1_amc, hst1_glen, hst1_ring, hst1_pool⟩ :=
    vacateSlot_group_props (vacatedHdr3 off) hgPos hidx hsl
  have hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup :=
    hnf.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnd0 : (st.groups.map Pure.GroupDesc.groupId).Nodup :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnd1 : (st1.groups.map Pure.GroupDesc.groupId).Nodup := by
    have hmap_eq : st1.groups.map Pure.GroupDesc.groupId = st.groups.map Pure.GroupDesc.groupId := by
      rw [hst1_grps, List.map_set]
      have hid : g1_def.groupId = (st.groups.map Pure.GroupDesc.groupId)[gPos]'(by simp [hgPos]) := by
        simp [g1_def, g0]
      rw [hid, List.set_getElem_self]
    rwa [hmap_eq]
  have hmp_cnt1 := mapped_count_of_sub_erased hnd' hnd1 hnf.sub_preserved hnf.phys_sum hnf.unmapped_erased
  have hmp_cnt0 : (st1.groups.filter (fun g => decide (0 < g.mapPages))).length =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length := by
    rw [hst1_grps]; exact filter_length_set_eq st.groups hgPos g1_def _ rfl
  have hg1_id : (st1.groups[gPos]'hvac.1).groupId = (st.groups[gPos]'hgPos).groupId := by
    simp [st1, Pure.vacateSlotState, hgPos]
  have hmmap0 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      unmapPages = (st.groups[gPos]'hgPos).mapPages ∧
      ∀ g' ∈ st'.groups, g'.groupId ≠ (st.groups[gPos]'hgPos).groupId :=
    fun h63 =>
      let ⟨hu, hne⟩ := hnf.mmap_unmap (hg1_sc.trans h63)
      ⟨hu.trans hg1_mp, fun g' hg' heq => hne g' hg' (heq.trans hg1_id.symm)⟩
  refine {
    hgPos := hgPos
    inv := hnf.inv
    pool_inv := fun hp0 => hnf.pool_inv (hst1_pool hp0)
    allocTable_eq := hnf.allocTable_eq.trans htbl1
    meta_next := ⟨hnf.meta_len.trans (congrArg List.length hma1), hnf.next_avail.1.trans hst1_ngid⟩
    meta_budget_eq := by
      have hlen := hnf.groups_ring_len
      have hav := hnf.next_avail.2
      dsimp only [st1] at *
      rw [hst1_ring, hst1_amc, hst1_glen] at *
      omega
    vac_counts_sub := ⟨hnf.counts_eq, hnf.sub_preserved⟩
    phys_sum := hnf.phys_sum.trans hphys1
    mapped_count_eq := hmp_cnt1.trans hmp_cnt0
    mmap_and_refund := ⟨hmmap0, freePhysRefund_le_unmap hinv hgPos hidx hsl (fun h63 => (hmmap0 h63).1)⟩
    singleton_short_unmap := fun ⟨h48, hl0, hmp, hstr⟩ =>
      (hnf.singleton_short_unmap
        ⟨hg1_sc.symm ▸ h48, hg1_last.symm ▸ hl0, hg1_mp.symm ▸ hmp,
          by rw [hg1_stride, hg1_sc]; exact hstr⟩).trans hg1_mp
    large_last_unmap := fun hp0 ⟨h39, h48, huac1⟩ => by
      have hmp_pos : 0 < (st.groups[gPos]'hgPos).mapPages := by
        cases hmp : (st.groups[gPos]'hgPos).mapPages with
        | zero => have := hp0.nested_sc_bound _ (List.getElem_mem hgPos) hmp; omega
        | succ _ => omega
      refine ⟨hmp_pos, (hnf.large_last_unmap (hst1_pool hp0)
        ⟨hg1_sc.symm ▸ h39, hg1_sc.symm ▸ h48, hg1_mp.symm ▸ hmp_pos, ?_⟩).trans hg1_mp⟩
      have huac_eq :
          ((Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).groups[gPos]'hvac.1).userAllocCount + 1 =
            (st.groups[gPos]'hgPos).userAllocCount := hg1_uac
      omega
    unmapped_erased := hnf.unmapped_erased
  }

/-- Group-header correspondence preserving `(groupId, sc, lastIdx, mapPages, stride, parentSlot)`. -/
@[expose] def GroupMetaEq (g' g : Pure.GroupDesc) : Prop :=
  g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧ g'.parentSlot = g.parentSlot

theorem FreeBlockOpenPost.groups_meta_sub_orig
    {st st2 : Pure.MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    ∀ g' ∈ st2.groups, ∃ g ∈ st.groups, GroupMetaEq g' g := by
  intro g' hg'
  obtain ⟨gv, hgv, hgid, hsc, hli, hmp, hstr, _, hps, _⟩ := hpost.vac_counts_sub.2 g' hg'
  have hst1 : (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).groups =
      st.groups.set gPos { (st.groups[gPos]'hpost.hgPos) with
        slots := (st.groups[gPos]'hpost.hgPos).slots.set idx (.free (some (vacatedHdr3 off))) } := by
    unfold Pure.vacateSlotState; rw [List.getElem?_eq_getElem hpost.hgPos]
  rw [hst1] at hgv
  rcases List.mem_or_eq_of_mem_set hgv with hm | rfl
  · exact ⟨gv, hm, hgid, hsc, hli, hmp, hstr, hps⟩
  · exact ⟨st.groups[gPos]'hpost.hgPos, List.getElem_mem hpost.hgPos, hgid, hsc, hli, hmp, hstr, hps⟩

end

private theorem sub_meta_filter_le {gs2 gs : List Pure.GroupDesc}
    (p : Pure.GroupDesc → Bool) (w : Pure.GroupDesc → Nat)
    (hpw : ∀ g' g, GroupMetaEq g' g → p g' = p g ∧ w g' = w g)
    (hnd2 : (gs2.map Pure.GroupDesc.groupId).Nodup)
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup)
    (hsub : ∀ g' ∈ gs2, ∃ g ∈ gs, GroupMetaEq g' g) :
    (gs2.filter p).length ≤ (gs.filter p).length ∧
    ((gs2.filter p).map w).sum ≤ ((gs.filter p).map w).sum ∧
    ((gs2.filter p).length = (gs.filter p).length →
      ((gs2.filter p).map w).sum = ((gs.filter p).map w).sum) := by
  induction gs2 generalizing gs with
  | nil =>
    refine ⟨by simp, by simp, fun h0 => ?_⟩
    have hnil : gs.filter p = [] := List.eq_nil_of_length_eq_zero h0.symm
    simp [hnil]
  | cons g' tl2 ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd2
    obtain ⟨hg'_notin, hnd_tl2⟩ := hnd2
    obtain ⟨g, hg_mem, hmeq⟩ := hsub g' List.mem_cons_self
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hg_mem
    obtain ⟨hnd_rem, _⟩ := nodup_remove_mid Pure.GroupDesc.groupId l1 g l2 hnd
    have hsub_rem : ∀ x' ∈ tl2, ∃ x ∈ l1 ++ l2, GroupMetaEq x' x := fun x' hx' => by
      obtain ⟨x, hx_mem, hx_eq⟩ := hsub x' (List.mem_cons_of_mem _ hx')
      rw [List.mem_append] at hx_mem
      rcases hx_mem with h1 | hcons
      · exact ⟨x, List.mem_append_left l2 h1, hx_eq⟩
      · rcases List.mem_cons.mp hcons with rfl | h2
        · exfalso; apply hg'_notin; rw [hmeq.1, ← hx_eq.1]; exact List.mem_map_of_mem hx'
        · exact ⟨x, List.mem_append_right l1 h2, hx_eq⟩
    obtain ⟨hlen, hsum, heq_imp⟩ := ih hnd_tl2 hnd_rem hsub_rem
    simp only [List.filter_append, List.length_append] at hlen
    simp only [List.filter_append, List.map_append, List.sum_append] at hsum
    obtain ⟨hpeq, hweq⟩ := hpw g' g hmeq
    simp only [List.filter_cons, List.filter_append, List.length_append, List.map_append, List.sum_append, hpeq]
    cases hp : p g <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, List.map_cons, List.sum_cons, hweq]
    · exact ⟨by omega, by omega, fun he => by have := heq_imp (by simpa [List.filter_append, List.length_append] using he); simpa [List.filter_append, List.map_append, List.sum_append] using this⟩
    · refine ⟨by omega, by omega, fun he => ?_⟩
      have hlen_eq : (tl2.filter p).length = ((l1 ++ l2).filter p).length := by
        simp only [List.filter_append, List.length_append]; omega
      have hsum_eq := heq_imp hlen_eq
      simp only [List.filter_append, List.map_append, List.sum_append] at hsum_eq
      omega

public section

/-- Exact open-pool physical, VMA-slot, root-`mmap`, `MMAP_SC`, and nested-slot conservation across
    any `FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages` transition. -/
theorem FreeBlockOpenPost.openPoolConservation
    {st st2 : Pure.MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages)
    (hinv : Pure.MallocngStateInv st)
    (hidx : idx < (st.groups[gPos]'hpost.hgPos).slots.length)
    (hsl : (st.groups[gPos]'hpost.hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    let g0 := st.groups[gPos]'hpost.hgPos
    Pure.heapPhysUsed st2 + unmapPages * 4096 = Pure.heapPhysUsed st ∧
    Pure.mappedGroupCount st2 + (if 0 < unmapPages then 1 else 0) = Pure.mappedGroupCount st ∧
    Pure.heapSlotsUsed st2 + (if 0 < unmapPages then 2 else 0) = Pure.heapSlotsUsed st ∧
    Pure.slottedRootPhysUsed st2 ≤ Pure.slottedRootPhysUsed st ∧
    Pure.slottedMappedGroupCount st2 ≤ Pure.slottedMappedGroupCount st ∧
    Pure.mmap63PhysUsed st2 ≤ Pure.mmap63PhysUsed st ∧
    (st2.groups.filter (·.sc == Pure.MMAP_SC)).length ≤ (st.groups.filter (·.sc == Pure.MMAP_SC)).length ∧
    (∀ sc, Pure.usageAtSc st2 sc ≤ Pure.usageAtSc st sc) ∧
    (∀ sc, Pure.nestedSlotsAtSc st2 sc ≤ Pure.nestedSlotsAtSc st sc) ∧
    (g0.sc = Pure.MMAP_SC →
      unmapPages = g0.mapPages ∧ 0 < unmapPages ∧
      Pure.mmap63PhysUsed st2 + unmapPages * 4096 = Pure.mmap63PhysUsed st ∧
      (st2.groups.filter (·.sc == Pure.MMAP_SC)).length + 1 = (st.groups.filter (·.sc == Pure.MMAP_SC)).length ∧
      Pure.slottedRootPhysUsed st2 = Pure.slottedRootPhysUsed st ∧
      Pure.slottedMappedGroupCount st2 = Pure.slottedMappedGroupCount st) ∧
    (Pure.PoolStructInv st → g0.sc < 48 →
      Pure.slottedUserAllocCount st2 + 1 = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st2 = Pure.mmap63UserAllocCount st ∧
      Pure.slottedRootPhysUsed st2 + unmapPages * 4096 = Pure.slottedRootPhysUsed st ∧
      Pure.slottedMappedGroupCount st2 + (if 0 < unmapPages then 1 else 0) = Pure.slottedMappedGroupCount st ∧
      Pure.mmap63PhysUsed st2 = Pure.mmap63PhysUsed st ∧
      (st2.groups.filter (·.sc == Pure.MMAP_SC)).length = (st.groups.filter (·.sc == Pure.MMAP_SC)).length) := by
  intro g0
  have hnd2 : (st2.groups.map Pure.GroupDesc.groupId).Nodup :=
    hpost.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnd0 : (st.groups.map Pure.GroupDesc.groupId).Nodup :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub := hpost.groups_meta_sub_orig
  obtain ⟨hp_split2, hm_split2⟩ := groups_phys_and_mapped_split hpost.inv
  obtain ⟨hp_split0, hm_split0⟩ := groups_phys_and_mapped_split hinv
  have h_slr := sub_meta_filter_le (fun g => decide (g.sc < 48)) Pure.GroupDesc.physBytes
    (fun _ _ h => ⟨by simp [h.2.1], by simp [Pure.GroupDesc.physBytes, h.2.2.2.1]⟩) hnd2 hnd0 hsub
  have h_slm := sub_meta_filter_le (fun g => decide (g.sc < 48) && decide (0 < g.mapPages)) (fun _ => 1)
    (fun _ _ h => ⟨by simp [h.2.1, h.2.2.2.1], rfl⟩) hnd2 hnd0 hsub
  have h_m63 := sub_meta_filter_le (fun g => g.sc == Pure.MMAP_SC) Pure.GroupDesc.physBytes
    (fun _ _ h => ⟨by simp [h.2.1], by simp [Pure.GroupDesc.physBytes, h.2.2.2.1]⟩) hnd2 hnd0 hsub
  have h_phys : Pure.heapPhysUsed st2 + unmapPages * 4096 = Pure.heapPhysUsed st := by
    unfold Pure.heapPhysUsed; rw [hpost.meta_next.1, ← hpost.phys_sum]; omega
  have h_mcnt : Pure.mappedGroupCount st2 + (if 0 < unmapPages then 1 else 0) = Pure.mappedGroupCount st :=
    hpost.mapped_count_eq
  have h_slots : Pure.heapSlotsUsed st2 + (if 0 < unmapPages then 2 else 0) = Pure.heapSlotsUsed st := by
    unfold Pure.heapSlotsUsed; rw [hpost.meta_next.1]; split <;> split at h_mcnt <;> omega
  refine ⟨h_phys, h_mcnt, h_slots, h_slr.2.1, h_slm.1, h_m63.2.1, h_m63.1,
    fun sc => (sub_meta_filter_le (·.sc == sc) (·.lastIdx + 1)
      (fun _ _ h => ⟨by simp [h.2.1], by simp [h.2.2.1]⟩) hnd2 hnd0 hsub).2.1,
    fun sc => (sub_meta_filter_le (fun g => (g.sc == sc) && (g.mapPages == 0)) (·.lastIdx + 1)
      (fun _ _ h => ⟨by simp [h.2.1, h.2.2.2.1], by simp [h.2.2.1]⟩) hnd2 hnd0 hsub).2.1,
    fun h63 => ?_, fun hp0 h48 => ?_⟩
  · obtain ⟨hunm, hne_g0⟩ := hpost.mmap_and_refund.1 h63
    have hgw0 := inv_groups_wf hinv g0 (List.getElem_mem hpost.hgPos)
    have hmp_pos : 0 < g0.mapPages := (hgw0.2.2.2.2.2.2.2.2.2.1 h63).2.1
    have hunm_pos : 0 < unmapPages := hunm ▸ hmp_pos
    obtain ⟨l1, l2, hgs0_eq⟩ := List.append_of_mem (List.getElem_mem hpost.hgPos)
    have hnd_eq := hnd0; rw [hgs0_eq] at hnd_eq
    obtain ⟨hnd_rem, _⟩ := nodup_remove_mid Pure.GroupDesc.groupId l1 g0 l2 hnd_eq
    have hsub_rem : ∀ g' ∈ st2.groups, ∃ g ∈ l1 ++ l2, GroupMetaEq g' g := fun g' hg' => by
      obtain ⟨g, hg_mem, hmeq⟩ := hsub g' hg'
      rw [hgs0_eq, List.mem_append] at hg_mem
      rcases hg_mem with h1 | hc
      · exact ⟨g, List.mem_append_left l2 h1, hmeq⟩
      · rcases List.mem_cons.mp hc with rfl | h2
        · exact absurd hmeq.1 (hne_g0 g' hg')
        · exact ⟨g, List.mem_append_right l1 h2, hmeq⟩
    have hm_rem := sub_meta_filter_le (fun g => g.sc == Pure.MMAP_SC) Pure.GroupDesc.physBytes
      (fun _ _ h => ⟨by simp [h.2.1], by simp [Pure.GroupDesc.physBytes, h.2.2.2.1]⟩) hnd2 hnd_rem hsub_rem
    have hb63 : ((st.groups[gPos]'hpost.hgPos).sc == Pure.MMAP_SC) = true := by simp [g0, h63]
    have hm63_sum_le : Pure.mmap63PhysUsed st2 + g0.mapPages * 4096 ≤ Pure.mmap63PhysUsed st := by
      unfold Pure.mmap63PhysUsed; rw [hgs0_eq]
      simp only [List.filter_append, List.filter_cons, hb63, ↓reduceIte, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, Pure.GroupDesc.physBytes]
      have := hm_rem.2.1; simp only [List.filter_append, List.map_append, List.sum_append] at this; dsimp only [g0]; omega
    have hm63_len_le : (st2.groups.filter (·.sc == Pure.MMAP_SC)).length + 1 ≤
        (st.groups.filter (·.sc == Pure.MMAP_SC)).length := by
      rw [hgs0_eq]; simp only [List.filter_append, List.filter_cons, hb63, ↓reduceIte, List.length_append, List.length_cons]
      have := hm_rem.1; simp only [List.filter_append, List.length_append] at this; omega
    have hps := hpost.phys_sum; rw [hp_split2, hp_split0, hunm] at hps
    have hms := h_mcnt; simp only [hunm_pos, ↓reduceIte, hm_split2, hm_split0] at hms
    have hslr_le : Pure.slottedRootPhysUsed st2 ≤ Pure.slottedRootPhysUsed st := h_slr.2.1
    have hslm_le : Pure.slottedMappedGroupCount st2 ≤ Pure.slottedMappedGroupCount st := h_slm.1
    dsimp only [g0] at hm63_sum_le ⊢
    exact ⟨hunm, hunm_pos, by rw [hunm]; omega, by omega, by omega, by omega⟩
  · have hp2 := hpost.pool_inv hp0
    have hv := Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hp0 hpost.hgPos hidx hsl
    obtain ⟨hsl_dec, hm63_eq1, _⟩ := hv.2.1 h48
    have hsl2 : Pure.slottedUserAllocCount st2 + 1 = Pure.slottedUserAllocCount st :=
      (congrArg (· + 1) hpost.vac_counts_sub.1.1).trans hsl_dec
    have hm63_uac : Pure.mmap63UserAllocCount st2 = Pure.mmap63UserAllocCount st :=
      hpost.vac_counts_sub.1.2.1.trans hm63_eq1
    have hlen_eq : (st2.groups.filter (·.sc == Pure.MMAP_SC)).length =
        (st.groups.filter (·.sc == Pure.MMAP_SC)).length := by
      rw [mmap63_len_eq_userAllocCount hpost.inv hp2, mmap63_len_eq_userAllocCount hinv hp0, hm63_uac]
    have hm63_phys_eq : Pure.mmap63PhysUsed st2 = Pure.mmap63PhysUsed st := h_m63.2.2 hlen_eq
    have hps := hpost.phys_sum; rw [hp_split2, hp_split0, hm63_phys_eq] at hps
    have hms := h_mcnt; rw [hm_split2, hm_split0, hlen_eq] at hms
    exact ⟨hsl2, hm63_uac, by omega, by omega, hm63_phys_eq, hlen_eq⟩

/-! ## 2. ProofLib V4 Callee Specifications & Slow Path (Blocks `50 -> 51 -> 47 / 52 -> 47`) -/

/-- ProofLib V4 call specification for `nontrivial_free(g, i)` wrapping a `|==>` slot-vacating
    update and ghost-frame `FGhost` directly in its precondition. -/
@[expose] def nontrivialFreeBupdV4Spec (vg : VaGranularity) (pl : LinkPlacement)
    (st1 : Pure.MallocngState) (gPos idx physB slotsB : Nat)
    (hvac : Pure.VacatedSlotState st1 gPos idx) (FGhost : SepProp) : V4CallSpec SepProp where
  cc := ccId2_2
  pre := fun args =>
    ⌜args = [.int .w64 (st1.groups[gPos]'hvac.1).metaAddr, .int .w64 (BitVec.ofNat 64 idx)]⌝ ∗
    |==> (FGhost ∗ allocMetaStateSepAt vg pl st1 physB slotsB ∗ sepList (groupSepAt vg) st1.groups)
  post := fun _ rets =>
    ∃ₛ (uPtr uLen : BitVec 64) (st' : Pure.MallocngState) (unmapPages : Nat),
      ⌜rets = [.int .w64 uPtr, .int .w64 uLen] ∧
        NontrivialFreeCallPost st1 (st1.groups[gPos]'hvac.1) st' unmapPages⌝ ∗
      FGhost ∗
      nontrivialFreeUnmapPayloadAt vg unmapPages uPtr uLen ∗
      allocMetaStateSepAt vg pl st' physB slotsB ∗
      sepList (groupSepAt vg) st'.groups

/-- ProofLib V4 call specification for `__unlock(&__malloc_lock)`. -/
@[expose] def unlockNoopV4Spec : V4CallSpec SepProp where
  cc := ccId1_0
  pre := fun args => ptsToU32 (argAt args 0).as64 .full 0#32
  post := fun args rets =>
    ⌜rets = []⌝ ∗ ptsToU32 (argAt args 0).as64 .full 0#32

/-- ProofLib V4 call specification for `___errno_location()`. -/
@[expose] def errnoLocationV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := ccId0_1
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rets =>
    ⌜rets = [.int .w64 (tp - 0xa4#64)]⌝ ∗ tpidrOwn .discarded tp

/-- ProofLib V4 call specification for `munmap(uPtr, len)` returning `physMem len ∗ vaSlotsAt`. -/
@[expose] def munmapVmaExactV4Spec (vg : VaGranularity) (uPtr : BitVec 64) (len : Nat) :
    V4CallSpec SepProp where
  cc := ccId2_1
  pre := fun args =>
    ⌜args = [.int .w64 uPtr, .int .w64 (BitVec.ofNat 64 len)] ∧
      uPtr.toNat % PAGE_SIZE = 0 ∧ 0 < len ∧ uPtr.toNat + len ≤ USER_VA_LIMIT ∧
      Arm64.pageAlignUp len = len⌝ ∗
    ptsToUninit uPtr len ∗ anonRange uPtr len ∗ vmaTokenAt vg uPtr len
  post := fun args rets =>
    ⌜rets = [.int .w64 0#64]⌝ ∗
    physMem len ∗
    vaSlotsAt vg (vmaTokenSlotCost vg (Arm64.pageAlignUp (argAt args 1).as64.toNat))

/-- Lifts `nontrivial_free_call_ok_at` into `FnSpecAt` for `nontrivialFreeBupdV4Spec`. -/
theorem fnSpecAt_nontrivialFreeBupdV4Spec {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {st1 : Pure.MallocngState} {gPos idx physB slotsB : Nat}
    (hpl : MallocngPlacement pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st1 gPos idx)
    (FGhost : SepProp) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "nontrivial_free")
      (V4CallSpec.toCallSpec (CallSig.c 2 2 1568 .sysv)
        (nontrivialFreeBupdV4Spec vg pl st1 gPos idx physB slotsB hvac FGhost)) := by
  let spec0 := nontrivialFreeSpecAt vg pl st1 gPos idx physB slotsB hvac
  have hOk0 : AbiCallOk onExit (pl.symAddr "nontrivial_free") ctx spec0 :=
    nontrivial_free_call_ok_at (vg := vg) hpl hcode_nf hsc_ro hvac
  let abiWrap : AbiSpec := {
    stackNeed := 1568
    pre := fun rb =>
      ⌜rb.x0 = (st1.groups[gPos]'hvac.1).metaAddr ∧
        rb.x1.truncate 32 = BitVec.ofNat 32 idx⌝ ∗
      |==> (FGhost ∗ allocMetaStateSepAt vg pl st1 physB slotsB ∗ sepList (groupSepAt vg) st1.groups)
    post := fun rb rb' => FGhost ∗ spec0.post rb rb'
  }
  have hOkWrap : AbiCallOk onExit (pl.symAddr "nontrivial_free") ctx abiWrap := by
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    dsimp only [abiWrap]
    apply Reaches.assert_pure
      (φ := rb0.x0 = (st1.groups[gPos]'hvac.1).metaAddr ∧
        rb0.x1.truncate 32 = BitVec.ofNat 32 idx)
      (by sep_frame)
    intro hargs
    refine Reaches.bupd_left
      (Q := (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1568 ∗ spec0.pre rb0) ∗ FGhost) ?_ ?_
    · refine Entails.trans (Entails.trans (by sep_perm)
        (bupd_left_fb (P := |==> (FGhost ∗ allocMetaStateSepAt vg pl st1 physB slotsB ∗ sepList (groupSepAt vg) st1.groups))
          (Q := FGhost ∗ allocMetaStateSepAt vg pl st1 physB slotsB ∗ sepList (groupSepAt vg) st1.groups) Entails.rfl))
        (bupd_mono ?_)
      dsimp only [spec0, nontrivialFreeSpecAt]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hargs Entails.rfl)))))
    · have hFrame := Reaches.frame (R := FGhost) (hOk0 rb0 1568 hsp0 (Nat.le_refl 1568))
      refine Reaches.mono_post ?_ hFrame
      intro pc
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      sep_perm
  have hArgs22 : ∀ rb : MachineRegs, readCallConvArgs cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := fun _ => rfl
  have hRets22 : ∀ rb : MachineRegs, readCallConvRets cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := fun _ => rfl
  refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc2_2 1568) rfl (Nat.le_refl 1568) ?_ ?_ hOkWrap
  · intro rb
    rw [hArgs22]
    dsimp only [nontrivialFreeBupdV4Spec, abiWrap]
    apply pure_sepConj_elim_left; intro hEq
    have hx0 : rb.x0 = (st1.groups[gPos]'hvac.1).metaAddr := by
      have h0 := congrArg (fun l => l[0]?) hEq
      simpa using h0
    have hx1 : rb.x1 = BitVec.ofNat 64 idx := by
      have h1 := congrArg (fun l => l[1]?) hEq
      simpa using h1
    have hx1_tr : rb.x1.truncate 32 = BitVec.ofNat 32 idx := by
      rw [hx1]; ext i hi; simp
    exact pure_sepConj_intro_left ⟨hx0, hx1_tr⟩ Entails.rfl
  · intro rb rb'
    rw [hRets22]
    dsimp only [nontrivialFreeBupdV4Spec, abiWrap, spec0, nontrivialFreeSpecAt]
    rw [sepConj_comm, sepExists_sepConj_left]
    refine sepExists_elim fun st' => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun unmapPages => ?_
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; intro hnf
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb'.x1)
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ unmapPages)
    exact pure_sepConj_intro_left ⟨rfl, hnf⟩ (by sep_perm)

/-- Lifts `deps.unlock_ok .full` into `FnSpecAt` for `unlockNoopV4Spec`. -/
theorem fnSpecAt_unlockNoopV4Spec {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (deps : MallocngCoreDepsIfaceAt vg onExit pl) (hdeps_ctx : ctx ⊢ deps.Ctx) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__unlock")
      (V4CallSpec.toCallSpec (CallSig.c 1 0 1632 .sysv) unlockNoopV4Spec) := by
  have hOk : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full) :=
    AbiCallOk.mono_ctx hdeps_ctx (deps.unlock_ok .full)
  have hArgs10 : ∀ rb : MachineRegs, readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] := fun _ => rfl
  have hRets10 : ∀ rb : MachineRegs, readCallConvRets cc1_0 rb = [] := fun _ => rfl
  refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc1_0 1632) rfl
    (by dsimp [unlockNoopSpec]; decide) ?_ ?_ hOk
  · intro rb
    rw [hArgs10]
    dsimp only [unlockNoopV4Spec, unlockNoopSpec, argAt,
      List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    exact Entails.rfl
  · intro rb rb'
    rw [hArgs10, hRets10]
    dsimp only [unlockNoopV4Spec, unlockNoopSpec, argAt,
      List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    exact pure_sepConj_intro_left rfl Entails.rfl

/-- Lifts `deps.errno_location_ok tp` into `FnSpecAt` for `errnoLocationV4Spec tp`. -/
theorem fnSpecAt_errnoLocationV4Spec {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (deps : MallocngCoreDepsIfaceAt vg onExit pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (tp : BitVec 64) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__errno_location")
      (V4CallSpec.toCallSpec (CallSig.c 0 1 1632 .sysv) (errnoLocationV4Spec tp)) := by
  have hOk : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp) :=
    AbiCallOk.mono_ctx hdeps_ctx (deps.errno_location_ok tp)
  have hRets01 : ∀ rb : MachineRegs, readCallConvRets cc0_1 rb = [.int .w64 rb.x0] := fun _ => rfl
  refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc0_1 1632) rfl
    (by dsimp [errnoLocationSpec]; decide) ?_ ?_ hOk
  · intro rb
    dsimp only [errnoLocationV4Spec, errnoLocationSpec]
    exact Entails.rfl
  · intro rb rb'
    rw [hRets01]
    dsimp only [errnoLocationV4Spec, errnoLocationSpec]
    rw [sepConj_comm]
    apply pure_sepConj_elim_left; intro hx0
    rw [hx0]; exact pure_sepConj_intro_left rfl Entails.rfl

/-- Lifts `deps.munmap_vma_exact_ok` into `FnSpecAt` for `munmapVmaExactV4Spec`. -/
theorem fnSpecAt_munmapVmaExactV4Spec {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (deps : MallocngCoreDepsIfaceAt vg onExit pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (uPtr : BitVec 64) (len : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "munmap")
      (V4CallSpec.toCallSpec (CallSig.c 2 1 1632 .sysv) (munmapVmaExactV4Spec vg uPtr len)) := by
  have hOk : AbiCallOk onExit (pl.symAddr "munmap") ctx
      (munmapVmaExactSpecAt vg (ptsToUninit uPtr len) len) :=
    AbiCallOk.mono_ctx hdeps_ctx (deps.munmap_vma_exact_ok (ptsToUninit uPtr len) len)
  have hArgs21 : ∀ rb : MachineRegs, readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := fun _ => rfl
  have hRets21 : ∀ rb : MachineRegs, readCallConvRets cc2_1 rb = [.int .w64 rb.x0] := fun _ => rfl
  refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc2_1 1632) rfl
    (by dsimp [munmapVmaExactSpecAt]; decide) ?_ ?_ hOk
  · intro rb
    rw [hArgs21]
    dsimp only [munmapVmaExactV4Spec, munmapVmaExactSpecAt]
    apply pure_sepConj_elim_left
    rintro ⟨hEq, hAl, hPos, hVa, hAlign⟩
    have hx0 : rb.x0 = uPtr := by
      have h0 := congrArg (fun l => l[0]?) hEq; simpa using h0
    have hx1 : rb.x1 = BitVec.ofNat 64 len := by
      have h1 := congrArg (fun l => l[1]?) hEq; simpa using h1
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hx1_nat : rb.x1.toNat = len := by
      rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
    rw [hx0, hx1_nat, hAlign]
    exact pure_sepConj_intro_left ⟨hAl, hPos, hVa, MunmapRegion.uninit uPtr len (by omega)⟩ (by sep_perm)
  · intro rb rb'
    rw [hArgs21, hRets21]
    dsimp only [munmapVmaExactV4Spec, munmapVmaExactSpecAt, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    apply pure_sepConj_elim_left; intro hx0
    rw [hx0]; exact pure_sepConj_intro_left rfl (by sep_perm)

/-- ProofLib V4 slow-path proof for `__libc_free` (blocks `50 -> 51 -> 47 | 52 -> 47`):
    checks `__libc.need_locks == 0`, fires `vacateSlot_state_bupd` into `nontrivial_free`,
    calls `__unlock`, and conditionally saves `errno`, calls `munmap`, and restores `errno`. -/
theorem wp_libc_free_slow_50_at {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off physB slotsB : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo} {retiredIds : List Nat} {F : SepProp}
    (hSymLibc : envCtx.symAddr lfSymLibc = pl.symAddr "__libc")
    (hSymLock : envCtx.symAddr lfSymMallocLock = pl.atomAddr malloc_lockAtom.id)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hCallNf : ∀ (hvac : Pure.VacatedSlotState (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)) gPos idx),
      envCtx.calls lfCallNontrivialFree ccId2_2
        (nontrivialFreeBupdV4Spec vg pl (Pure.vacateSlotState st gPos idx (vacatedHdr3 off))
          gPos idx physB slotsB hvac
          (ghostNatMapAuth γ (Pure.vacateSlotState st gPos idx (vacatedHdr3 off)).allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds))))
    (hCallUnlock : envCtx.calls lfCallUnlock ccId1_0 unlockNoopV4Spec)
    (hCallErrno : ∀ tp : BitVec 64, envCtx.calls lfCallErrno ccId0_1 (errnoLocationV4Spec tp))
    (hCallMunmap : ∀ (uPtr : BitVec 64) (len : Nat),
      envCtx.calls lfCallMunmap ccId2_1 (munmapVmaExactV4Spec vg uPtr len))
    (hRet :
      (freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F) ⊢ post []) :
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
      [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack
  dsimp only [lfSymLibc] at hSymLibc
  dsimp only [lfSymMallocLock] at hSymLock
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr64 : g.stride ≤ 2 ^ 64 := Nat.le_of_lt (Pure.groupStride_lt_pow64 hgw)
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  obtain ⟨hvac, htbl1, hphys1⟩ := Pure.vacateUserAlloc_inv (vacatedHdr3 off) hinv hgPos hidx hsl
  let g1_def : Pure.GroupDesc := { g with slots := g.slots.set idx (.free (some (vacatedHdr3 off))) }
  have hst1_eq : st1 = { st with groups := st.groups.set gPos g1_def } := by
    dsimp only [st1, Pure.vacateSlotState, g, g1_def]; rw [List.getElem?_eq_getElem hgPos]
  have hma1 : st1.metaAreas = st.metaAreas := by rw [hst1_eq]
  have hg1_meta : (st1.groups[gPos]'hvac.1).metaAddr = g.metaAddr := by
    have hlen : gPos < (st.groups.set gPos g1_def).length := by
      simpa using hgPos
    have hgrps : st1.groups = st.groups.set gPos g1_def := by rw [hst1_eq]
    have hg1 : st1.groups[gPos]'hvac.1 = g1_def := by
      have hget : ∀ {α} {l1 l2 : List α} (h : l1 = l2) (ha : gPos < l1.length) (hb : gPos < l2.length),
          l1[gPos]'ha = l2[gPos]'hb := by intro _ _ _ h _ _; subst h; rfl
      exact (hget hgrps hvac.1 hlen).trans (List.getElem_set_self hlen)
    rw [hg1]
  -- Block 50 (`+0x2a0 .. +0x2b4`): check `[__libc + 3] == 0` -> Block 51
  wp_erased_enter
  wp_erased_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u8_erased (addr := pl.symAddr "__libc" + 3#64) (dq := .discarded) (v := 0#8)
      (by
        dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some, arm64V4Arch]
        rw [hSymLibc]) ?_)
  wp_erased_pure
  let lockPage : BitVec 64 := pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64
  wp_erased_term
  refine wpBlockTerm_args_eq
    (args2 := [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 lockPage])
    (by
      dsimp only [arm64V4Arch, lockPage]
      rw [hSymLock]) ?_
  -- Block 51 (`+0x2b8 .. +0x2d4`): call `nontrivial_free`, call `__unlock`, branch `uLen == 0`
  wp_erased_enter
  wp_erased_pure
  let FGhost : SepProp :=
    ghostNatMapAuth γ st1.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds)
  have hbupd := vacateSlot_state_bupd (vg := vg) (γ := γ) (pl := pl) (info := info)
    (retiredIds := retiredIds) (physB := physB) (slotsB := slotsB)
    hgPos hidx hsf.fit_stride hstr64 hptr htbl1
  dsimp only at hbupd
  have hnf_args :
      [Val.int .w64 (0#64 ||| g.metaAddr),
       Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)))] =
      [Val.int .w64 (st1.groups[gPos]'hvac.1).metaAddr, Val.int .w64 (BitVec.ofNat 64 idx)] := by
    rw [zero_or_bv64, zext64_trunc32_ofNat (by omega : idx < 2 ^ 32), hg1_meta]
  refine Entails.trans ?_
    (ShallowHelpers.wpOps_cons_call_2_erased (hCall := hCallNf hvac)
      (P := ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F)
      (QPost := fun uPtr uLen =>
        ∃ₛ (st' : Pure.MallocngState) (unmapPages : Nat),
          ⌜NontrivialFreeCallPost st1 (st1.groups[gPos]'hvac.1) st' unmapPages⌝ ∗
          FGhost ∗
          nontrivialFreeUnmapPayloadAt vg unmapPages uPtr uLen ∗
          allocMetaStateSepAt vg pl st' physB slotsB ∗
          sepList (groupSepAt vg) st'.groups)
      (hPost := fun uPtr uLen => by
        dsimp only [nontrivialFreeBupdV4Spec]
        refine sepExists_elim fun uP' => sepExists_elim fun uL' =>
          sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
        apply pure_sepConj_elim_left; rintro ⟨hEq, hnf⟩
        have hP : uP' = uPtr := by
          have h0 := congrArg (fun l => l[0]?) hEq; simpa using h0.symm
        have hL : uL' = uLen := by
          have h1 := congrArg (fun l => l[1]?) hEq; simpa using h1.symm
        subst hP; subst hL
        refine Entails.trans ?_ (sepExists_intro _ st')
        refine Entails.trans ?_ (sepExists_intro _ unmapPages)
        exact pure_sepConj_intro_left hnf Entails.rfl)
      (hPostOther := fun rets hNe => by
        dsimp only [nontrivialFreeBupdV4Spec]
        refine sepExists_elim fun uP' => sepExists_elim fun uL' =>
          sepExists_elim fun _ => sepExists_elim fun _ => ?_
        apply pure_sepConj_elim_left; rintro ⟨hEq, _⟩
        exact absurd hEq (hNe uP' uL'))
      (hCont := fun uPtr uLen => ?_))
  · dsimp only [nontrivialFreeBupdV4Spec, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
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
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
        (ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F))
      (by sep_perm) ?_
    refine sepConj_mono_left _ ?_
    refine pure_sepConj_intro_left hnf_args ?_
    refine Entails.trans hbupd (bupd_mono ?_)
    sep_perm
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
  refine Entails.trans (by sep_perm) ?_
  apply pure_sepConj_elim_left; intro hnf
  have hpost' : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages :=
    freeBlockOpenPost_of_nontrivialFree hinv hgPos hidx hsl hvac htbl1 hphys1 hma1 hnf
  have htbl' : st'.allocTable = st1.allocTable := hnf.allocTable_eq
  wp_erased_pure
  -- Call `__unlock(&__malloc_lock)`:
  have hlock_eq : lockPage + (envCtx.symAddr 3 &&& 0xfff#64) =
      pl.atomAddr malloc_lockAtom.id := by
    dsimp only [lockPage]; rw [hSymLock]
    exact page_mask_add_lo12_fb (pl.atomAddr malloc_lockAtom.id)
  refine Entails.trans ?_
    (ShallowHelpers.wpOps_cons_call_0_erased (hCall := hCallUnlock)
      (P := FGhost ∗ nontrivialFreeUnmapPayloadAt vg unmapPages uPtr uLen ∗
        allocMetaStateSepAt vg pl st' physB slotsB ∗ sepList (groupSepAt vg) st'.groups ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F)
      (QPost := ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32)
      (hPost := by
        dsimp only [unlockNoopV4Spec, envGetList, envGet, List.map, List.getD, argAt,
          List.getElem?_cons_zero, Option.getD_some, Val.as64, arm64V4Arch]
        rw [hlock_eq]
        apply pure_sepConj_elim_left; intro _; exact Entails.rfl)
      (hPostOther := fun r hne => by
        dsimp only [unlockNoopV4Spec]
        apply pure_sepConj_elim_left; intro h; exact absurd h hne)
      (hCont := ?_))
  · dsimp only [unlockNoopV4Spec, envGetList, envGet, List.map, List.getD, argAt,
      List.getElem?_cons_zero, Option.getD_some, Val.as64, arm64V4Arch]
    rw [hlock_eq]; sep_perm
  wp_erased_pure
  -- Branch on `unmapPages = 0` (`uLen == 0#64`):
  by_cases hunm0 : unmapPages = 0
  · subst hunm0
    unfold nontrivialFreeUnmapPayloadAt
    simp only [BEq.rfl, ↓reduceIte]
    refine Entails.trans
      (Q := ⌜uPtr = 0#64 ∧ uLen = 0#64⌝ ∗
        (ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ FGhost ∗
          allocMetaStateSepAt vg pl st' physB slotsB ∗ sepList (groupSepAt vg) st'.groups ∗
          ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F))
      (by sep_perm) ?_
    apply pure_sepConj_elim_left; rintro ⟨_huPtr0, huLen0⟩
    wp_erased_term
    simp only [zero_or_bv64, huLen0, beq_self_eq_true, ↓reduceIte]
    -- Block 47 (`ret []`):
    wp_erased_enter
    wp_erased_term
    refine Entails.trans ?_ hRet
    have hout' :
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          allocMetaStateSepAt vg pl st' physB slotsB ∗
          sepList (groupSepAt vg) st'.groups) ⊢
        freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB := by
      unfold freeBlockSlotOpenPostSepAt
      refine Entails.trans ?_ (sepExists_intro _ st')
      refine Entails.trans ?_ (sepExists_intro _ 0)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
      exact pure_sepConj_intro_left hpost' Entails.rfl
    refine Entails.trans
      (Q := (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          allocMetaStateSepAt vg pl st' physB slotsB ∗
          sepList (groupSepAt vg) st'.groups) ∗
        (ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F))
      (by dsimp only [FGhost]; rw [htbl']; sep_perm) ?_
    exact sepConj_mono_left _ hout'
  · have hunm_pos : 0 < unmapPages := Nat.pos_of_ne_zero hunm0
    have hbeq_f : (unmapPages == 0) = false := beq_false_of_ne hunm0
    unfold nontrivialFreeUnmapPayloadAt
    simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans
      (Q := ⌜uLen = BitVec.ofNat 64 (unmapPages * 4096) ∧ uPtr ≠ 0#64 ∧
          uPtr.toNat % 4096 = 0 ∧ uPtr.toNat + unmapPages * 4096 ≤ USER_VA_LIMIT ∧
          unmapPages * 4096 ≤ USER_VA_LIMIT⌝ ∗
        (ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ FGhost ∗
          ptsToUninit uPtr (unmapPages * 4096) ∗
          anonRange uPtr (unmapPages * 4096) ∗
          vmaTokenAt vg uPtr (unmapPages * 4096) ∗
          allocMetaStateSepAt vg pl st' physB slotsB ∗ sepList (groupSepAt vg) st'.groups ∗
          ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F))
      (by sep_perm) ?_
    apply pure_sepConj_elim_left
    rintro ⟨huLen_eq, _huPtr_nz, huPtr_al, huPtr_va, hunm_va⟩
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    have huLen_nat : uLen.toNat = unmapPages * 4096 := by
      rw [huLen_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : unmapPages * 4096 < 2 ^ 64)]
    have huLen_nz : uLen ≠ 0#64 := by
      intro hz; rw [hz] at huLen_nat; change 0 = unmapPages * 4096 at huLen_nat; omega
    wp_erased_term
    simp only [zero_or_bv64, beq_false_of_ne huLen_nz, Bool.false_eq_true, ↓reduceIte]
    -- Block 52 (`+0x2d8 .. +0x2f4`): open `ErrnoOwn`, call `___errno_location`, save `errno`, call `munmap`, restore `errno`
    unfold allocMetaStateSepAt ErrnoOwn
    refine Entails.trans
      (Q := (∃ₛ tp errnoVal, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
        (ptsToUninit uPtr (unmapPages * 4096) ∗ anonRange uPtr (unmapPages * 4096) ∗
          vmaTokenAt vg uPtr (unmapPages * 4096) ∗ FGhost ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗ brkOwn st'.brkStart st'.brkCur ∗
          protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
          sepList (metaAreaSep st'.secret) st'.metaAreas ∗
          sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
          physMem physB ∗ vaSlotsAt vg slotsB ∗ sepList (groupSepAt vg) st'.groups ∗
          ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F))
      (by sep_perm) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun tp => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun errnoVal => ?_
    wp_erased_enter
    -- Call `___errno_location()`:
    refine Entails.trans ?_
      (ShallowHelpers.wpOps_cons_call_1_erased (hCall := hCallErrno tp)
        (P := ptsToU32 (tp - 0xa4#64) .full errnoVal ∗
          ptsToUninit uPtr (unmapPages * 4096) ∗ anonRange uPtr (unmapPages * 4096) ∗
          vmaTokenAt vg uPtr (unmapPages * 4096) ∗
          FGhost ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗ brkOwn st'.brkStart st'.brkCur ∗
          protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
          sepList (metaAreaSep st'.secret) st'.metaAreas ∗
          sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
          physMem physB ∗ vaSlotsAt vg slotsB ∗ sepList (groupSepAt vg) st'.groups ∗
          ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F)
        (QPost := fun errPtr => ⌜errPtr = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp)
        (hPost := fun errPtr => by
          dsimp only [errnoLocationV4Spec]
          apply pure_sepConj_elim_left; intro hEq
          have h0 : errPtr = tp - 0xa4#64 := by
            have := congrArg (fun l => l[0]?) hEq; simpa using this
          exact pure_sepConj_intro_left h0 Entails.rfl)
        (hPostOther := fun rets hNe => by
          dsimp only [errnoLocationV4Spec]
          apply pure_sepConj_elim_left; intro hEq
          exact absurd hEq (hNe (tp - 0xa4#64)))
        (hCont := fun errPtr => ?_))
    · dsimp only [errnoLocationV4Spec]; sep_perm
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; intro herrPtr; subst herrPtr
    wp_erased_pure
    -- Load `errnoVal` (`w32`) at `[tp - 0xa4]`:
    refine Entails.trans (by sep_perm)
      (ShallowHelpers.wpOps_load_u32_erased (addr := tp - 0xa4#64) (dq := .full) (v := errnoVal)
        (by
          dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          exact zero_or_bv64 (tp - 0xa4#64)) ?_)
    wp_erased_pure
    -- Call `munmap(uPtr, uLen)`:
    refine Entails.trans ?_
      (ShallowHelpers.wpOps_cons_call_1_erased (hCall := hCallMunmap uPtr (unmapPages * 4096))
        (P := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal ∗
          FGhost ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗ brkOwn st'.brkStart st'.brkCur ∗
          protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
          sepList (metaAreaSep st'.secret) st'.metaAreas ∗
          sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
          physMem physB ∗ vaSlotsAt vg slotsB ∗ sepList (groupSepAt vg) st'.groups ∗
          ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F)
        (QPost := fun _ =>
          physMem (unmapPages * 4096) ∗ vaSlotsAt vg (vmaTokenSlotCost vg (unmapPages * 4096)))
        (hPost := fun rv => by
          dsimp only [munmapVmaExactV4Spec, envGetList, envGet, List.map, List.getD, argAt,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [zero_or_bv64, huLen_nat, pageAlignUp_mul_4096_free]
          apply pure_sepConj_elim_left; intro _; exact Entails.rfl)
        (hPostOther := fun rets hNe => by
          dsimp only [munmapVmaExactV4Spec]
          apply pure_sepConj_elim_left; intro hEq
          exact absurd hEq (hNe 0#64))
        (hCont := fun _rv => ?_))
    · dsimp only [munmapVmaExactV4Spec, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by rw [zero_or_bv64, zero_or_bv64, huLen_eq], huPtr_al, by omega, huPtr_va,
            pageAlignUp_mul_4096_free unmapPages⟩ Entails.rfl))
    wp_erased_pure
    -- Store saved `errnoVal` (`w32`) back to `[tp - 0xa4]`:
    refine Entails.trans (by sep_perm)
      (ShallowHelpers.wpOps_store_u32_erased (addr := tp - 0xa4#64) (oldV := errnoVal) (newV := errnoVal)
        (by
          dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          exact zero_or_bv64 (tp - 0xa4#64))
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [trunc32_zext64_fb]) ?_)
    wp_erased_term
    -- Block 47 (`ret []`):
    wp_erased_enter
    wp_erased_term
    refine Entails.trans ?_ hRet
    have hphys_merge :
        (physMem physB ∗ physMem (unmapPages * 4096)) =
        physMem (physB + unmapPages * 4096) := by
      rw [← physMem_add]
    have hslots_merge :
        (vaSlotsAt vg slotsB ∗ vaSlotsAt vg (vmaTokenSlotCost vg (unmapPages * 4096))) =
        vaSlotsAt vg (slotsB + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)) := by
      simp only [hunm_pos, ↓reduceIte]
      rw [← vaSlotsAt_add]
    have hout' :
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          allocMetaStateSepAt vg pl st'
            (physB + unmapPages * 4096)
            (slotsB + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)) ∗
          sepList (groupSepAt vg) st'.groups) ⊢
        freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB := by
      unfold freeBlockSlotOpenPostSepAt
      refine Entails.trans ?_ (sepExists_intro _ st')
      refine Entails.trans ?_ (sepExists_intro _ unmapPages)
      exact pure_sepConj_intro_left hpost' Entails.rfl
    unfold allocMetaStateSepAt at hout'
    rw [← hphys_merge, ← hslots_merge] at hout'
    refine Entails.trans
      (Q := ((tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
          (ghostNatMapAuth γ st'.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
            brkOwn st'.brkStart st'.brkCur ∗
            protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
            sepList (metaAreaSep st'.secret) st'.metaAreas ∗
            sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
            (physMem physB ∗ physMem (unmapPages * 4096)) ∗
            (vaSlotsAt vg slotsB ∗ vaSlotsAt vg (vmaTokenSlotCost vg (unmapPages * 4096))) ∗
            sepList (groupSepAt vg) st'.groups)) ∗
        (ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F))
      (by dsimp only [FGhost]; rw [htbl']; sep_perm) ?_
    refine sepConj_mono_left _ ?_
    refine Entails.trans (sepConj_mono_left _ (errnoOwn_intro_free tp errnoVal)) ?_
    exact Entails.trans (by sep_perm) hout'

end

end VerifiedLibraries.Mallocng
