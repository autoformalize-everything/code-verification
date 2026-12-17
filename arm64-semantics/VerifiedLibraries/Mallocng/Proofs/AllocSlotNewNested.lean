/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import VerifiedLibraries.Mallocng.Proofs.V4.AllocSlotV4
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedTail
import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Nested Slotted Child Group Creation (`AllocSlotNewNested`)

Composes `step_nested_sizeToClass_v4`, self-recursive `bl alloc_slot` (`blk 91`),
`step_parent_lookup_v4`, `step_enframe_nested_v4`, `step_8a0_to_4a4_nested_v4`, and
`allocSlot_group_init_v4` in ProofLib V4.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

/-! ## 1. Parent Slot Address & `physBytes` Helpers -/

private theorem slotAddr_nested_props {st : Pure.MallocngState} {pPos pSc pIdx : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hpPos : pPos < st.groups.length)
    (hpSc : pSc ≤ 23)
    (hpg_sc : (st.groups[pPos]'hpPos).sc = pSc)
    (hpg_str : (st.groups[pPos]'hpPos).stride = Pure.sizeClassStride pSc)
    (hpIdx_le : pIdx ≤ (st.groups[pPos]'hpPos).lastIdx) :
    let pg := st.groups[pPos]'hpPos
    pg.groupAddr ≠ 0#64 ∧
    pg.groupAddr.toNat % 16 = 0 ∧
    pg.lastIdx < 32 ∧
    pg.stride ≤ 131056 ∧
    4 ≤ (pg.slotAddr pIdx).toNat ∧
    pg.slotAddr pIdx ≠ 0#64 ∧
    (pg.slotAddr pIdx).toNat % 16 = 0 ∧
    (pg.slotAddr pIdx).toNat + (pg.stride - 4) < USER_VA_LIMIT := by
  intro pg
  change pIdx ≤ pg.lastIdx at hpIdx_le
  have hwf : Pure.GroupWf st pg := inv_groups_wf hinv pg (List.getElem_mem hpPos)
  obtain ⟨_, _, _, hga_nz, hga_al16, hlast32, _, _, _, _, _, hmp_pos, hmp_zero, _⟩ := hwf
  have hpSc48 : pSc < 48 := by omega
  have hstr_lo : 16 ≤ pg.stride := by rw [hpg_str]; exact (Pure.sizeClassStride_bounds hpSc48).1
  have hstr_hi : pg.stride ≤ 131056 := by rw [hpg_str]; exact (Pure.sizeClassStride_bounds hpSc48).2
  have hstr_mod16 : pg.stride % 16 = 0 := by
    rw [hpg_str]; dsimp only [Pure.sizeClassStride, Pure.UNIT]; omega
  have hmul_le : (pIdx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride :=
    Nat.mul_le_mul_right pg.stride (by omega)
  have heq_end : (16 + pIdx * pg.stride) + (pg.stride - 4) = 12 + (pIdx + 1) * pg.stride := by
    rw [Nat.succ_mul]; omega
  have hva_nat : pg.groupAddr.toNat + (16 + pIdx * pg.stride) + (pg.stride - 4) < USER_VA_LIMIT := by
    have hlim_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
    by_cases hmp : 0 < pg.mapPages
    · obtain ⟨_, _, _, hfit_mp, hva_mp⟩ := hmp_pos hmp
      rw [hlim_eq] at hva_mp; omega
    · have hmp0 : pg.mapPages = 0 := by omega
      obtain ⟨_, hfit_nb, hva_nb⟩ := hmp_zero hmp0
      rw [hlim_eq] at hva_nb; omega
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hsl_toNat : (pg.slotAddr pIdx).toNat = pg.groupAddr.toNat + (16 + pIdx * pg.stride) := by
    dsimp only [Pure.GroupDesc.slotAddr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + pIdx * pg.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pg.groupAddr.toNat + (16 + pIdx * pg.stride) < 2 ^ 64)]
  have hsl_lo : 4 ≤ (pg.slotAddr pIdx).toNat := by omega
  have hsl_nz : pg.slotAddr pIdx ≠ 0#64 := by
    intro h0; rw [h0] at hsl_lo; exact absurd hsl_lo (by decide)
  have hm16 : (pIdx * pg.stride) % 16 = 0 := by
    rw [Nat.mul_mod, hstr_mod16, Nat.mul_zero]
  have hsl_al16 : (pg.slotAddr pIdx).toNat % 16 = 0 := by rw [hsl_toNat]; omega
  exact ⟨hga_nz, hga_al16, hlast32, hstr_hi, hsl_lo, hsl_nz, hsl_al16, by rw [hsl_toNat]; exact hva_nat⟩

private theorem map_physBytes_set_eq (gs : List Pure.GroupDesc) (i : Nat) (g' : Pure.GroupDesc)
    (hi : i < gs.length) (hmp : g'.mapPages = (gs[i]'hi).mapPages) :
    (gs.set i g').map Pure.GroupDesc.physBytes = gs.map Pure.GroupDesc.physBytes := by
  induction gs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons g gs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, Pure.GroupDesc.physBytes]
      rw [hmp]; rfl
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons]
      congr 1
      exact ih i (Nat.lt_of_succ_lt_succ hi) hmp

private theorem split_meta_uninit_24 (m : BitVec 64) :
    ptsToUninit (m + 16#64) 24 =
      (ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗
        ptsToUninit (m + 28#64) 4 ∗ ptsToUninit (m + 32#64) 8) := by
  conv => lhs; rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl]
  rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have h24 : (m + 16#64) + BitVec.ofNat 64 8 = m + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h28 : (m + 24#64) + BitVec.ofNat 64 4 = m + 28#64 := by rw [BitVec.add_assoc]; rfl
  have h32 : (m + 28#64) + BitVec.ofNat 64 4 = m + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [h24, h28, h32]

private abbrev uaFilterMap (sls : List Pure.SlotStatus) : List Nat :=
  sls.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none

private theorem set_free_nested_slots {sls : List Pure.SlotStatus} {i gid req off : Nat}
    {hdr : Option (BitVec 8 × BitVec 16)} (hi : i < sls.length) (hget : sls[i]'hi = .free hdr) :
    (sls.set i (.nestedGroup gid req off)).map Pure.slotUserAllocCount =
      sls.map Pure.slotUserAllocCount ∧
    uaFilterMap (sls.set i (.nestedGroup gid req off)) = uaFilterMap sls := by
  induction sls generalizing i with
  | nil => nomatch hi
  | cons s ss ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hget
      subst hget; exact ⟨rfl, rfl⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := ih (Nat.lt_of_succ_lt_succ hi) (by simpa using hget)
      dsimp only [List.set, List.map, uaFilterMap, List.filterMap]
      exact ⟨congrArg _ h1, by cases s <;> dsimp only <;> first | exact h2 | exact congrArg _ h2⟩

private theorem replicate_free_slots (n : Nat) :
    ((List.replicate n (Pure.SlotStatus.free none)).map Pure.slotUserAllocCount).sum = 0 ∧
    uaFilterMap (List.replicate n (Pure.SlotStatus.free none)) = [] := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    exact ⟨by rw [List.replicate_succ, List.map_cons, List.sum_cons]; change 0 + _ = 0; rw [Nat.zero_add]; exact ih.1, ih.2⟩

private theorem filter_userAllocCount_set_append (gs : List Pure.GroupDesc) (pPos : Nat)
    (pg' childG : Pure.GroupDesc) (p : Pure.GroupDesc → Bool) (hpPos : pPos < gs.length)
    (hp_eq : p pg' = p (gs[pPos]'hpPos))
    (hua_pg : pg'.userAllocCount = (gs[pPos]'hpPos).userAllocCount)
    (hua_ch : childG.userAllocCount = 0) :
    (((gs.set pPos pg' ++ [childG]).filter p).map Pure.GroupDesc.userAllocCount).sum =
      ((gs.filter p).map Pure.GroupDesc.userAllocCount).sum := by
  rw [List.filter_append, List.map_append, List.sum_append]
  have hch0 : ((([childG].filter p).map Pure.GroupDesc.userAllocCount).sum) = 0 := by
    dsimp only [List.filter]; cases p childG <;> simp [hua_ch]
  rw [hch0, Nat.add_zero]
  suffices h : ((gs.set pPos pg').filter p).map Pure.GroupDesc.userAllocCount =
      (gs.filter p).map Pure.GroupDesc.userAllocCount by rw [h]
  induction gs generalizing pPos with
  | nil => nomatch hpPos
  | cons g gs ih =>
    cases pPos with
    | zero =>
      simp only [List.getElem_cons_zero] at hp_eq hua_pg
      dsimp only [List.set, List.filter]; rw [hp_eq]
      cases p g <;> simp [hua_pg]
    | succ k =>
      dsimp only [List.set, List.filter]
      cases p g <;> simp [ih k (Nat.lt_of_succ_lt_succ hpPos) hp_eq hua_pg]

private theorem mem_set_cases_nested {α : Type} {xs : List α} {i : Nat} {v x : α}
    (h : x ∈ xs.set i v) : x = v ∨ x ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hr)
    | succ k =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact Or.inr (List.Mem.head _)
      · exact (ih hr).imp id (List.mem_cons_of_mem a)

private theorem budget_sub_rec {need pneed k b b2 b3 : Nat}
    (hrec : pneed + k ≤ need) (hlo2 : b - k ≤ b2) (hlo3 : b2 - pneed ≤ b3) :
    b - need ≤ b3 := by omega

private theorem filter_length_set_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (p : α → Bool) (hi : i < xs.length) (hp : p v = p (xs[i]'hi)) :
    ((xs.set i v).filter p).length = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      dsimp only [List.set, List.filter]; rw [hp]; cases p x <;> rfl
    | succ i =>
      dsimp only [List.set, List.filter]
      cases p x <;> simp [ih i (Nat.lt_of_succ_lt_succ hi) hp]

private theorem allocSlot_nested_extraPost {fastSmall : Bool}
    {sc req cnt pSc preq pPos physBudget slotsBudget physBudget2 slotsBudget2 physBudget3 slotsBudget3 : Nat}
    {st0 st1 st2 st3 : Pure.MallocngState} {m : BitVec 64} {pHdr3 : Option (BitVec 8 × BitVec 16)}
    (hrel1 : AllocSlotEmptyRingRel st0 st1)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hinv3 : Pure.MallocngStateInv st3) (hpPos : pPos < st3.groups.length)
    (hsc_bounds : sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ sc < pSc ∧ pSc ≤ 23)
    (hsw_fast : fastSmall = true →
      Pure.isSwissSmallChainSc sc = true ∧
      Pure.isSwissSmallChainSc pSc = true ∧
      Pure.sizeClassStride pSc + 16 ≤ Arm64.pageAlignUp (preq + 20))
    (hcnt2 : 2 ≤ cnt) (hcnt31 : cnt ≤ 31)
    (hpg_sc : (st3.groups[pPos]'hpPos).sc = pSc)
    (hpmask_ne : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hring3_sc : st3.activeRings[sc]? = some [])
    (hpIdx_slots : Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask < (st3.groups[pPos]'hpPos).slots.length)
    (hpSlot_eq : (st3.groups[pPos]'hpPos).slots[Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask]'hpIdx_slots = .free pHdr3)
    (hp3_pool : ∀ k, Pure.PoolStructInvWithInFlight st2 k → Pure.PoolStructInvExceptAt st3 pPos k)
    (hsl3 : Pure.slottedUserAllocCount st3 = Pure.slottedUserAllocCount st2)
    (hmm3 : Pure.mmap63UserAllocCount st3 = Pure.mmap63UserAllocCount st2)
    (hsla3 : ∀ gidLo, Pure.slottedUserAllocCountAfter st3 gidLo = Pure.slottedUserAllocCountAfter st2 gidLo)
    (hng3 : st2.nextGroupId ≤ st3.nextGroupId)
    (hgrps3 : AllocSlotGroupsRel st2 st3)
    (hmode3 : if fastSmall then
      AllocSlotFastSmallPost pSc preq st2 st3 pPos physBudget2 slotsBudget2 physBudget3 slotsBudget3
    else
      AllocSlotStdPost pSc preq st2 st3 physBudget2 slotsBudget2 physBudget3 slotsBudget3) :
    let pg := st3.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) }
    let childG := Pure.mkNestedChildGroup st3 pg pIdx 0 m sc (cnt - 1) (pg.stride - 4)
    let st4 : Pure.MallocngState := { st3 with
      usageByClass := st3.usageByClass.set sc
        (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (childG.lastIdx + 1)) }
    let st' := Pure.insertNestedGroupState st4 pPos pg' sc childG
    (fastSmall = false →
      AllocSlotStdPost sc req st0 st' physBudget slotsBudget physBudget3 slotsBudget3) →
    AllocSlotExtraPost fastSmall sc req st0 st' (st3.groups.set pPos pg').length
      physBudget slotsBudget physBudget3 slotsBudget3 := by
  intro pg pIdx pg' childG st4 st' hphys_rec_ok
  change pg.sc = pSc at hpg_sc
  obtain ⟨hsc19, hsc_ne16, hsc_ne18, hsc_lt_p, hpSc23⟩ := hsc_bounds
  obtain ⟨hpg_ua_map, hpg_ua_fm⟩ := set_free_nested_slots (gid := st3.nextGroupId)
    (req := pg.stride - 4) (off := 0) hpIdx_slots hpSlot_eq
  have hpg_ua : pg'.userAllocCount = pg.userAllocCount :=
    congrArg List.sum hpg_ua_map
  obtain ⟨hch_ua, hch_fm⟩ := replicate_free_slots (cnt - 1 + 1)
  have hex1 := AllocSlotExtraPost_of_preActRel false sc req (gPos := 0) (physBudget := 0) (slotsBudget := 0) hrel1.1
  have h10_ng := hrel1.1.2.2.2.2.2; have h21_ng := ham2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun k hp0 => ?_, ?_, ?_, fun gidLo => ?_, ?_, ⟨fun g' hg' => ?_, fun g0 hg0 => ?_⟩, ?_⟩
  · have hp2 := (AllocMetaCallStep.poolStructInvWithInFlight (hrel1.1.1 k hp0) ham2 hstep2).1
    have hins := Pure.PoolStructInvExceptAt_insertNestedGroup (pOff := 0) (lastIdx := cnt - 1)
      (parentReq := pg.stride - 4) (childMeta := m) hinv3 hpPos (hp3_pool (k + 1) hp2)
      (by omega : sc < pg.sc) (by omega : pg.sc < 48) (by omega : pg.sc ≤ 23)
      hpmask_ne hring3_sc ⟨hsc19, hsc_ne16, hsc_ne18, by omega⟩ (by omega : cnt - 1 < 32)
    have hst'_eq : st' = { Pure.insertNestedGroupState st3 pPos pg' sc childG with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (cnt - 1 + 1)) } := rfl
    rw [List.length_set, hst'_eq]; exact hins.2.1
  · rw [show Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st3 from
      filter_userAllocCount_set_append st3.groups pPos pg' childG _ hpPos rfl hpg_ua hch_ua,
      hsl3, show Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount st1 by
        unfold Pure.slottedUserAllocCount; rw [ham2.2.2.1], hex1.2.1]
  · rw [show Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st3 from
      filter_userAllocCount_set_append st3.groups pPos pg' childG _ hpPos rfl hpg_ua hch_ua,
      hmm3, show Pure.mmap63UserAllocCount st2 = Pure.mmap63UserAllocCount st1 by
        unfold Pure.mmap63UserAllocCount; rw [ham2.2.2.1], hex1.2.2.1]
  · rw [show Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st3 gidLo from
      filter_userAllocCount_set_append st3.groups pPos pg' childG _ hpPos rfl hpg_ua hch_ua,
      hsla3 gidLo, show Pure.slottedUserAllocCountAfter st2 gidLo = Pure.slottedUserAllocCountAfter st1 gidLo by
        unfold Pure.slottedUserAllocCountAfter; rw [ham2.2.2.1], hex1.2.2.2.1 gidLo]
  · dsimp only [st', Pure.insertNestedGroupState, st4]; omega
  · have hg3_step : ∀ g3 ∈ st3.groups,
        g'.groupId = g3.groupId → g'.sc = g3.sc → g'.lastIdx = g3.lastIdx →
        g'.mapPages = g3.mapPages → g'.stride = g3.stride →
        uaFilterMap g'.slots = uaFilterMap g3.slots →
        (∃ g0 ∈ st0.groups,
          g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
          g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride ∧
          uaFilterMap g'.slots = uaFilterMap g0.slots) ∨
        (st0.nextGroupId ≤ g'.groupId ∧ uaFilterMap g'.slots = []) := by
      intro g3 hg3 e1 e2 e3 e4 e5 e6
      rcases hgrps3.1 g3 hg3 with ⟨g2, hg2, f1, f2, f3, f4, f5, f6⟩ | ⟨hlo, hnil⟩
      · rw [ham2.2.2.1] at hg2
        obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg2
        have hi0 : i < st0.groups.length := hrel1.1.2.1 ▸ hi1
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrel1.1.2.2.1 i hi1 hi0
        exact Or.inl ⟨st0.groups[i]'hi0, List.getElem_mem hi0, e1.trans (f1.trans r1),
          e2.trans (f2.trans r2), e3.trans (f3.trans r3), e4.trans (f4.trans r4),
          e5.trans (f5.trans r5),
          e6.trans (f6.trans (congrArg _ r6))⟩
      · exact Or.inr ⟨by omega, e6.trans hnil⟩
    rcases List.mem_append.mp hg' with hset | hch
    · rcases mem_set_cases_nested hset with rfl | hg3
      · exact hg3_step pg (List.getElem_mem hpPos) rfl rfl rfl rfl rfl hpg_ua_fm
      · exact hg3_step g' hg3 rfl rfl rfl rfl rfl rfl
    · rw [List.mem_singleton] at hch; subst hch
      exact Or.inr ⟨by dsimp only [childG, Pure.mkNestedChildGroup]; omega, hch_fm⟩
  · obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
    obtain ⟨r1, r2, r3, r4, r5, _⟩ := hrel1.1.2.2.1 i hi1 hi0
    have hg2 : st1.groups[i]'hi1 ∈ st2.groups := by
      rw [ham2.2.2.1]; exact List.getElem_mem hi1
    obtain ⟨g3, hg3, f1, f2, f3, f4, f5⟩ := hgrps3.2 _ hg2
    obtain ⟨j, hj3, rfl⟩ := List.getElem_of_mem hg3
    have hj_set : j < (st3.groups.set pPos pg').length := by simp [hj3]
    have hmem_set : (st3.groups.set pPos pg')[j]'hj_set ∈ st3.groups.set pPos pg' :=
      List.getElem_mem hj_set
    by_cases hjp : j = pPos
    · subst hjp
      rw [List.getElem_set_self] at hmem_set
      refine ⟨pg', ?_, f1.trans r1, f2.trans r2, f3.trans r3, f4.trans r4, f5.trans r5⟩
      dsimp only [st', Pure.insertNestedGroupState, st4]
      exact List.mem_append_left _ hmem_set
    · rw [List.getElem_set_ne (Ne.symm hjp)] at hmem_set
      refine ⟨st3.groups[j]'hj3, ?_, f1.trans r1, f2.trans r2, f3.trans r3, f4.trans r4, f5.trans r5⟩
      dsimp only [st', Pure.insertNestedGroupState, st4]
      exact List.mem_append_left _ hmem_set
  · cases fastSmall
    · exact hphys_rec_ok rfl
    · rcases hstep2 with ⟨hma2_len, hfm2_len, hpb2_eq, hsb2_eq⟩ | ⟨hf, _⟩
      · obtain ⟨_, hsw_pSc, hp_str_pg⟩ := hsw_fast rfl
        simp only [↓reduceIte, AllocSlotFastSmallPost] at hmode3 ⊢
        rcases hmode3 with ⟨hma3_len, hcnt3, h3_cases⟩
        have hsum_st' : (st'.groups.map Pure.GroupDesc.physBytes).sum =
            (st3.groups.map Pure.GroupDesc.physBytes).sum := by
          dsimp only [st', Pure.insertNestedGroupState, st4]
          rw [List.map_append, List.sum_append, map_physBytes_set_eq st3.groups pPos pg' hpPos rfl]
          simp [childG, Pure.mkNestedChildGroup, Pure.GroupDesc.physBytes]
        have hphys10 : st1.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes :=
          List.ext_getElem (by simp [hrel1.1.2.1]) fun i hi1 hi0 => by
            simp only [List.getElem_map, Pure.GroupDesc.physBytes]
            rw [(hrel1.1.2.2.1 i (by simpa using hi1) (by simpa using hi0)).2.2.2.1]
        have hg'_root : ∀ g' ∈ st'.groups, 0 < g'.mapPages →
            ∃ g3 ∈ st3.groups, 0 < g3.mapPages ∧ g'.groupId = g3.groupId := by
          intro g' hg' hmp_pos
          rcases List.mem_append.mp hg' with hset | hch
          · rcases mem_set_cases_nested hset with rfl | hg3
            · exact ⟨pg, List.getElem_mem hpPos, hmp_pos, rfl⟩
            · exact ⟨g', hg3, hmp_pos, rfl⟩
          · rw [List.mem_singleton] at hch; subst hch
            simp [childG, Pure.mkNestedChildGroup] at hmp_pos
        have hg2_to0 : ∀ g2 ∈ st2.groups, ∃ g0 ∈ st0.groups, g2.groupId = g0.groupId := by
          intro g2 hg2; rw [ham2.2.2.1] at hg2
          obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg2
          have hi0 : i < st0.groups.length := hrel1.1.2.1 ▸ hi1
          exact ⟨st0.groups[i]'hi0, List.getElem_mem hi0, (hrel1.1.2.2.1 i hi1 hi0).1⟩
        refine ⟨by dsimp only [st', Pure.insertNestedGroupState, st4]; have := hrel1.1.2.2.2.1; omega, ?_, ?_⟩
        · dsimp only [st', Pure.insertNestedGroupState, st4]
          rw [List.length_append, List.length_set, List.length_singleton]
          have h21_len : st2.groups.length = st1.groups.length := congrArg List.length ham2.2.2.1
          have h10_len := hrel1.1.2.1; have h10_fm := hrel1.1.2.2.2.2.1; omega
        · rcases h3_cases with ⟨h3_no_root, h3_sum, hpb3_eq, hsb3_eq⟩ |
            ⟨newG, hnewG_mem, hnewG_mp, hnewG_gid, hnewG_empty2, hnewG_only, hnewG_sum,
             hpb3_add, hsb3_add, _, hnewG_sw, _⟩
          · refine Or.inl ⟨fun g' hg' hmp => ?_, by rw [hsum_st', h3_sum, ham2.2.2.1, hphys10], by omega, by omega⟩
            obtain ⟨g3, hg3, hg3_mp, hgid3⟩ := hg'_root g' hg' hmp
            obtain ⟨g2, hg2, hgid2⟩ := h3_no_root g3 hg3 hg3_mp
            obtain ⟨g0, hg0, hgid0⟩ := hg2_to0 g2 hg2
            exact ⟨g0, hg0, hgid3.trans (hgid2.trans hgid0)⟩
          · obtain ⟨j, hj3, rfl⟩ := List.getElem_of_mem hnewG_mem
            have hj_set : j < (st3.groups.set pPos pg').length := by simp [hj3]
            let newG_out := (st3.groups.set pPos pg')[j]'hj_set
            have hnewG_out_mem : newG_out ∈ st'.groups :=
              List.mem_append_left _ (List.getElem_mem hj_set)
            have hnf : newG_out.groupId = (st3.groups[j]'hj3).groupId ∧
                newG_out.sc = (st3.groups[j]'hj3).sc ∧ newG_out.lastIdx = (st3.groups[j]'hj3).lastIdx ∧
                newG_out.mapPages = (st3.groups[j]'hj3).mapPages ∧
                newG_out.stride = (st3.groups[j]'hj3).stride ∧
                newG_out.physBytes = (st3.groups[j]'hj3).physBytes := by
              by_cases hjp : j = pPos
              · subst hjp; dsimp only [newG_out]; rw [List.getElem_set_self]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              · dsimp only [newG_out]; rw [List.getElem_set_ne (Ne.symm hjp)]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨e_id, e_sc, e_li, e_mp, e_str, e_pb⟩ := hnf
            obtain ⟨hret_sc, hsc32, hsc29_imp, hli1, hmod_li2, hstr_ge, hphys_max⟩ :=
              hnewG_sw ⟨Or.inl hsw_pSc, hp_str_pg⟩
            have hsc29 := hsc29_imp hsw_pSc
            refine Or.inr ⟨newG_out, hnewG_out_mem, e_mp ▸ hnewG_mp, by omega,
              fun g0 hg0 hg0_sc => ?_, fun g' hg' hmp => ?_,
              by rw [hsum_st', hnewG_sum, ham2.2.2.1, hphys10, e_pb],
              by omega, by omega,
              fun h39 => False.elim (Nat.not_le.mpr (Nat.lt_of_le_of_lt hsc19 (by decide)) h39.1),
              fun _ => ?_,
              fun h36 => False.elim (Nat.ne_of_lt (Nat.lt_of_le_of_lt hsc19 (by decide)) h36.1)⟩
            · obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
              have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
              have hi2 : i < st2.groups.length := ham2.2.2.1.symm ▸ hi1
              have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [ham2.2.2.1]
              have hc2 : (st2.groups[i]'hi2).sc = (st3.groups[j]'hj3).sc := by
                rw [h21, (hrel1.1.2.2.1 i hi1 hi0).2.1, hg0_sc, e_sc]
              obtain ⟨ha2, hf2⟩ := hnewG_empty2 _ (List.getElem_mem hi2) hc2
              rw [h21, (hrel1.2.2 i hi1 hi0).1] at ha2; rw [h21, (hrel1.2.2 i hi1 hi0).2] at hf2
              exact ⟨ha2, hf2⟩
            · obtain ⟨g3, hg3, hg3_mp, hgid3⟩ := hg'_root g' hg' hmp
              rcases hnewG_only g3 hg3 hg3_mp with h_eq | ⟨g2, hg2, hgid2⟩
              · exact Or.inl (hgid3.trans (h_eq.trans e_id.symm))
              · obtain ⟨g0, hg0, hgid0⟩ := hg2_to0 g2 hg2
                exact Or.inr ⟨g0, hg0, hgid3.trans (hgid2.trans hgid0)⟩
            · rw [e_sc, e_li, e_str, e_pb]
              exact ⟨hret_sc, hsc32, fun _ => hsc29, hli1, hmod_li2, hstr_ge, hphys_max⟩
      · exact False.elim (Bool.noConfusion hf)

/-! ## 2. Full Nested Carving Branch (`allocSlot_new_nested_v4`) -/

/-- V4 call specification for `alloc_slot(int sc, size_t req)` (`2` args in `x0, x1`, `1` return in `x0`). -/
@[expose] def allocSlotV4CallSpec (vg : VaGranularity) (pl : LinkPlacement) (sc req : Nat)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastSmall : Bool := false) :
    V4CallSpec SepProp where
  cc := ccId2_1
  pre args :=
    match args with
    | [.int .w64 x0, .int .w64 x1] =>
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall).pre { x0 := x0, x1 := x1 }
    | _ => ⌜False⌝
  post _args rets :=
    match rets with
    | [.int .w64 rv] =>
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall).post {} { x0 := rv }
    | _ => ⌜False⌝

private theorem slotSep_free_split (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16)) :
    slotSep g (.free hdr3, idx) =
      (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        (match hdr3 with
          | none => ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit (g.slotAddr idx - 2#64) 2
          | some (b3, off16) =>
              ptsToU8 (g.slotAddr idx - 3#64) .full b3 ∗ ptsToU16 (g.slotAddr idx - 2#64) .full off16) ∗
        ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  have hsub3 : (g.slotAddr idx - 4#64) + 1#64 = g.slotAddr idx - 3#64 := by bv_omega
  have hsub2 : (g.slotAddr idx - 3#64) + 1#64 = g.slotAddr idx - 2#64 := by bv_omega
  cases hdr3 with
  | none =>
    unfold slotSep; dsimp only
    have hu3 : ptsToUninit (g.slotAddr idx - 3#64) 3 =
        (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit (g.slotAddr idx - 2#64) 2) := by
      rw [show (3 : Nat) = 1 + 2 from rfl, ptsToUninit_add (by decide)]
      change (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit ((g.slotAddr idx - 3#64) + 1#64) 2) = _
      rw [hsub2]
    rw [hu3]
  | some p =>
    rcases p with ⟨b3, off16⟩
    unfold slotSep; dsimp only
    have ha1 := ptsTo_append (addr := g.slotAddr idx - 4#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := [b3] ++ leBytes16 off16) (by simp [leBytes16])
    have ha2 := ptsTo_append (addr := g.slotAddr idx - 3#64) (dq := .full)
      (bs1 := [b3]) (bs2 := leBytes16 off16) (by simp [leBytes16])
    change (ptsTo (g.slotAddr idx - 4#64) .full ([0#8] ++ ([b3] ++ leBytes16 off16)) ∗ _) = _
    rw [ha1, sepConj_assoc]
    change (ptsTo _ .full [0#8] ∗ ptsTo ((g.slotAddr idx - 4#64) + 1#64) .full _ ∗ _) = _
    rw [hsub3, ha2]
    change (ptsTo _ .full [0#8] ∗ (ptsTo _ .full [b3] ∗ ptsTo ((g.slotAddr idx - 3#64) + 1#64) .full (leBytes16 off16)) ∗ _) = _
    rw [hsub2]
    rfl

private theorem blk91_arg_x0_bv {pSc : Nat} (hpSc : pSc < 48) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (BitVec.ofNat 64 pSc))) =
      BitVec.ofNat 32 pSc :=
  (by decide : ∀ s : Fin 48,
    BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (BitVec.ofNat 64 s.val))) =
      BitVec.ofNat 32 s.val) ⟨pSc, hpSc⟩

private theorem blk91_ret_bv {pIdx : Nat} (hpIdx : pIdx < 32) :
    ((BitVec.ofNat 64 pIdx &&& 0x80000000#64) != 0#64) = false ∧
    BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (BitVec.ofNat 64 pIdx)) = BitVec.ofNat 64 pIdx :=
  (by decide : ∀ k : Fin 32,
    ((BitVec.ofNat 64 k.val &&& 0x80000000#64) != 0#64) = false ∧
    BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (BitVec.ofNat 64 k.val)) = BitVec.ofNat 64 k.val) ⟨pIdx, hpIdx⟩

/-- Full V4 nested parent-slot carving branch from `alloc_slot+0x664` (`blk 89`, matching
    `hcont_89` of `allocSlot_new_cnt_v4`), parameterized by the self-recursive call specification
    `hRecCall` for strictly larger size classes `sc < psc < 48`. -/
theorem allocSlot_new_nested_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc req cnt : Nat} {st0 st1 st2 : Pure.MallocngState} {m : BitVec 64}
    {physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsctab : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRecCall : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      Pure.allocSlotMaxDepth psc < Pure.allocSlotMaxDepth sc →
      envCtx.calls asSymSelf ccId2_1
        (allocSlotV4CallSpec vg pl psc preq pst ppb psb fastSmall))
    (hsc : sc < 48)
    (_hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hinv0 : Pure.MallocngStateInv st0)
    (hrel1 : AllocSlotEmptyRingRel st0 st1)
    (hinv2 : Pure.MallocngStateInv st2) (hcarved2 : CarvedMetaOk st2 m)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hring2 : st2.activeRings[sc]? = some [])
    (hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]?)
    (htbl2 : st2.allocTable = st0.allocTable) (hmono2 : Pure.AllocSlotMetaMono st0 st2)
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget)
    (hmguard : fastSmall = false → metaShiftGuardAt vg st0 (if sc ≤ 23 then 25 - sc else 1))
    (hphys_lo2 : physBudget - 4096 ≤ physBudget2) (hphys_hi2 : physBudget2 ≤ physBudget)
    (hslots_lo2 : slotsBudget - 2 ≤ slotsBudget2) (hslots_hi2 : slotsBudget2 ≤ slotsBudget)
    (hphys_cap2 : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget2 ≤ maxHeapPhysInit vg)
    (hrcnt : ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt)
    (hcnt2 : 2 ≤ cnt) (hcnt31 : cnt ≤ 31)
    (hfit2048 : cnt * Pure.sizeClassStride sc + 16 ≤ 2048) :
    (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        onExit 89
        [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)), .int .w64 m,
          .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)),
          .int .w64 (BitVec.ofNat 64 cnt)] := by
  let preq := cnt * Pure.sizeClassStride sc + 12
  let pSc := Pure.sizeToClass preq
  obtain ⟨hsc_lt_p, hpSc23, hdepth_lt⟩ :=
    Pure.allocSlotMaxDepth_rec hsc hcnt2 (by omega : cnt ≤ 32) hfit2048
  change sc < pSc at hsc_lt_p
  change pSc ≤ 23 at hpSc23
  change Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc at hdepth_lt
  obtain ⟨hphys_rec, hslots_rec⟩ :=
    Pure.allocSlotPhysNeed_rec (req := req) hsc hcnt2 (by omega : cnt ≤ 32) hfit2048
  change Pure.allocSlotPhysNeed pSc preq + 4096 ≤ Pure.allocSlotPhysNeed sc req at hphys_rec
  change Pure.allocSlotSlotsNeed pSc + 2 ≤ Pure.allocSlotSlotsNeed sc at hslots_rec
  obtain ⟨hsc_bounds, hsw_fast, hmode_pre2⟩ := allocSlot_nested_parent_mode_pre
    hsc hcnt2 hcnt31 hfit2048 hrcnt hinv0 hinv2 hrel1 ham2 hstep2 hring2
    hphys_lo2 hslots_lo2 hmode_pre
  change sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ sc < pSc ∧ pSc ≤ 23 at hsc_bounds
  change fastSmall = true →
    Pure.isSwissSmallChainSc sc = true ∧ Pure.isSwissSmallChainSc pSc = true ∧
    Pure.sizeClassStride pSc + 16 ≤ Arm64.pageAlignUp (preq + 20) at hsw_fast
  change (if fastSmall then AllocSlotFastSmallPre pSc preq st2 physBudget2 slotsBudget2
    else Pure.allocSlotPhysNeed pSc preq ≤ physBudget2 ∧ Pure.allocSlotSlotsNeed pSc ≤ slotsBudget2) at hmode_pre2
  have hpSc48 : pSc < 48 := by omega
  have hpreq_lt : preq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
  have hpreq_sc : preq + 4 ≤ Pure.sizeClassStride pSc := Pure.sizeToClass_stride_ge hpreq_lt
  let F_89 : SepProp := allocaRes allocSlotFn.allocas ab ∗
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
    allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups ∗ F
  refine Entails.trans (Q := ctx ∗ F_89) (by dsimp only [F_89]; sep_frame) ?_
  refine step_nested_sizeToClass_v4 hSym hdeb hsctab hsc hcnt2 hcnt31 hfit2048 ?_
  change (ctx ∗ F_89) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab _ _ onExit 91
    [.int .w64 (BitVec.ofNat 64 preq), _, _, _, _, _, _, .int .w64 (BitVec.ofNat 64 pSc), _, _]
  -- `blk 91`: self-recursive `bl alloc_slot(pSc, preq)`
  have hmode_pre2_full :
      if fastSmall then AllocSlotFastSmallPre pSc preq st2 physBudget2 slotsBudget2
      else Pure.allocSlotPhysNeed pSc preq ≤ physBudget2 ∧
        Pure.allocSlotSlotsNeed pSc ≤ slotsBudget2 ∧
        metaShiftGuardAt vg st2 (if pSc ≤ 23 then 25 - pSc else 1) := by
    cases hfs : fastSmall
    · simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hmode_pre2 ⊢
      have hma1 : st1.metaAreas.length = st0.metaAreas.length := hrel1.1.2.2.2.1
      have hma2 : st2.metaAreas.length ≤ st1.metaAreas.length + 1 := by
        rcases hstep2 with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ <;> omega
      have hm2 : metaShiftGuardAt vg st2 (if pSc ≤ 23 then 25 - pSc else 1) := by
        refine metaShiftGuardAt_mono (hmguard hfs) ?_
        have hsc23 : sc ≤ 23 := by omega
        simp only [hsc23, hpSc23, ↓reduceIte]
        omega
      exact ⟨hmode_pre2.1, hmode_pre2.2, hm2⟩
    · simpa [hfs] using hmode_pre2
  let F_rec : SepProp := ctx ∗ allocaRes allocSlotFn.allocas ab ∗
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗ F
  wp_erased_enter
  wp_erased_pure
  refine Entails.trans ?_
    (ShallowHelpers.wpOps_cons_call_1_erased (P := F_rec)
      (QPost := fun rv => (allocSlotSpecMonoAt vg pl pSc preq st2 physBudget2 slotsBudget2 fastSmall).post {} { x0 := rv })
      (hRecCall pSc preq st2 physBudget2 slotsBudget2 hsc_lt_p hpSc48 hdepth_lt)
      (fun _ => Entails.refl _)
      (fun rets hne => by
        dsimp only [allocSlotV4CallSpec]
        cases rets with
        | nil => exact Entails.refl _
        | cons v vs =>
          cases v with
          | int w val =>
            cases w <;> try exact Entails.refl _
            cases vs with
            | nil => exact absurd rfl (hne val)
            | cons _ _ => exact Entails.refl _
          | _ => exact Entails.refl _)
      (fun rv => ?_))
  · simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    dsimp only [F_89, F_rec, allocSlotV4CallSpec, allocSlotSpecMonoAt, allocSlotSpecAt,
      allocSlotStateSepAt]
    have hpre_rec : pSc < 48 ∧ preq < Pure.MMAP_THRESHOLD ∧ preq + 4 ≤ Pure.sizeClassStride pSc ∧
        (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (BitVec.ofNat 64 pSc))).truncate 32 =
          BitVec.ofNat 32 pSc ∧
        BitVec.ofNat 64 preq = BitVec.ofNat 64 preq ∧
        Pure.MallocngStateInv st2 ∧
        (if fastSmall then AllocSlotFastSmallPre pSc preq st2 physBudget2 slotsBudget2
          else Pure.allocSlotPhysNeed pSc preq ≤ physBudget2 ∧
            Pure.allocSlotSlotsNeed pSc ≤ slotsBudget2 ∧
            metaShiftGuardAt vg st2 (if pSc ≤ 23 then 25 - pSc else 1)) ∧
        4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget2 ≤ maxHeapPhysInit vg :=
      ⟨hpSc48, hpreq_lt, hpreq_sc, blk91_arg_x0_bv hpSc48, rfl, hinv2, hmode_pre2_full, hphys_cap2⟩
    sep_frame
  -- Unpack recursive postcondition existentials & pure props:
  dsimp only [allocSlotSpecMonoAt, allocSlotSpecAt]
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun st3 => sepExists_elim fun pPos =>
    sepExists_elim fun pRest => sepExists_elim fun physBudget3 =>
    sepExists_elim fun slotsBudget3 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left ?_
  rintro ⟨hpPos, hok3, hmono3, hring3_p, hring_lt3_p, htbl3, hpmask_ne, hrv_eq,
    hp3_pool, hsl3, hmm3, hsla3, hng3, hgrps3, hmode3,
    hphys_hi3, hslots_hi3, hphys_cap3⟩
  let pg := st3.groups[pPos]'hpPos
  let pIdx := Pure.ctz32Pure pg.availMask
  obtain ⟨hinv3, _, hpg_sc, _, hpg_fit⟩ := Pure.AllocSlotPostOk.inv_of_le24 (by omega : pSc ≤ 24) hok3
  change pg.sc = pSc at hpg_sc
  change preq + 4 ≤ pg.stride at hpg_fit
  -- Disjointness of carved `m` from `st3.freeMetaRing` and `st3.groups`:
  refine Entails.trans (assert_pure_left (φ := m ∉ st3.freeMetaRing) (by
    dsimp only [F_rec]
    refine Entails.trans (Q := (ptsToU64 m .full 0#64 ∗ allocMetaStateSepAt vg pl st3 physBudget3 slotsBudget3) ∗
      (ctx ∗ allocaRes allocSlotFn.allocas ab ∗ allocSlotGroupsPostSepAt vg st3 pPos ∗
        ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗ F)) (by sep_frame) ?_
    exact Entails.trans (sepConj_elim_left _ _)
      (carved_not_in_freeMetaRing_sep (vg := vg) pl st3 physBudget3 slotsBudget3 m 0#64))) ?_
  refine pure_sepConj_elim_left fun hnf3 => ?_
  refine Entails.trans (assert_pure_left (φ := m ∉ st3.groups.map Pure.GroupDesc.metaAddr) (by
    dsimp only [F_rec]
    refine Entails.trans (Q := (ptsToU64 m .full 0#64 ∗ allocSlotGroupsPostSepAt vg st3 pPos) ∗
      (ctx ∗ allocaRes allocSlotFn.allocas ab ∗ allocMetaStateSepAt vg pl st3 physBudget3 slotsBudget3 ∗
        ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗ F)) (by sep_frame) ?_
    exact Entails.trans (sepConj_elim_left _ _)
      (carved_not_in_groupsPost_sep (vg := vg) st3 pPos m 0#64))) ?_
  refine pure_sepConj_elim_left fun hfr3 => ?_
  have hcarved3 : CarvedMetaOk st3 m :=
    CarvedMetaOk.of_metaMono hcarved2 hmono3 hinv3 (by omega : 0 < st3.groups.length) hnf3 hfr3
  -- Parent group properties (`pSc ≤ 23`):
  have hpg_mp0 : pg.lastIdx = 0 → pg.mapPages = 0 := by
    intro hl0
    rcases Nat.eq_zero_or_pos pg.mapPages with h0 | hpos
    · exact h0
    · have h28 := hinv3.single_mmap_sc_ge28 pg (List.getElem_mem hpPos) (by omega) hl0 hpos
      omega
  have hpg_str : pg.stride = Pure.sizeClassStride pSc := by
    unfold Pure.GroupDesc.stride
    refine (Pure.groupStride_multi_slot (by omega : pg.sc < 48) ?_).trans (by rw [hpg_sc])
    by_cases hl0 : pg.lastIdx = 0
    · exact Or.inr (hpg_mp0 hl0)
    · exact Or.inl hl0
  have hpg_str_4096 : pg.stride ≤ 4096 := by
    rw [hpg_str]
    exact (by decide : ∀ p : Fin 24, Pure.sizeClassStride p.val ≤ 4096) ⟨pSc, by omega⟩
  obtain ⟨_, hpIdx_slots, pHdr3, hpSlot_eq, _, _, _, _, _, hpg_last32, _, hpIdx_le, _, _⟩ :=
    Pure.AllocSlotPostOk.slot_free_props hpSc48 hok3
  change pIdx < pg.slots.length at hpIdx_slots
  change pg.slots[pIdx]'hpIdx_slots = .free pHdr3 at hpSlot_eq
  change pg.lastIdx < 32 at hpg_last32
  change pIdx ≤ pg.lastIdx at hpIdx_le
  have hpIdx32 : pIdx < 32 := by omega
  obtain ⟨_, hpg_ga_al16, _, _, hsl_lo, hsl_nz, hsl_al16, hva_end⟩ :=
    slotAddr_nested_props hinv3 hpPos hpSc23 hpg_sc hpg_str hpIdx_le
  change pg.groupAddr.toNat % 16 = 0 at hpg_ga_al16
  change 4 ≤ (pg.slotAddr pIdx).toNat at hsl_lo
  change pg.slotAddr pIdx ≠ 0#64 at hsl_nz
  change (pg.slotAddr pIdx).toNat % 16 = 0 at hsl_al16
  change (pg.slotAddr pIdx).toNat + (pg.stride - 4) < USER_VA_LIMIT at hva_end
  have hhead_p : activeHeadMetaAddr st3 pSc = pg.metaAddr :=
    activeHeadMetaAddr_of_head hinv3 hring3_p (List.getElem_mem hpPos) rfl
  -- Step remainder of `blk 91` -> `blk 92`:
  wp_erased_pure
  wp_erased_term
  change rv = BitVec.ofNat 64 pIdx at hrv_eq
  obtain ⟨hbit31, hrv_zext⟩ := blk91_ret_bv hpIdx32
  rw [hrv_eq, hbit31, hrv_zext]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Decompose `allocSlotGroupsPostSepAt vg st3 pPos` around `pg_pop` and `pIdx`:
  let pg_pop : Pure.GroupDesc := { pg with availMask := Pure.popLowestBit32 pg.availMask }
  have hpost_grps_eq : allocSlotGroupsPostSepAt vg st3 pPos =
      (slotSep pg (.free pHdr3, pIdx) ∗
        ptsToU64 pg.metaAddr .full pg.prevMeta ∗
        ptsToU64 (pg.metaAddr + 8#64) .full pg.nextMeta ∗
        ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        ptsToU32 (pg.metaAddr + 24#64) .full pg_pop.availMask ∗
        ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask ∗
        ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗
        groupHdrOnlySep pg ∗
        sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
        groupTailSepAt vg pg ∗
        sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos)) := by
    rw [allocSlotGroupsPostSepAt_eq_of_not_trimmed vg st3 hpPos
      (isTrimmedSingleMmapGroup_false_of_inv hinv3 hpPos hpmask_ne)]
    change sepList (groupSepAt vg) (st3.groups.set pPos pg_pop) = _
    rw [← sepList_set (groupSepAt vg) st3.groups pPos hpPos pg_pop]
    have hpIdx_pop : pIdx < pg_pop.slots.length := hpIdx_slots
    rw [groupSepAt_extract_slot (vg := vg) pg_pop pIdx hpIdx_pop]
    have hsl_pop : slotSep pg_pop (pg_pop.slots[pIdx]'hpIdx_pop, pIdx) = slotSep pg (.free pHdr3, pIdx) := by
      have hget : pg_pop.slots[pIdx]'hpIdx_pop = .free pHdr3 := hpSlot_eq
      rw [hget]; rfl
    rw [hsl_pop]
    unfold groupMetaOnlySep Pure.eraseAt
    have hgh : groupHdrOnlySep pg_pop = groupHdrOnlySep pg := rfl
    have hgt : groupTailSepAt vg pg_pop = groupTailSepAt vg pg := rfl
    have hsl_f : slotSep pg_pop = slotSep pg := slotSep_with_availMask pg (Pure.popLowestBit32 pg.availMask)
    rw [hgh, hgt, hsl_f]
    dsimp only [pg_pop]
    sep_perm
  -- Step `blk 92..93, 98 -> blk 99` (`step_parent_lookup_v4`):
  let F_pg_common : SepProp :=
    allocaRes allocSlotFn.allocas ab ∗
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
    ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗
    ptsToUninit (m + 28#64) 4 ∗ ptsToUninit (m + 32#64) 8 ∗
    slotSep pg (.free pHdr3, pIdx) ∗
    ptsToU64 pg.metaAddr .full pg.prevMeta ∗ ptsToU64 (pg.metaAddr + 8#64) .full pg.nextMeta ∗
    ptsToU32 (pg.metaAddr + 24#64) .full pg_pop.availMask ∗ ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask ∗
    groupHdrOnlySep pg ∗ sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
    groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F
  let F_lookup : SepProp := ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗ F_pg_common
  refine Entails.trans
    (Q := ctx ∗ allocMetaStateSepAt vg pl st3 physBudget3 slotsBudget3 ∗
      ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗ F_lookup)
    (by dsimp only [F_rec, F_lookup, F_pg_common]; rw [hpost_grps_eq, split_meta_uninit_24 m]; sep_frame) ?_
  refine step_parent_lookup_v4 (vg := vg) hSym hsctab hpSc23 hpg_sc hpg_last32 hpg_mp0 hpg_str hhead_p ?_
  -- Step `blk 99..106, 109 -> blk 110` (`step_enframe_nested_v4`):
  let F_enframe : SepProp :=
    ctx ∗ allocaRes allocSlotFn.allocas ab ∗
    allocMetaStateSepAt vg pl st3 physBudget3 slotsBudget3 ∗
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
    ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
    ptsToU64 pg.metaAddr .full pg.prevMeta ∗ ptsToU64 (pg.metaAddr + 8#64) .full pg.nextMeta ∗
    ptsToU32 (pg.metaAddr + 24#64) .full pg_pop.availMask ∗ ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask ∗
    ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗
    ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
    groupHdrOnlySep pg ∗ sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
    groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F
  refine Entails.trans
    (by dsimp only [F_lookup, F_pg_common, F_enframe]; rw [slotSep_free_split pg pIdx pHdr3]; sep_frame; exact sepConj_elim_right _ _)
    (step_enframe_nested_v4 (gid := st3.nextGroupId) (hdr3 := pHdr3) (F := F_enframe)
      hpSc23 hpIdx32 hcnt31 hpg_str fun w_flags0 hw_flags0 => ?_)
  -- Step `blk 110 -> blk 111 -> blk 65` (`step_8a0_to_4a4_nested_v4`):
  let F_8a0 : SepProp :=
    ctx ∗ allocaRes allocSlotFn.allocas ab ∗
    allocMetaStateSepAt vg pl st3 physBudget3 slotsBudget3 ∗
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
    ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗
    ptsToUninit (m + 28#64) 4 ∗ ptsToU64 (m + 32#64) .full w_flags0 ∗ F
  refine Entails.trans
    (Q := slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
      ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
      groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
      sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
      groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F_8a0)
    (by dsimp only [F_enframe, F_8a0, groupMetaOnlySep, pg_pop]; sep_frame) ?_
  have hfit_p : 12 + cnt * Pure.sizeClassStride sc ≤ pg.stride - 4 := by
    change cnt * Pure.sizeClassStride sc + 12 + 4 ≤ pg.stride at hpg_fit; omega
  refine step_8a0_to_4a4_nested_v4 (vg := vg) (m := m) hinv3 hpPos hpIdx_slots hsc hcnt2 hcnt31
    hpg_str_4096 hfit_p ?_
  -- Final shared group-init & enqueue (`allocSlot_group_init_v4`):
  let pg' : Pure.GroupDesc := { pg with
    availMask := Pure.popLowestBit32 pg.availMask
    slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) }
  let childG := Pure.mkNestedChildGroup st3 pg pIdx 0 m sc (cnt - 1) (pg.stride - 4)
  let usg4 := st3.usageByClass.set sc
    (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (childG.lastIdx + 1))
  let st4 : Pure.MallocngState := { st3 with usageByClass := usg4 }
  let st' := Pure.insertNestedGroupState st4 pPos pg' sc childG
  obtain ⟨hmc3, husg3, hunm3, hbnc3⟩ := inv_aux_lengths hinv3
  have haux4 := Pure.updateAuxCounters_inv (seq' := st3.seq) hinv3 hmc3
    (by dsimp only [usg4]; simp [husg3] : usg4.length = 48) hunm3 hbnc3
  have hinv4 : Pure.MallocngStateInv st4 := haux4.1
  have htbl4 : st4.allocTable = st3.allocTable := haux4.2
  have hring3_sc : st3.activeRings[sc]? = some [] := (hring_lt3_p sc hsc_lt_p).trans hring2
  have hcga_eq : pg.slotAddr pIdx + BitVec.ofNat 64 (16 * 0) = pg.slotAddr pIdx := by
    rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hc_str0 : Pure.groupStride sc (cnt - 1) 0 = Pure.sizeClassStride sc := by
    dsimp only [Pure.groupStride]; simp [hsc]
  have hcnt_sub : cnt - 1 + 1 = cnt := by omega
  have hins := Pure.insertNestedGroup_inv (st := st4) (pPos := pPos) (pOff := 0) (sc := sc)
    (lastIdx := cnt - 1) (parentReq := pg.stride - 4) (childMeta := m)
    hinv4 hpPos (by omega : sc < pg.sc) (by omega : pg.sc < 48)
    hpmask_ne hring3_sc hcarved3.nz hcarved3.carved hcarved3.not_free hcarved3.fresh
    (by omega : cnt - 1 < 32) (by decide : 0 ≤ 255) (by omega : 16 * 0 + (pg.stride - 4) + 4 ≤ pg.stride)
    (by rw [hcga_eq]; exact hsl_nz) (by rw [hcga_eq]; exact hsl_al16) (by rw [hcga_eq]; exact hva_end)
    (by rw [hcnt_sub, hc_str0]; omega) (by rw [hcnt_sub, hc_str0]; exact hfit_p)
    (by rw [hc_str0]; exact Nat.le_refl _)
  obtain ⟨_, _, _, hinv', htbl_st', hring'_lt4⟩ := hins
  change Pure.MallocngStateInv st' at hinv'
  change st'.allocTable = st4.allocTable at htbl_st'
  change ∀ k, k < sc → st'.activeRings[k]? = st4.activeRings[k]? at hring'_lt4
  have hgPos' : (st3.groups.set pPos pg').length < st'.groups.length := by
    simp [st', Pure.insertNestedGroupState, st4]
  have hget_child : st'.groups[(st3.groups.set pPos pg').length]'hgPos' = childG := by
    simp [st', Pure.insertNestedGroupState, st4]
  have hok_post : Pure.AllocSlotPostOk sc req st' (st3.groups.set pPos pg').length := by
    refine Pure.AllocSlotPostOk.of_inv hinv' hgPos' ?_ ?_ ?_
    · rw [hget_child]; rfl
    · rw [hget_child]; exact Pure.fullSlotMask32_ne_zero (by omega : cnt - 1 < 32)
    · rw [hget_child]; change req + 4 ≤ Pure.groupStride sc (cnt - 1) 0
      rw [hc_str0]; exact hreq_sc
  have hring'_sc : st'.activeRings[sc]? = some [childG.groupId] := by
    dsimp only [st', Pure.insertNestedGroupState, st4]
    rw [List.getElem?_set_self (by have := (inv_activeRings_wf hinv3).1; omega)]
  have hring'_lt : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]? := fun k hk =>
    (hring'_lt4 k hk).trans ((hring_lt3_p k (Nat.lt_trans hk hsc_lt_p)).trans (hring_lt2 k hk))
  have htbl_final : st'.allocTable = st0.allocTable :=
    htbl_st'.trans (htbl4.trans (htbl3.trans htbl2))
  obtain ⟨hact_head, hact_other⟩ :=
    activeHeadMetaAddr_insertNested (st := st4) (pPos := pPos) (sc := sc) (pg' := pg')
      (childG := childG) hinv4 hpPos hsc rfl rfl rfl
  have hnon_act : mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st' sc physBudget3 slotsBudget3 =
      mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st4 sc physBudget3 slotsBudget3 :=
    mallocCtxNonActiveSepAt_congr_ring _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl hact_other
  have hphys_cap' : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget3 ≤ maxHeapPhysInit vg := by
    have hsum_eq : (st'.groups.map Pure.GroupDesc.physBytes).sum =
        (st3.groups.map Pure.GroupDesc.physBytes).sum := by
      dsimp only [st', Pure.insertNestedGroupState, st4]
      rw [List.map_append, List.sum_append, map_physBytes_set_eq st3.groups pPos pg' hpPos rfl]
      simp [childG, Pure.mkNestedChildGroup, Pure.GroupDesc.physBytes]
    have hma_eq : st'.metaAreas.length = st3.metaAreas.length := rfl
    rw [hma_eq, hsum_eq]; exact hphys_cap3
  have hfm_eq : childG.freedMask =
      Pure.fullSlotMask32 childG.lastIdx &&& ~~~Pure.fullSlotMask32 childG.activeIdx := by
    dsimp only [childG, Pure.mkNestedChildGroup]; simp
  have hw_flags_eq : (w_flags0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 childG.mapPages <<< 12 := by
    dsimp only [childG, Pure.mkNestedChildGroup]; exact hw_flags0
  have hx21_4a4 : (BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32) = BitVec.ofNat 32 sc :=
    (by decide : ∀ s : Fin 48,
      (BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 0x3f#32) = BitVec.ofNat 32 s.val) ⟨sc, hsc⟩
  have hextra : AllocSlotExtraPost fastSmall sc req st0 st' (st3.groups.set pPos pg').length
      physBudget slotsBudget physBudget3 slotsBudget3 :=
    allocSlot_nested_extraPost hrel1 ham2 hstep2 hinv3 hpPos hsc_bounds hsw_fast
      hcnt2 hcnt31 hpg_sc hpmask_ne hring3_sc hpIdx_slots hpSlot_eq
      hp3_pool hsl3 hmm3 hsla3 hng3 hgrps3 hmode3 fun hff => by
        subst hff
        change AllocSlotStdPost pSc preq st2 st3 physBudget2 slotsBudget2 physBudget3 slotsBudget3 at hmode3
        refine ⟨budget_sub_rec hphys_rec hphys_lo2 hmode3.1,
          budget_sub_rec hslots_rec hslots_lo2 hmode3.2.1, fun husg0 => ?_, ?_⟩
        · have husg2 : ∀ c < 48, (∀ g ∈ st2.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
              (st2.usageByClass.getD c 0#64).toNat < 8 := by
            intro c hc hall2
            rw [ham2.2.2.2.2.1, hrel1.2.1]
            refine husg0 c hc fun g0 hg0 hg0_c => ?_
            obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
            have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
            have hi2 : i < st2.groups.length := ham2.2.2.1.symm ▸ hi1
            have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [ham2.2.2.1]
            have hc2 : (st2.groups[i]'hi2).sc = c := by rw [h21, (hrel1.1.2.2.1 i hi1 hi0).2.1, hg0_c]
            obtain ⟨ha2, hf2⟩ := hall2 _ (List.getElem_mem hi2) hc2
            rw [h21, (hrel1.2.2 i hi1 hi0).1] at ha2; rw [h21, (hrel1.2.2 i hi1 hi0).2] at hf2
            exact ⟨ha2, hf2⟩
          have hcap_rec : smallUsagePhysCap pSc preq + 4096 ≤ smallUsagePhysCap sc req := by
            have hsc23 : sc ≤ 23 := by have := hsc_bounds.1; omega
            unfold smallUsagePhysCap
            simp only [hsc23, hpSc23, ↓reduceIte]
            omega
          exact budget_sub_rec hcap_rec hphys_lo2 (hmode3.2.2.1 husg2)
        · have hgrel10 : Pure.GroupsSlotRel st0.groups st1.groups := ⟨hrel1.1.2.1, hrel1.1.2.2.1⟩
          have hphys10 : st1.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes :=
            List.ext_getElem (by simp [hrel1.1.2.1]) fun i hi1 hi0 => by
              simp only [List.getElem_map, Pure.GroupDesc.physBytes]
              rw [(hrel1.1.2.2.1 i (by simpa using hi1) (by simpa using hi0)).2.2.2.1]
          have hpu10 : Pure.heapPhysUsed st1 = Pure.heapPhysUsed st0 := by
            unfold Pure.heapPhysUsed; rw [hrel1.1.2.2.2.1, hphys10]
          have hpu21 : Pure.heapPhysUsed st2 + physBudget2 = Pure.heapPhysUsed st1 + physBudget :=
            hstep2.heapPhysUsed_eq ham2.2.2.1
          have hpu'3 : Pure.heapPhysUsed st' = Pure.heapPhysUsed st3 := by
            unfold Pure.heapPhysUsed; dsimp only [st', Pure.insertNestedGroupState, st4]
            rw [List.map_append, List.sum_append, map_physBytes_set_eq st3.groups pPos pg' hpPos rfl]
            simp [childG, Pure.mkNestedChildGroup, Pure.GroupDesc.physBytes]
          have hmc10 : Pure.mappedGroupCount st1 = Pure.mappedGroupCount st0 :=
            hgrel10.filter_len_eq (fun g => decide (0 < g.mapPages)) (fun _ _ _ _ _ e4 _ _ => by rw [e4])
          have hsu10 : Pure.heapSlotsUsed st1 = Pure.heapSlotsUsed st0 := by
            unfold Pure.heapSlotsUsed; rw [hrel1.1.2.2.2.1, hmc10]
          have hsu21 : Pure.heapSlotsUsed st1 + slotsBudget ≤ Pure.heapSlotsUsed st2 + slotsBudget2 :=
            hstep2.heapSlotsUsed_le ham2.2.2.1
          have hsu'3 : Pure.heapSlotsUsed st' = Pure.heapSlotsUsed st3 := by
            unfold Pure.heapSlotsUsed Pure.mappedGroupCount
            dsimp only [st', Pure.insertNestedGroupState, st4]
            rw [List.filter_append, List.length_append,
              filter_length_set_eq st3.groups pPos pg' _ hpPos rfl]
            have hch_f : ([childG].filter (fun g => decide (0 < g.mapPages))).length = 0 := by
              dsimp only [childG, Pure.mkNestedChildGroup]; rfl
            rw [hch_f, Nat.add_zero]
          have hpu32 := hmode3.2.2.2.1
          have hsu32 := hmode3.2.2.2.2.1
          have hcnt_eq : cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := by
            unfold ReachableSlotCnt at hrcnt; rw [ham2.2.2.2.2.1, hrel1.2.1] at hrcnt; exact hrcnt
          have hfull0 : ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
            intro g0 hg0 hg0_sc
            obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
            have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
            have hi2 : i < st2.groups.length := ham2.2.2.1.symm ▸ hi1
            have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [ham2.2.2.1]
            have hc2 : (st2.groups[i]'hi2).sc = sc := by rw [h21, (hrel1.1.2.2.1 i hi1 hi0).2.1, hg0_sc]
            obtain ⟨hav2, hfm2, _⟩ := Pure.empty_ring_group_all_nonFree hinv2 hsc hring2 (List.getElem_mem hi2) hc2
            rw [h21, (hrel1.2.2 i hi1 hi0).1] at hav2; rw [h21, (hrel1.2.2 i hi1 hi0).2] at hfm2
            exact ⟨hav2, hfm2⟩
          have hms20 : Pure.MetaSupplyStep st0 st2 := by
            rcases hstep2.metaSupplyStep with ⟨hma21, hcnt21⟩ | ⟨hf1, ha1, hma21, hf2, ha2⟩
            · exact Or.inl ⟨hma21.trans hrel1.1.2.2.2.1, hcnt21.trans hrel1.1.2.2.2.2.1⟩
            · have hzero0 : st0.freeMetaRing.length + st0.availMetaCount = 0 := by
                have h := hrel1.1.2.2.2.2.1; rw [hf1, ha1] at h; simpa using h.symm
              exact Or.inr ⟨List.eq_nil_of_length_eq_zero (by omega), by omega,
                hma21.trans (congrArg (· + 1) hrel1.1.2.2.2.1), hf2, ha2⟩
          refine ⟨by change Pure.heapPhysUsed st' + physBudget3 = _; rw [hpu'3, hpu32, hpu21, hpu10],
            by change _ ≤ Pure.heapSlotsUsed st' + slotsBudget3; rw [hsu'3, ← hsu10]; exact Nat.le_trans hsu21 hsu32,
            Pure.AllocSlotStepTrace.nested (pIdx := pIdx) (pHdr3 := pHdr3) (pg' := pg') (childG := childG)
              hsc_bounds ⟨hcnt2, hcnt31⟩ hcnt_eq hfit2048 ⟨rfl, rfl⟩ hfull0
              ⟨ham2.2.2.1 ▸ hgrel10, ham2.2.2.2.2.1.trans hrel1.2.1,
                fun i h2 h0 => by
                  have h1 : i < st1.groups.length := ham2.2.2.1 ▸ h2
                  simp only [ham2.2.2.1]; exact hrel1.2.2 i h1 h0,
                hms20⟩
              (fun k hp0 => (hstep2.poolStructInvWithInFlight (hrel1.1.1 k hp0) ham2).1)
              hmode3.2.2.2.2.2 hp3_pool
              ⟨hpPos, hpg_sc, hpIdx_slots,
                (List.getElem?_eq_getElem hpIdx_slots).trans (congrArg some hpSlot_eq),
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                by dsimp only [childG, Pure.mkNestedChildGroup]; rw [hcnt_sub],
                rfl, rfl, rfl⟩⟩
  have hgoal := allocSlot_group_init_v4 (vg := vg) (fastSmall := fastSmall)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit) (ctx := ctx) (F := F)
    (st0 := st0) (st_in := st3) (st' := st')
    (prevGroups := st3.groups.set pPos pg') (newG := childG) (w_flags0 := w_flags0)
    (x21 := BitVec.ofNat 64 sc) hSym hsc
    rfl rfl rfl rfl (Nat.le_refl _)
    (Nat.lt_of_le_of_lt (Nat.sub_le cnt 1) (Nat.lt_of_le_of_lt hcnt31 (by decide)))
    (by dsimp only [childG, Pure.mkNestedChildGroup]; decide)
    rfl hfm_eq hw_flags_eq hx21_4a4
    husg3 hring3_sc rfl hok_post
    (hmono2.trans (hmono3.trans (insertNestedGroupState_metaMono st3 pPos pg' sc childG)))
    hring'_sc hring'_lt htbl_final hact_head hnon_act
    hextra (Nat.le_trans hphys_hi3 hphys_hi2) (Nat.le_trans hslots_hi3 hslots_hi2) hphys_cap'
  have hch_cnt : childG.lastIdx + 1 = cnt := by dsimp only [childG, Pure.mkNestedChildGroup]; omega
  rw [hch_cnt] at hgoal
  refine Entails.trans ?_ hgoal
  dsimp only [F_8a0, childG, Pure.mkNestedChildGroup]; sep_frame

end VerifiedLibraries.Mallocng

end
