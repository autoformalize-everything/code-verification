/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnmap
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Recursive Return Postcondition, Spatial Disjointness & Queue/LL-SC Cut-Points (`NontrivialFreeNestedQueue`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

/-- Strengthened recursive return postcondition of `nontrivial_free` preserving exact `metaAreas` equality. -/
@[expose] def nontrivialFreeRecPostAt (vg : VaGranularity) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st0 : Pure.MallocngState) (g0 : Pure.GroupDesc) (physBudget slotsBudget stackRem : Nat) : BitVec 64 → SepProp :=
  fun pc => ⌜pc = rb0.x30⌝ ∗ ∃ₛ (rbOut : MachineRegs) (stOut : Pure.MallocngState) (unmapPages : Nat),
    ⌜CalleeSavedPreserved rb0 rbOut ∧
      Pure.MallocngStateInv stOut ∧
      (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stOut k) ∧
      stOut.allocTable = st0.allocTable ∧ stOut.metaAreas = st0.metaAreas ∧
      Pure.slottedUserAllocCount stOut = Pure.slottedUserAllocCount st0 ∧
      Pure.mmap63UserAllocCount stOut = Pure.mmap63UserAllocCount st0 ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter stOut gidLo = Pure.slottedUserAllocCountAfter st0 gidLo) ∧
      stOut.nextGroupId = st0.nextGroupId ∧ stOut.availMetaCount = st0.availMetaCount ∧
      stOut.groups.length + stOut.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length ∧
      (∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
      GroupsSubPreserved stOut.groups st0.groups ∧
      (stOut.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (st0.groups.map Pure.GroupDesc.physBytes).sum ∧
      (g0.sc = Pure.MMAP_SC → unmapPages = g0.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g0.groupId) ∧
      (g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc → unmapPages = g0.mapPages) ∧
      (Pure.PoolStructInv st0 → 39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0 → unmapPages = g0.mapPages) ∧
      (0 < unmapPages → ∃ g ∈ st0.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g.groupId)⌝ ∗
    regsOwn rbOut ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
    nontrivialFreeUnmapPayloadAt vg unmapPages rbOut.x0 rbOut.x1 ∗ allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗ sepList (groupSepAt vg) stOut.groups

abbrev nontrivialFreeRecPost (pl : LinkPlacement) (rb0 : MachineRegs)
    (st0 : Pure.MallocngState) (g0 : Pure.GroupDesc) (physBudget slotsBudget stackRem : Nat) : BitVec 64 → SepProp :=
  nontrivialFreeRecPostAt .gib64 pl rb0 st0 g0 physBudget slotsBudget stackRem

@[simp] theorem nontrivialFreeRecPostAt_gib64 :
    nontrivialFreeRecPostAt .gib64 = nontrivialFreeRecPost := rfl

theorem nontrivialFreeRecPost_to_retPost {vg : VaGranularity} (pl : LinkPlacement) (rb0 : MachineRegs)
    (st0 : Pure.MallocngState) (g0 : Pure.GroupDesc) (physBudget slotsBudget stackRem : Nat) (pc : BitVec 64) :
    nontrivialFreeRecPostAt vg pl rb0 st0 g0 physBudget slotsBudget stackRem pc ⊢
      nontrivialFreeRetPostAt vg pl rb0 st0 g0 physBudget slotsBudget stackRem pc := by
  unfold nontrivialFreeRecPostAt nontrivialFreeRetPostAt
  refine sepConj_mono Entails.rfl (sepExists_mono fun rbOut => sepExists_mono fun stOut => sepExists_mono fun unmapPages => ?_)
  refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ?_ Entails.rfl
  rcases hp with ⟨hcs,
    hinv, hpool, htbl, hma, hsl, hm63, hsla, hngid, hamc, hlen, hlast0, hsub, hphys, hmmap, htrim, h39, herase⟩
  exact ⟨hcs,
    hinv, fun hp0 => Pure.PoolStructInvWithInFlight_zero_iff.mp (hpool 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hp0)),
    htbl, congrArg List.length hma, hsl, hm63, hsla, hngid, hamc, hlen, hlast0, hsub, hphys, hmmap, htrim, h39, herase⟩

@[expose] def UserAllocCountsEq (st' st : Pure.MallocngState) : Prop :=
  Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
  Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
  ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo

theorem UserAllocCountsEq.refl (st : Pure.MallocngState) : UserAllocCountsEq st st :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem UserAllocCountsEq.trans {st2 st1 st0 : Pure.MallocngState}
    (h1 : UserAllocCountsEq st2 st1) (h2 : UserAllocCountsEq st1 st0) : UserAllocCountsEq st2 st0 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun gidLo => (h1.2.2 gidLo).trans (h2.2.2 gidLo)⟩

theorem UserAllocCountsEq_of_groups_eq {st' st : Pure.MallocngState} (h : st'.groups = st.groups) :
    UserAllocCountsEq st' st :=
  ⟨by unfold Pure.slottedUserAllocCount; rw [h],
   by unfold Pure.mmap63UserAllocCount; rw [h],
   fun gidLo => by unfold Pure.slottedUserAllocCountAfter; rw [h]⟩

private theorem filter_uac_eq_map (p : Pure.GroupDesc → Bool) (gs : List Pure.GroupDesc) :
    ((gs.filter p).map Pure.GroupDesc.userAllocCount).sum =
      (gs.map (fun g => if p g then g.userAllocCount else 0)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p g <;> simp [ih]

private theorem uac_map_set_eq {gs : List Pure.GroupDesc} {pos : Nat} (hpos : pos < gs.length)
    (g' : Pure.GroupDesc) (hsc : g'.sc = (gs[pos]'hpos).sc) (hgid : g'.groupId = (gs[pos]'hpos).groupId)
    (huac : g'.userAllocCount = (gs[pos]'hpos).userAllocCount)
    (p : Pure.GroupDesc → Bool)
    (hp : ∀ x y : Pure.GroupDesc, x.sc = y.sc → x.groupId = y.groupId → p x = p y) :
    (gs.set pos g').map (fun g => if p g then g.userAllocCount else 0) =
      gs.map (fun g => if p g then g.userAllocCount else 0) := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  by_cases hij : i = pos
  · subst hij; simp only [List.getElem_map, List.getElem_set_self, hp g' _ hsc hgid, huac]
  · simp [List.getElem_set_ne (Ne.symm hij)]

private theorem uac_map_upd_eq (gs : List Pure.GroupDesc) (upd : Pure.GroupDesc → Pure.GroupDesc)
    (hup : ∀ x : Pure.GroupDesc, (upd x).sc = x.sc ∧ (upd x).groupId = x.groupId ∧ (upd x).userAllocCount = x.userAllocCount)
    (p : Pure.GroupDesc → Bool)
    (hp : ∀ x y : Pure.GroupDesc, x.sc = y.sc → x.groupId = y.groupId → p x = p y) :
    (gs.map upd).map (fun g => if p g then g.userAllocCount else 0) =
      gs.map (fun g => if p g then g.userAllocCount else 0) := by
  rw [List.map_map]; refine List.map_congr_left fun x _ => ?_
  dsimp only [Function.comp]
  obtain ⟨h1, h2, h3⟩ := hup x
  rw [hp (upd x) x h1 h2, h3]

private theorem dequeueGroupMap_uac_fields (gid : Nat) (rAddrs : List (BitVec 64)) (rIds : List Nat)
    (x : Pure.GroupDesc) :
    (Pure.dequeueGroupMap gid rAddrs rIds x).sc = x.sc ∧
    (Pure.dequeueGroupMap gid rAddrs rIds x).groupId = x.groupId ∧
    (Pure.dequeueGroupMap gid rAddrs rIds x).userAllocCount = x.userAllocCount := by
  unfold Pure.dequeueGroupMap; split
  · exact ⟨rfl, rfl, rfl⟩
  · cases List.idxOf? x.groupId _ <;> exact ⟨rfl, rfl, rfl⟩

private theorem mk_UserAllocCountsEq_rel {st' st : Pure.MallocngState}
    (h : ∀ p : Pure.GroupDesc → Bool,
      (∀ x y : Pure.GroupDesc, x.sc = y.sc → x.groupId = y.groupId → p x = p y) →
      (st'.groups.map (fun g => if p g then g.userAllocCount else 0)).sum =
        (st.groups.map (fun g => if p g then g.userAllocCount else 0)).sum) :
    UserAllocCountsEq st' st :=
  ⟨by unfold Pure.slottedUserAllocCount; rw [filter_uac_eq_map, filter_uac_eq_map, h _ (fun _ _ hsc _ => by simp [hsc])],
   by unfold Pure.mmap63UserAllocCount; rw [filter_uac_eq_map, filter_uac_eq_map, h _ (fun _ _ hsc _ => by simp [hsc])],
   fun gidLo => by unfold Pure.slottedUserAllocCountAfter; rw [filter_uac_eq_map, filter_uac_eq_map, h _ (fun _ _ hsc hgid => by simp [hsc, hgid])]⟩

private theorem uac_sum_eraseAt (f : Pure.GroupDesc → Nat) {gs : List Pure.GroupDesc} {pos : Nat}
    (hpos : pos < gs.length) (hz : f (gs[pos]'hpos) = 0) :
    ((Pure.eraseAt gs pos).map f).sum = (gs.map f).sum := by
  unfold Pure.eraseAt
  induction gs generalizing pos with
  | nil => nomatch hpos
  | cons g gs ih =>
    cases pos with
    | zero => dsimp only [List.take, List.drop, List.getElem_cons_zero] at hz ⊢; simp [hz]
    | succ i =>
      dsimp only [List.take, List.drop, List.getElem_cons_succ] at hz ⊢
      simp only [List.cons_append, List.map_cons, List.sum_cons]
      rw [ih (Nat.lt_of_succ_lt_succ hpos) hz]

theorem userAllocCount_eq_zero_of_all_free {g : Pure.GroupDesc}
    (hfree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) :
    g.userAllocCount = 0 := by
  have h0 : g.slots.map Pure.slotUserAllocCount = List.replicate g.slots.length 0 := by
    apply List.ext_getElem (by simp)
    intro j hj1 _
    have hj : j < g.slots.length := by simpa using hj1
    obtain ⟨h3, heq⟩ := hfree j hj
    simp [heq, Pure.slotUserAllocCount]
  unfold Pure.GroupDesc.userAllocCount; rw [h0]; clear hfree h0
  induction g.slots.length with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem UserAllocCountsEq_markVacatedSlotFreed (st : Pure.MallocngState) (gPos idx : Nat) :
    UserAllocCountsEq (Pure.markVacatedSlotFreedState st gPos idx) st := by
  refine mk_UserAllocCountsEq_rel fun p hp => ?_
  unfold Pure.markVacatedSlotFreedState
  by_cases hlt : gPos < st.groups.length
  · rw [List.getElem?_eq_getElem hlt]; dsimp only
    congr 1; apply uac_map_set_eq hlt _ _ _ _ p hp <;> rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

theorem UserAllocCountsEq_activateHeadGroup (st : Pure.MallocngState) (gPos newAct : Nat) :
    UserAllocCountsEq (Pure.activateHeadGroupState st gPos newAct) st := by
  refine mk_UserAllocCountsEq_rel fun p hp => ?_
  unfold Pure.activateHeadGroupState
  by_cases hlt : gPos < st.groups.length
  · rw [List.getElem?_eq_getElem hlt]; dsimp only
    congr 1; apply uac_map_set_eq hlt _ _ _ _ p hp <;> rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

theorem UserAllocCountsEq_enqueueVacatedGroup (st : Pure.MallocngState) (gPos idx : Nat) :
    UserAllocCountsEq (Pure.enqueueVacatedGroupState st gPos idx) st := by
  refine mk_UserAllocCountsEq_rel fun p hp => ?_
  unfold Pure.enqueueVacatedGroupState
  cases st.groups[gPos]? with
  | none => rfl
  | some g =>
    dsimp only; congr 1
    refine uac_map_upd_eq _ _ (fun x => ?_) p hp
    unfold Pure.enqueueGroupMap; split
    · exact ⟨rfl, rfl, rfl⟩
    · cases List.idxOf? x.groupId _ <;> exact ⟨rfl, rfl, rfl⟩

theorem UserAllocCountsEq_unlinkAndEraseMmapGroup {st : Pure.MallocngState} {gPos : Nat}
    (optRIdx : Option Nat) (usage' : List (BitVec 64))
    (hgPos : gPos < st.groups.length) (hua0 : (st.groups[gPos]'hgPos).userAllocCount = 0) :
    UserAllocCountsEq (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage') st := by
  refine mk_UserAllocCountsEq_rel fun p hp => ?_
  unfold Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]
  have hz : (if p (st.groups[gPos]'hgPos) then (st.groups[gPos]'hgPos).userAllocCount else 0) = 0 := by
    rw [hua0]; split <;> rfl
  cases optRIdx with
  | none => exact uac_sum_eraseAt _ hgPos hz
  | some rIdx =>
    dsimp only
    rw [uac_map_upd_eq _ _ (dequeueGroupMap_uac_fields _ _ _) p hp]
    exact uac_sum_eraseAt _ hgPos hz

theorem UserAllocCountsEq_eraseNestedGroup {st : Pure.MallocngState}
    {gPos pPos pidx cgid preq poff : Nat} (phdr3 : BitVec 8 × BitVec 16)
    (optRIdx : Option Nat) (usage' : List (BitVec 64))
    (hgPos : gPos < st.groups.length) (hpPos : pPos < st.groups.length) (hp_ne_g : pPos ≠ gPos)
    (hpidx : pidx < (st.groups[pPos]'hpPos).slots.length)
    (hsl : (st.groups[pPos]'hpPos).slots[pidx]'hpidx = .nestedGroup cgid preq poff)
    (hua0 : (st.groups[gPos]'hgPos).userAllocCount = 0) :
    UserAllocCountsEq (Pure.eraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage') st := by
  refine mk_UserAllocCountsEq_rel fun p hp => ?_
  unfold Pure.eraseNestedGroupState; rw [List.getElem?_eq_getElem hgPos, List.getElem?_eq_getElem hpPos]; dsimp only
  let pg := st.groups[pPos]'hpPos
  let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
  have hpg_uac : pg'.userAllocCount = pg.userAllocCount := by
    unfold Pure.GroupDesc.userAllocCount; dsimp only [pg']
    congr 1; apply List.ext_getElem (by simp); intro i hi1 _
    by_cases hij : i = pidx
    · subst hij; dsimp only [pg]; simp only [List.getElem_map, List.getElem_set_self, hsl, Pure.slotUserAllocCount]
    · simp [List.getElem_set_ne (Ne.symm hij)]
  have hgPos_set : gPos < (st.groups.set pPos pg').length := by simp [hgPos]
  have hg_eq : (st.groups.set pPos pg')[gPos]'hgPos_set = st.groups[gPos]'hgPos :=
    List.getElem_set_ne hp_ne_g hgPos_set
  have hz : (if p ((st.groups.set pPos pg')[gPos]'hgPos_set) then
      ((st.groups.set pPos pg')[gPos]'hgPos_set).userAllocCount else 0) = 0 := by
    rw [hg_eq, hua0]; split <;> rfl
  have hset_sum : ((st.groups.set pPos pg').map (fun g => if p g then g.userAllocCount else 0)).sum =
      (st.groups.map (fun g => if p g then g.userAllocCount else 0)).sum := by
    rw [uac_map_set_eq hpPos pg' rfl rfl hpg_uac p hp]
  cases optRIdx with
  | none => exact (uac_sum_eraseAt _ hgPos_set hz).trans hset_sum
  | some rIdx =>
    dsimp only
    rw [uac_map_upd_eq _ _ (dequeueGroupMap_uac_fields _ _ _) p hp]
    exact (uac_sum_eraseAt _ hgPos_set hz).trans hset_sum

theorem initDone_eq_one_of_metaArea {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st)
    {ma : Pure.MetaAreaDesc} (hma : ma ∈ st.metaAreas) : st.initDone = 1 := by
  have hle1 := hinv.1
  by_cases h0 : st.initDone = 0
  · have hemp := (hinv.2.2.2.2.2.2.2.2.1 h0).2.2.2.2.1
    rw [hemp] at hma; cases hma
  · omega

theorem groupMetaOnlySep_not_mem_freeMetaRing {vg : VaGranularity} (g : Pure.GroupDesc) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    (groupMetaOnlySep g ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢ ⌜g.metaAddr ∉ st.freeMetaRing⌝ := by
  by_cases hmem : g.metaAddr ∈ st.freeMetaRing
  · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    have hzi : i < st.freeMetaRing.zipIdx.length := by simp [hi]
    have hzi_eq : st.freeMetaRing.zipIdx[i]'hzi = (g.metaAddr, i) := by simp [heq]
    obtain ⟨hsplit, _⟩ := sepList_pos_split (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx hzi (g.metaAddr, i)
    have h1 : groupMetaOnlySep g ⊢ ptsTo g.metaAddr .full (leBytes64 g.prevMeta) := by
      unfold groupMetaOnlySep ptsToU64; exact sepConj_elim_left _ _
    have h2 : allocMetaStateSepAt vg pl st physBudget slotsBudget ⊢
        ptsTo g.metaAddr .full (leBytes64 (Pure.ringPrev st.freeMetaRing i)) := by
      unfold allocMetaStateSepAt
      refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_left _ _) ?_)))))
      rw [hsplit, hzi_eq]; unfold freeMetaNodeSep ptsToU64; dsimp only
      exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
    exact Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (ptsTo_disjoint_full (by simp) (by simp)) (pure_elim False.elim))
  · exact pure_intro hmem

theorem groupMetaOnlySep_not_mem_groups {vg : VaGranularity} (g : Pure.GroupDesc) (gs : List Pure.GroupDesc) :
    (groupMetaOnlySep g ∗ sepList (groupSepAt vg) gs) ⊢ ⌜g.metaAddr ∉ gs.map Pure.GroupDesc.metaAddr⌝ := by
  by_cases hmem : g.metaAddr ∈ gs.map Pure.GroupDesc.metaAddr
  · obtain ⟨gx, hgx_mem, hgx_eq⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx_mem
    obtain ⟨hsplit, _⟩ := sepList_pos_split (groupSepAt vg) gs hi (gs[i]'hi)
    have h1 : groupMetaOnlySep g ⊢ ptsTo g.metaAddr .full (leBytes64 g.prevMeta) := by
      unfold groupMetaOnlySep ptsToU64; exact sepConj_elim_left _ _
    have h2 : sepList (groupSepAt vg) gs ⊢ ptsTo g.metaAddr .full (leBytes64 (gs[i]'hi).prevMeta) := by
      rw [hsplit, groupSepAt_eq_links (gs[i]'hi), hgx_eq]; unfold ptsToU64
      exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
    exact Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (ptsTo_disjoint_full (by simp) (by simp)) (pure_elim False.elim))
  · exact pure_intro hmem

/-- V4 2-register return postcondition for `nontrivial_free` (matching `nontrivialFreeRecPostAt`). -/
@[expose] def nfV4RecPostAt (vg : VaGranularity) (pl : LinkPlacement)
    (st0 : Pure.MallocngState) (g0 : Pure.GroupDesc) (physBudget slotsBudget : Nat) : List Val → SepProp :=
  fun rets => ∃ₛ (x0 x1 : BitVec 64) (stOut : Pure.MallocngState) (unmapPages : Nat),
    ⌜rets = [.int .w64 x0, .int .w64 x1] ∧
      Pure.MallocngStateInv stOut ∧
      (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stOut k) ∧
      stOut.allocTable = st0.allocTable ∧ stOut.metaAreas = st0.metaAreas ∧
      Pure.slottedUserAllocCount stOut = Pure.slottedUserAllocCount st0 ∧
      Pure.mmap63UserAllocCount stOut = Pure.mmap63UserAllocCount st0 ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter stOut gidLo = Pure.slottedUserAllocCountAfter st0 gidLo) ∧
      stOut.nextGroupId = st0.nextGroupId ∧ stOut.availMetaCount = st0.availMetaCount ∧
      stOut.groups.length + stOut.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length ∧
      (∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
      GroupsSubPreserved stOut.groups st0.groups ∧
      (stOut.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (st0.groups.map Pure.GroupDesc.physBytes).sum ∧
      (g0.sc = Pure.MMAP_SC → unmapPages = g0.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g0.groupId) ∧
      (g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc → unmapPages = g0.mapPages) ∧
      (Pure.PoolStructInv st0 → 39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0 → unmapPages = g0.mapPages) ∧
      (0 < unmapPages → ∃ g ∈ st0.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g.groupId)⌝ ∗
    nontrivialFreeUnmapPayloadAt vg unmapPages x0 x1 ∗
    allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
    sepList (groupSepAt vg) stOut.groups

theorem nfV4RecPostAt_intro {vg : VaGranularity} {pl : LinkPlacement}
    {st0 stOut : Pure.MallocngState} {g0 : Pure.GroupDesc}
    {x0 x1 : BitVec 64} {unmapPages physBudget slotsBudget : Nat} {F : SepProp}
    (hinvOut : Pure.MallocngStateInv stOut)
    (hpoolOut : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stOut k)
    (htblOut : stOut.allocTable = st0.allocTable) (hma_eq : stOut.metaAreas = st0.metaAreas)
    (hslOut : UserAllocCountsEq stOut st0)
    (hmetaCnt : stOut.nextGroupId = st0.nextGroupId ∧ stOut.availMetaCount = st0.availMetaCount ∧
      stOut.groups.length + stOut.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length)
    (hlast0Out : ∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsubOut : GroupsSubPreserved stOut.groups st0.groups)
    (hphys_sum : (stOut.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (st0.groups.map Pure.GroupDesc.physBytes).sum)
    (hmmap_eq : g0.sc = Pure.MMAP_SC → unmapPages = g0.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g0.groupId)
    (htrim_eq : g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc → unmapPages = g0.mapPages)
    (h39_eq : Pure.PoolStructInv st0 → 39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0 → unmapPages = g0.mapPages)
    (herase : 0 < unmapPages → ∃ g ∈ st0.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g.groupId) :
    (nontrivialFreeUnmapPayloadAt vg unmapPages x0 x1 ∗ allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
      sepList (groupSepAt vg) stOut.groups ∗ F) ⊢
      nfV4RecPostAt vg pl st0 g0 physBudget slotsBudget [.int .w64 x0, .int .w64 x1] := by
  unfold nfV4RecPostAt
  refine Entails.trans (by sep_perm : _ ⊢ (nontrivialFreeUnmapPayloadAt vg unmapPages x0 x1 ∗
      allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗ sepList (groupSepAt vg) stOut.groups) ∗ F) ?_
  refine Entails.trans (sepConj_elim_left _ F) ?_
  refine Entails.trans ?_ (sepExists_intro _ x0)
  refine Entails.trans ?_ (sepExists_intro _ x1)
  refine Entails.trans ?_ (sepExists_intro _ stOut)
  refine Entails.trans ?_ (sepExists_intro _ unmapPages)
  exact pure_sepConj_intro_left ⟨rfl, hinvOut, hpoolOut, htblOut, hma_eq,
      hslOut.1, hslOut.2.1, hslOut.2.2, hmetaCnt.1, hmetaCnt.2.1, hmetaCnt.2.2,
      hlast0Out, hsubOut, hphys_sum, hmmap_eq, htrim_eq, h39_eq, herase⟩ Entails.rfl

theorem nf_v4_rec_epilogue_blk78 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st0 stOut : Pure.MallocngState} {g0 : Pure.GroupDesc}
    {x0 x1 : BitVec 64} {unmapPages physBudget slotsBudget : Nat} {F : SepProp}
    (hinvOut : Pure.MallocngStateInv stOut)
    (hpoolOut : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stOut k)
    (htblOut : stOut.allocTable = st0.allocTable) (hma_eq : stOut.metaAreas = st0.metaAreas)
    (hslOut : UserAllocCountsEq stOut st0)
    (hmetaCnt : stOut.nextGroupId = st0.nextGroupId ∧ stOut.availMetaCount = st0.availMetaCount ∧
      stOut.groups.length + stOut.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length)
    (hlast0Out : ∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsubOut : GroupsSubPreserved stOut.groups st0.groups)
    (hphys_sum : (stOut.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (st0.groups.map Pure.GroupDesc.physBytes).sum)
    (hmmap_eq : g0.sc = Pure.MMAP_SC → unmapPages = g0.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g0.groupId)
    (htrim_eq : g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc → unmapPages = g0.mapPages)
    (h39_eq : Pure.PoolStructInv st0 → 39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0 → unmapPages = g0.mapPages)
    (herase : 0 < unmapPages → ∃ g ∈ st0.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g.groupId) :
    (nontrivialFreeUnmapPayloadAt vg unmapPages x0 x1 ∗ allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
      sepList (groupSepAt vg) stOut.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st0 g0 physBudget slotsBudget) 78 [.int .w64 x0, .int .w64 x1] :=
  nf_v4_blk78 (nfV4RecPostAt_intro hinvOut hpoolOut htblOut hma_eq hslOut hmetaCnt hlast0Out hsubOut
    hphys_sum hmmap_eq htrim_eq h39_eq herase)

private def groupFreeBodySepRec (vg : VaGranularity) (g : Pure.GroupDesc) (pNew nNew : BitVec 64) : SepProp :=
  ptsToU64 g.metaAddr .full pNew ∗ ptsToU64 (g.metaAddr + 8#64) .full nNew ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g

private theorem groupSep_eq_freeBodyRec {vg : VaGranularity} (g : Pure.GroupDesc) (pNew nNew : BitVec 64) (fm : BitVec 32) :
    groupSepAt vg { g with prevMeta := pNew, nextMeta := nNew, freedMask := fm } = (ptsToU32 (g.metaAddr + 28#64) .full fm ∗ groupFreeBodySepRec vg g pNew nNew) := by
  rw [groupSepAt_eq_parts, (by funext _; rfl : slotSep _ = slotSep g)]
  change (groupMetaOnlySep _ ∗ groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) = _
  unfold groupMetaOnlySep groupFreeBodySepRec; dsimp only; ac_rfl

private theorem nf_v4_llsc_epilogue_rec_blk75 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {GRest : SepProp} {pl : LinkPlacement} {st0 stOut : Pure.MallocngState} {g0 g : Pure.GroupDesc}
    {idx physBudget slotsBudget fuel : Nat} {pNew nNew : BitVec 64} {fm : BitVec 32}
    (hm_al : g.metaAddr.toNat % 8 = 0) (hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hinvOut : Pure.MallocngStateInv stOut)
    (hpoolOut : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stOut k)
    (hreasm : (groupSepAt vg { g with prevMeta := pNew, nextMeta := nNew, freedMask := fm ||| (1#32 <<< idx) } ∗ GRest) = sepList (groupSepAt vg) stOut.groups)
    (htblOut : stOut.allocTable = st0.allocTable) (hma_eq : stOut.metaAreas = st0.metaAreas)
    (hslOut : UserAllocCountsEq stOut st0)
    (hmetaCnt : stOut.nextGroupId = st0.nextGroupId ∧ stOut.availMetaCount = st0.availMetaCount ∧
      stOut.groups.length + stOut.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length)
    (hlast0Out : ∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsubOut : GroupsSubPreserved stOut.groups st0.groups)
    (hphys_sum : (stOut.groups.map Pure.GroupDesc.physBytes).sum = (st0.groups.map Pure.GroupDesc.physBytes).sum)
    (hg0_not_mmap : g0.sc ≠ Pure.MMAP_SC)
    (htrim_imp : ¬(g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc))
    (h39_imp : Pure.PoolStructInv st0 → ¬(39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0)) :
    (exclFuel fuel ∗ allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
      ptsToU32 (g.metaAddr + 28#64) .full fm ∗ groupFreeBodySepRec vg g pNew nNew ∗ GRest) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st0 g0 physBudget slotsBudget) 75
        [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 g.metaAddr] := by
  obtain ⟨_, _, _, _, hm28_al, _⟩ := metaAddr_off_bounds hm_al hm_lim
  refine Entails.trans (by sep_perm : _ ⊢ exclFuel fuel ∗ ptsToU32 (g.metaAddr + 28#64) .full fm ∗
      (allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗ groupFreeBodySepRec vg g pNew nNew ∗ GRest)) ?_
  refine nf_v4_blk75 hm28_al ?_
  refine Entails.trans ?_ (nfV4RecPostAt_intro (vg := vg) (pl := pl) (st0 := st0) (stOut := stOut) (g0 := g0)
    (x0 := 0#64) (x1 := 0#64) (unmapPages := 0) (F := emp)
    hinvOut hpoolOut htblOut hma_eq hslOut hmetaCnt hlast0Out hsubOut
    (by rw [Nat.zero_mul, Nat.add_zero]; exact hphys_sum)
    (fun hm => absurd hm hg0_not_mmap) (fun ht => absurd ht htrim_imp) (fun hp0 h39 => absurd h39 (h39_imp hp0))
    (fun h0 => absurd h0 (Nat.lt_irrefl 0)))
  rw [BitVec.or_comm, ← hreasm, groupSep_eq_freeBodyRec]
  unfold nontrivialFreeUnmapPayloadAt; simp only [beq_self_eq_true, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨trivial, trivial⟩ (by sep_perm)

theorem nf_v4_rec_llsc_blk75 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState} {gPos idx physBudget slotsBudget fuel : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc_in_ring : let g := st.groups[gPos]'hvac.1
      g.sc < 48 ∧ Pure.sizeClassStride g.sc ≤ g.stride ∧ ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc)
    (hbranch : let g := st.groups[gPos]'hvac.1
      (1#32 <<< idx) + (g.freedMask ||| g.availMask) ≠ Pure.fullSlotMask32 g.lastIdx ∨
      (0 < g.mapPages ∧ Pure.sizeClassStride g.sc ≤ g.stride ∧ 7 ≤ g.sc ∧ g.sc < 39 ∧
        st.activeRings[g.sc]? = some [g.groupId])) :
    (exclFuel fuel ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 75
        [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 (st.groups[gPos]'hvac.1).metaAddr] := by
  obtain ⟨g, hg_def⟩ : ∃ g, st.groups[gPos]'hvac.1 = g := ⟨_, rfl⟩
  obtain ⟨_, hm_al, hm_lim⟩ := vacated_metaAddr_props hvac; rw [hg_def] at hm_al hm_lim
  obtain ⟨hinvOut, htblOut, hmaOut, _, _, hphysOut⟩ := Pure.markVacatedSlotFreed_inv hvac hsc_in_ring
  let stOut := Pure.markVacatedSlotFreedState st gPos idx; let gOut : Pure.GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
  have hstOut_eq : stOut = { st with groups := st.groups.set gPos gOut } := by unfold stOut Pure.markVacatedSlotFreedState; rw [List.getElem?_eq_getElem hvac.1, hg_def]
  have hmeta_set : allocMetaStateSepAt vg pl st physBudget slotsBudget = allocMetaStateSepAt vg pl stOut physBudget slotsBudget := by
    rw [hstOut_eq]; exact allocMetaStateSepAt_set_group pl st gPos gOut hvac.1 (by rw [hg_def]) (by rw [hg_def]) _ _
  have hreasm : (groupSepAt vg gOut ∗ sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) = sepList (groupSepAt vg) stOut.groups := by
    rw [show stOut.groups = st.groups.set gPos gOut by rw [hstOut_eq]]; exact sepList_set (groupSepAt vg) st.groups gPos hvac.1 gOut
  have hpool_and_unmap :
      (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stOut k) ∧
      g.sc ≠ Pure.MMAP_SC ∧
      ¬(g.sc < 48 ∧ g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.stride < Pure.sizeClassStride g.sc) ∧
      (Pure.PoolStructInv st → ¬(39 ≤ g.sc ∧ g.sc < 48 ∧ 0 < g.mapPages ∧ g.userAllocCount = 0)) := by
    rcases hbranch with hnall | ⟨hmp, hstr, hsc7, hsc39, hring⟩
    · obtain ⟨his_af, _, hnot_mmap, hlast_ne0, _, hno39⟩ := vacated_not_allfree_props hvac hnall
      refine ⟨fun k hp => ?_, by rwa [← hg_def], fun h => by rw [← hg_def] at h; exact hlast_ne0 h.2.1,
        fun hp0 h => by rw [← hg_def] at h; exact hno39 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hp0) h⟩
      dsimp only [stOut]; rw [markVacatedSlotFreedState_eq_freeSlotInGroupState]
      exact (Pure.PoolStructInvWithInFlight_freeSlotInGroup_notAllFree hp hvac.1 his_af).1
    · refine ⟨fun k hp => ?_, by rw [hg_def] at hsc39; unfold Pure.MMAP_SC; omega,
        fun h => by rw [hg_def] at hstr; omega, fun _ h => by rw [hg_def] at hsc39; omega⟩
      dsimp only [stOut]; rw [markVacatedSlotFreedState_eq_freeSlotInGroupState]
      exact (Pure.PoolStructInvWithInFlight_freeSlotInGroup_singletonRetain hp hvac.1 hmp hstr hsc7 hsc39 hring).1
  have hmetaCnt : stOut.nextGroupId = st.nextGroupId ∧ stOut.availMetaCount = st.availMetaCount ∧
      stOut.groups.length + stOut.freeMetaRing.length = st.groups.length + st.freeMetaRing.length := by
    rw [hstOut_eq]; exact ⟨rfl, rfl, by simp [List.length_set]⟩
  rw [hg_def]
  refine Entails.trans ?_ (nf_v4_llsc_epilogue_rec_blk75 (fuel := fuel) hm_al hm_lim hinvOut
    hpool_and_unmap.1 hreasm htblOut hmaOut (UserAllocCountsEq_markVacatedSlotFreed st gPos idx) hmetaCnt
    (markVacatedSlotFreedState_last0_sc hlast0_st) (GroupsSubPreserved_markVacatedSlotFreed st gPos idx)
    hphysOut hpool_and_unmap.2.1 hpool_and_unmap.2.2.1 hpool_and_unmap.2.2.2)
  rw [sepList_extract (groupSepAt vg) st.groups gPos hvac.1, hg_def, groupSep_eq_freeBodyRec g g.prevMeta g.nextMeta g.freedMask, hmeta_set]; sep_perm

private theorem ashr32_shl32_lt48 {sc : Nat} (hsc : sc < 48) :
    (BitVec.ofNat 64 sc <<< 32).sshiftRight 32 = BitVec.ofNat 64 sc :=
  (show ∀ k : Fin 48, (BitVec.ofNat 64 k.val <<< 32).sshiftRight 32 = BitVec.ofNat 64 k.val by decide) ⟨sc, hsc⟩

private theorem filter_map_eq_rec {gs : List Pure.GroupDesc} (upd : Pure.GroupDesc → Pure.GroupDesc)
    (p : Pure.GroupDesc → Bool) (hp : ∀ x, p (upd x) = p x) (hunch : ∀ x ∈ gs, p x = true → upd x = x) :
    (gs.map upd).filter p = gs.filter p := by
  induction gs with | nil => rfl | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, hp x]
    cases hpx : p x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih fun y hy => hunch y (List.mem_cons_of_mem x hy)
    · rw [hunch x List.mem_cons_self hpx, ih fun y hy => hunch y (List.mem_cons_of_mem x hy)]

theorem vacated_stw_facts_pub {st : Pure.MallocngState} {gPos idx : Nat} (hvac : Pure.VacatedSlotState st gPos idx) :
    let g := st.groups[gPos]'hvac.1
    ∃ gw : Pure.GroupDesc, let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
      Pure.MallocngStateInv stw ∧ gw.groupId = g.groupId ∧ gw.metaAddr = g.metaAddr ∧ gw.freedMask = g.freedMask ∧
      gw.prevMeta = g.prevMeta ∧ gw.nextMeta = g.nextMeta ∧ gw.sc = g.sc ∧ (st.groups.map Pure.GroupDesc.groupId).Nodup ∧
      (∀ id, (match stw.groups.find? (fun x => x.groupId == id) with | some x => x.metaAddr | none => 0#64) =
        (match st.groups.find? (fun x => x.groupId == id) with | some x => x.metaAddr | none => 0#64)) ∧
      activeHeadMetaAddr stw g.sc = activeHeadMetaAddr st g.sc ∧ (∀ x, x.groupId ≠ g.groupId → (x ∈ stw.groups ↔ x ∈ st.groups)) := by
  obtain ⟨hgPos, _, _, req, off, _, hinv_w⟩ := hvac; dsimp only; let g := st.groups[gPos]'hgPos
  let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  have hinv_stw : Pure.MallocngStateInv stw := by
    rwa [← show Pure.withDummyUserAlloc st gPos idx req off = stw by simp [Pure.withDummyUserAlloc, hgPos, g, gw, stw]]
  have hnd_gid : (st.groups.map Pure.GroupDesc.groupId).Nodup := by
    have h0 := (inv_groups_nodup hinv_stw).1; rwa [Pure.map_set_eq_of_eq Pure.GroupDesc.groupId st.groups gPos hgPos gw (by simp [gw, g])] at h0
  have hfind_w := Pure.find_set_metaAddr_pub st.groups gPos hgPos gw (by simp [gw, g]) (by simp [gw, g])
  have hact_w : activeHeadMetaAddr stw g.sc = activeHeadMetaAddr st g.sc := by
    unfold activeHeadMetaAddr; dsimp only [stw]; cases (st.activeRings.getD g.sc []).head? with | none => rfl | some gid => exact hfind_w gid
  refine ⟨gw, hinv_stw, rfl, rfl, rfl, rfl, rfl, rfl, hnd_gid, hfind_w, hact_w, fun x hne => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_set_ne (Ne.symm (fun heq => by subst heq; simp [gw, g] at hne))]; exact List.getElem_mem (by simpa using hk)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm; have hk' : k < (st.groups.set gPos gw).length := by simp [hk]
    rw [← List.getElem_set_ne (Ne.symm (fun heq => by subst heq; exact hne rfl)) (hj := hk')]; exact List.getElem_mem hk'

private theorem vacated_head_or_unlinked_rec {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hsc48 : (st.groups[gPos]'hvac.1).sc < 48) (hfm0 : (st.groups[gPos]'hvac.1).freedMask = 0#32) :
    let g := st.groups[gPos]'hvac.1
    (st.groups.map Pure.GroupDesc.groupId).Nodup ∧ ∃ hsc_lt : g.sc < st.activeRings.length,
      (activeHeadMetaAddr st g.sc = g.metaAddr → g.groupId ∈ st.activeRings[g.sc]'hsc_lt) ∧
      (activeHeadMetaAddr st g.sc ≠ g.metaAddr → g.groupId ∉ st.activeRings[g.sc]'hsc_lt ∧ g.prevMeta = 0#64 ∧ g.nextMeta = 0#64) := by
  obtain ⟨gw, hinv_stw, hgw_id, hgw_ma, hgw_fm, hgw_p, hgw_n, hgw_sc, hnd_gid, _, hact_w, _⟩ := vacated_stw_facts_pub hvac
  obtain ⟨hm_nz, _, _⟩ := vacated_metaAddr_props hvac; have hgPos := hvac.1; dsimp only at *
  obtain ⟨g, hg_def⟩ : ∃ g, st.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  rw [hg_def] at hgw_id hgw_ma hgw_fm hgw_p hgw_n hgw_sc hact_w hm_nz hsc48 hfm0 ⊢
  let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  obtain ⟨hlen_rings, hrings_wf⟩ := inv_activeRings_wf hinv_stw
  have hsc_lt : g.sc < st.activeRings.length := by dsimp only [stw] at hlen_rings; omega
  refine ⟨hnd_gid, hsc_lt, fun hhead_eq => ?_, fun hhead_ne => ?_⟩
  · rcases hrc : st.activeRings[g.sc]'hsc_lt with _ | ⟨headId, rest⟩
    · rw [← hact_w, activeHeadMetaAddr_of_nil (st := stw) (by dsimp only [stw]; rw [List.getElem?_eq_getElem hsc_lt, hrc])] at hhead_eq
      exact absurd hhead_eq.symm hm_nz
    · obtain ⟨gh, hgh_mem, hgh_id, _⟩ := (hrings_wf g.sc hsc_lt).2.1 headId (by dsimp only [stw]; rw [hrc]; simp)
      have hgh_act := activeHeadMetaAddr_of_head hinv_stw (by dsimp only [stw]; rw [List.getElem?_eq_getElem hsc_lt, hrc]) hgh_mem hgh_id
      rw [hact_w, hhead_eq] at hgh_act; obtain ⟨ph, hph, rfl⟩ := List.mem_iff_getElem.mp hgh_mem
      have hph_eq : ph = gPos := Pure.nodup_map_getElem_eq (inv_groups_nodup hinv_stw).2 hph (by simp [hgPos]) (by simpa [hgw_ma] using hgh_act.symm)
      subst hph_eq; dsimp only [stw] at hgh_id; simp only [List.getElem_set_self, hgw_id] at hgh_id; rw [← hgh_id]; exact List.mem_cons_self
  · have hgw_mem : gw ∈ stw.groups := List.mem_of_getElem (i := gPos) (h := by simp [stw, hgPos]) (by simp [stw])
    have hnot_in : g.groupId ∉ st.activeRings[g.sc]'hsc_lt := fun hin => by
      rcases hrc : st.activeRings[g.sc]'hsc_lt with _ | ⟨headId, rest⟩
      · rw [hrc] at hin; cases hin
      · rw [hrc] at hin; rcases List.mem_cons.mp hin with rfl | hin_tl
        · have hact := activeHeadMetaAddr_of_head hinv_stw (by dsimp only [stw]; rw [List.getElem?_eq_getElem hsc_lt, hrc]) hgw_mem hgw_id
          rw [hact_w] at hact; exact hhead_ne (hact.trans hgw_ma)
        · exact ((hrings_wf g.sc hsc_lt).2.2.1 g.groupId (by dsimp only [stw]; rw [hrc]; simpa using hin_tl) gw hgw_mem hgw_id).2 (hgw_fm.trans hfm0)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, horph⟩, _, _⟩ := hinv_stw
    have ho := horph gw hgw_mem (Or.inr fun hsc => by rw [hgw_id, show stw.activeRings[gw.sc]'hsc = st.activeRings[g.sc]'hsc_lt by simp [stw, hgw_sc]]; exact hnot_in)
    exact ⟨hnot_in, hgw_p.symm.trans ho.1, hgw_n.symm.trans ho.2.1⟩

private theorem enqueue_ring_cases_rec {vg : VaGranularity} {st : Pure.MallocngState} {gPos idx physBudget slotsBudget : Nat} {ctxAddr : BitVec 64}
    (hvac : Pure.VacatedSlotState st gPos idx) (hnd_gid : (st.groups.map Pure.GroupDesc.groupId).Nodup)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48) (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hav0 : (st.groups[gPos]'hvac.1).availMask = 0#32) (hfm0 : (st.groups[gPos]'hvac.1).freedMask = 0#32)
    (hsc_lt : (st.groups[gPos]'hvac.1).sc < st.activeRings.length) (hnot_in : (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc_lt) :
    let g := st.groups[gPos]'hvac.1; let stOut := Pure.enqueueVacatedGroupState st gPos idx; let remG := st.groups.filter (fun x => !(x.groupId == g.groupId))
    Pure.MallocngStateInv stOut ∧ stOut.allocTable = st.allocTable ∧ stOut.metaAreas = st.metaAreas ∧
    (stOut.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum ∧
    mallocCtxNonActiveSepAt vg ctxAddr stOut g.sc physBudget slotsBudget = mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget ∧
    ((activeHeadMetaAddr st g.sc = 0#64 ∧ activeHeadMetaAddr stOut g.sc = g.metaAddr ∧
      (groupSepAt vg { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 0#32 ||| (1#32 <<< idx) } ∗ sepList (groupSepAt vg) remG) = sepList (groupSepAt vg) stOut.groups) ∨
     (∃ gh ∈ st.groups, gh.groupId ≠ g.groupId ∧ gh.metaAddr ≠ 0#64 ∧ gh.metaAddr.toNat % 8 = 0 ∧ gh.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧
       activeHeadMetaAddr st g.sc = gh.metaAddr ∧ activeHeadMetaAddr stOut g.sc = gh.metaAddr ∧
       ((gh.prevMeta = gh.metaAddr ∧
         (groupSepAt vg { g with prevMeta := gh.metaAddr, nextMeta := gh.metaAddr, freedMask := 0#32 ||| (1#32 <<< idx) } ∗
           (groupSepAt vg { gh with prevMeta := g.metaAddr, nextMeta := g.metaAddr } ∗ sepList (groupSepAt vg) (remG.filter (fun x => !(x.groupId == gh.groupId))))) = sepList (groupSepAt vg) stOut.groups) ∨
        (∃ gt ∈ st.groups, gt.groupId ≠ g.groupId ∧ gt.groupId ≠ gh.groupId ∧ gt.metaAddr.toNat % 8 = 0 ∧ gt.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧ gh.prevMeta = gt.metaAddr ∧
          (groupSepAt vg { g with prevMeta := gt.metaAddr, nextMeta := gh.metaAddr, freedMask := 0#32 ||| (1#32 <<< idx) } ∗
            (groupSepAt vg { gh with prevMeta := g.metaAddr } ∗ groupSepAt vg { gt with nextMeta := g.metaAddr } ∗
              sepList (groupSepAt vg) ((remG.filter (fun x => !(x.groupId == gh.groupId))).filter (fun x => !(x.groupId == gt.groupId))))) = sepList (groupSepAt vg) stOut.groups)))) := by
  obtain ⟨hinvOut, htblOut, hmaOut, hfmrOut, _, hphysOut⟩ := Pure.enqueueVacatedGroup_inv hvac hsc48 hstride hav0 hfm0 (fun _ => hnot_in)
  obtain ⟨gw, hinv_stw, _, _, _, _, _, _, _, hfind_w, hact_w, hmem_w⟩ := vacated_stw_facts_pub hvac
  have hgPos := hvac.1; dsimp only at *; obtain ⟨g, hg_def⟩ : ∃ g, st.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  have hg_mem : g ∈ st.groups := hg_def ▸ List.getElem_mem hgPos
  revert hsc_lt hnot_in; rw [hg_def] at hsc48 hstride hav0 hfm0 hact_w hmem_w ⊢; intro hsc_lt hnot_in
  let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  let ring := st.activeRings[g.sc]'hsc_lt; let ringNext := ring ++ [g.groupId]
  let ringAddrs := ring.map fun gid => match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  let ringAddrsNext := ringNext.map fun gid => match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  have hraNext_eq : ringAddrsNext = ringAddrs ++ [g.metaAddr] := by
    dsimp only [ringAddrsNext, ringAddrs, ringNext]; rw [List.map_append, List.map_singleton, find_gid_eq_some hnd_gid hg_mem]
  let upd := Pure.enqueueGroupMap g.groupId idx ringNext ringAddrsNext; let stOut := Pure.enqueueVacatedGroupState st gPos idx
  have hstOut_eq : stOut = { st with groups := st.groups.map upd, activeRings := st.activeRings.set g.sc ringNext } := by
    dsimp only [stOut]; unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hgPos, hg_def]
    have hgetD : st.activeRings.getD g.sc [] = ring := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_lt]; rfl
    dsimp only; change { st with groups := st.groups.map (Pure.enqueueGroupMap g.groupId idx (st.activeRings.getD g.sc [] ++ [g.groupId]) _)
                                 activeRings := st.activeRings.set g.sc (st.activeRings.getD g.sc [] ++ [g.groupId]) } = _; rw [hgetD]; rfl
  have hcore_u : ∀ x, (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr ∧ (upd x).groupAddr = x.groupAddr ∧
      (upd x).lastIdx = x.lastIdx ∧ (upd x).sc = x.sc ∧ (upd x).mapPages = x.mapPages ∧ (upd x).slots = x.slots := by
    intro x; dsimp only [upd, Pure.enqueueGroupMap]; split; · simp
    · cases ringNext.idxOf? x.groupId <;> simp
  have hrest_act : ∀ i, i ≠ g.sc → activeHeadMetaAddr stOut i = activeHeadMetaAddr st i := fun i hi => by
    unfold activeHeadMetaAddr; rw [hstOut_eq]; dsimp only; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
    cases (st.activeRings[i]?.getD []).head? with | none => rfl | some gid => exact (Pure.map_upd_preserves_meta_and_table st upd hcore_u).2.2.2.2.2 gid
  have hnon_act : mallocCtxNonActiveSepAt vg ctxAddr stOut g.sc physBudget slotsBudget = mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget :=
    mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget slotsBudget (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq])
      (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq])
      (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) (by rw [hstOut_eq]) hmaOut hfmrOut hrest_act
  let gEnq : Pure.GroupDesc := { g with prevMeta := Pure.ringPrev ringAddrsNext (ringNext.length - 1), nextMeta := Pure.ringNext ringAddrsNext (ringNext.length - 1), freedMask := 1#32 <<< idx }
  have hgOut_mem : gEnq ∈ stOut.groups := by rw [hstOut_eq]; exact (show upd g = gEnq by dsimp only [upd, Pure.enqueueGroupMap, gEnq]; simp) ▸ List.mem_map_of_mem hg_mem
  have hsl_g := sepList_extract_gid (groupSepAt vg) (inv_groups_nodup hinvOut).1 hgOut_mem (rfl : gEnq.groupId = g.groupId)
  obtain ⟨hring_nd, hring_mem_w, _, hring_links_w⟩ := (inv_activeRings_wf hinv_stw).2 g.sc hsc_lt
  have hra_w : (ring.map fun gid => match stw.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) = ringAddrs := List.map_congr_left fun id _ => hfind_w id
  have hringNext_nd : ringNext.Nodup := List.nodup_append.mpr ⟨hring_nd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hnot_in hx⟩
  have hupd_unch : ∀ x ∈ st.groups, x.groupId ≠ g.groupId →
      (∀ j (hj : j < ring.length), ring[j]'hj = x.groupId → j ≠ 0 ∧ j + 1 ≠ ringAddrs.length) → upd x = x := by
    intro x hx_mem hx_g hends; dsimp only [upd, Pure.enqueueGroupMap]; rw [beq_eq_false_iff_ne.mpr hx_g]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hxm : x.groupId ∈ ring
    · obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hxm
      have hjNext : j < ringNext.length := by simp [ringNext]; omega
      have hidx_j : ringNext.idxOf? x.groupId = some j := by
        rw [← hxj, ← List.getElem_append_left hj (bs := [g.groupId])]; exact idxOf_eq_some_of_nodup hringNext_nd hjNext
      obtain ⟨hj0, hjt⟩ := hends j hj hxj; have hra_ne : ringAddrs ≠ [] := List.ne_nil_of_length_pos (by simp [ringAddrs]; omega)
      have hxl : x.prevMeta = Pure.ringPrev ringAddrs j ∧ x.nextMeta = Pure.ringNext ringAddrs j := by
        rw [← hra_w]; exact hring_links_w j hj x ((hmem_w x hx_g).mpr hx_mem) hxj.symm
      have hj_ra : j < ringAddrs.length := by simp [ringAddrs, hj]
      rw [hidx_j]; dsimp only; rw [hraNext_eq, Pure.ringPrev_append_old hra_ne hj_ra, Pure.ringNext_append_old hra_ne hj_ra]
      simp only [hj0, hjt, ↓reduceIte, ← hxl.1, ← hxl.2]
    · rw [idxOf_eq_none_of_not_mem (by dsimp only [ringNext]; simp [hxm, hx_g])]
  refine ⟨hinvOut, htblOut, hmaOut, hphysOut, hnon_act, ?_⟩
  rcases hrc : ring with _ | ⟨headId, rest⟩
  · left
    have hfilt : stOut.groups.filter (fun x => !(x.groupId == g.groupId)) = st.groups.filter (fun x => !(x.groupId == g.groupId)) := by
      rw [hstOut_eq]; exact filter_map_eq_rec upd _ (fun x => by rw [(hcore_u x).1]) fun x hxm hx =>
        hupd_unch x hxm (by simpa using hx) fun j hj _ => by simp [hrc] at hj
    refine ⟨activeHeadMetaAddr_of_nil (st := st) (by rw [List.getElem?_eq_getElem hsc_lt]; exact congrArg some hrc),
      activeHeadMetaAddr_of_head hinvOut (rest := []) (gid := g.groupId) (g0 := gEnq)
        (by change stOut.activeRings[g.sc]? = _; rw [hstOut_eq]; dsimp only [ringNext]; rw [hrc, List.getElem?_set_self hsc_lt]; rfl) hgOut_mem rfl, ?_⟩
    rw [BitVec.zero_or, hsl_g, hfilt]; dsimp only [gEnq, ringAddrs, ringNext]; rw [hraNext_eq]; dsimp only [ringAddrs]; simp [hrc, Pure.ringPrev, Pure.ringNext]
  · right
    have hne_gh : headId ≠ g.groupId := fun h => hnot_in (h ▸ (hrc ▸ List.mem_cons_self : headId ∈ ring))
    obtain ⟨gh, hghw_mem, hgh_id, _⟩ := hring_mem_w headId (show headId ∈ ring by rw [hrc]; exact List.mem_cons_self)
    have hgh_ne_g : gh.groupId ≠ g.groupId := fun h => hne_gh (hgh_id.symm.trans h)
    have hgh_mem : gh ∈ st.groups := (hmem_w gh hgh_ne_g).mp hghw_mem
    obtain ⟨hmh_nz, hmh_al, hmh_lim⟩ := metaAddr_props_of_inv hinv_stw hghw_mem
    have hact0 : activeHeadMetaAddr st g.sc = gh.metaAddr :=
      hact_w.symm.trans (activeHeadMetaAddr_of_head hinv_stw (by dsimp only [stw]; rw [List.getElem?_eq_getElem hsc_lt]; exact congrArg some hrc) hghw_mem hgh_id)
    have hugh_mem : upd gh ∈ stOut.groups := by rw [hstOut_eq]; exact List.mem_map_of_mem hgh_mem
    have hactOut : activeHeadMetaAddr stOut g.sc = gh.metaAddr := (hcore_u gh).2.1 ▸ activeHeadMetaAddr_of_head hinvOut (g0 := upd gh)
      (by change stOut.activeRings[g.sc]? = _; rw [hstOut_eq]; dsimp only [ringNext]; rw [hrc, List.getElem?_set_self hsc_lt]; rfl) hugh_mem ((hcore_u gh).1.trans hgh_id)
    have hlinks_h : gh.prevMeta = Pure.ringPrev ringAddrs 0 ∧ gh.nextMeta = Pure.ringNext ringAddrs 0 := by
      rw [← hra_w]; exact hring_links_w 0 (show 0 < ring.length by rw [hrc]; simp) gh hghw_mem (by change gh.groupId = ring[0]'_; simp [hrc, hgh_id])
    let restAddrs := rest.map fun gid => match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
    have hra_cons : ringAddrs = gh.metaAddr :: restAddrs := by
      dsimp only [ringAddrs, restAddrs]; rw [hrc, List.map_cons, ← hgh_id, find_gid_eq_some hnd_gid hgh_mem]
    have hrNext_len : ringNext.length - 1 = ringAddrs.length := by simp [ringNext, ringAddrs]
    have hn_new : Pure.ringNext ringAddrsNext (ringNext.length - 1) = gh.metaAddr := by rw [hrNext_len, hraNext_eq, hra_cons, Pure.ringNext_append_new]; rfl
    have hidx0 : ringNext.idxOf? headId = some 0 := by
      have hrNext_c : ringNext = headId :: (rest ++ [g.groupId]) := by dsimp only [ringNext]; rw [hrc, List.cons_append]
      have hnd_c : (headId :: (rest ++ [g.groupId])).Nodup := hrNext_c ▸ hringNext_nd; rw [hrNext_c]; exact idxOf_eq_some_of_nodup hnd_c (i := 0) (by simp)
    have hndOut_f1 := nodup_map_filter_gid g.groupId (inv_groups_nodup hinvOut).1
    have hsl_h := sepList_extract_gid (groupSepAt vg) hndOut_f1
      (List.mem_filter.mpr ⟨hugh_mem, by rw [(hcore_u gh).1, hgh_id]; simp [beq_eq_false_iff_ne.mpr hne_gh]⟩) (hcore_u gh).1
    refine ⟨gh, hgh_mem, hgh_ne_g, hmh_nz, hmh_al, hmh_lim, hact0, hactOut, ?_⟩
    rcases hrest : rest with _ | ⟨m1, mrest⟩
    · left; have hra_s : ringAddrs = [gh.metaAddr] := by rw [hra_cons]; simp [restAddrs, hrest]
      have hugh_eq : upd gh = { gh with prevMeta := g.metaAddr, nextMeta := g.metaAddr } := by
        dsimp only [upd, Pure.enqueueGroupMap]; rw [hgh_id, beq_eq_false_iff_ne.mpr hne_gh]; simp only [Bool.false_eq_true, ↓reduceIte, hidx0]
        rw [hraNext_eq, hra_s]; simp [Pure.ringPrev, Pure.ringNext]
      have hfilt2 : (stOut.groups.filter (fun x => !(x.groupId == g.groupId))).filter (fun x => !(x.groupId == gh.groupId)) =
          (st.groups.filter (fun x => !(x.groupId == g.groupId))).filter (fun x => !(x.groupId == gh.groupId)) := by
        rw [List.filter_filter, List.filter_filter, hstOut_eq]; refine filter_map_eq_rec upd _ (fun x => by rw [(hcore_u x).1]) fun x hxm hx => ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
        exact hupd_unch x hxm hx.2 fun j hj hxj => by
          have hj0 : j = 0 := by simp [hrc, hrest] at hj; omega
          subst hj0; simp [hrc, ← hgh_id] at hxj; exact absurd hxj.symm hx.1
      refine ⟨by rw [hlinks_h.1, hra_s]; simp [Pure.ringPrev], ?_⟩
      rw [BitVec.zero_or, hsl_g, hsl_h, hugh_eq, hfilt2]; dsimp only [gEnq]
      rw [show Pure.ringPrev ringAddrsNext (ringNext.length - 1) = gh.metaAddr by rw [hrNext_len, hraNext_eq, hra_s, Pure.ringPrev_append_new]; rfl, hn_new]
    · right; let tIdx := ring.length - 1; have ht_r : tIdx < ring.length := by dsimp only [tIdx]; rw [hrc, hrest]; simp
      let tailId := ring[tIdx]'ht_r; have ht_pos : 0 < tIdx := by dsimp only [tIdx]; rw [hrc, hrest]; simp
      have hne_tg : tailId ≠ g.groupId := fun h => hnot_in (h ▸ List.getElem_mem ht_r)
      have hne_th : tailId ≠ headId := fun h => by
        have heq0 : tIdx = 0 := Pure.nodup_map_getElem_eq (f := id) (by simpa using hring_nd) ht_r (by rw [hrc]; simp) (by simpa [tailId, hrc] using h)
        omega
      obtain ⟨gt, hgtw_mem, hgt_id, _⟩ := hring_mem_w tailId (List.getElem_mem ht_r)
      have hgt_ne_g : gt.groupId ≠ g.groupId := fun h => hne_tg (hgt_id.symm.trans h)
      have hgt_mem : gt ∈ st.groups := (hmem_w gt hgt_ne_g).mp hgtw_mem
      obtain ⟨_, hmt_al, hmt_lim⟩ := metaAddr_props_of_inv hinv_stw hgtw_mem
      have hra_last : ringAddrs.getD (ringAddrs.length - 1) 0#64 = gt.metaAddr := by
        rw [List.getD_eq_getElem?_getD, show ringAddrs.length - 1 = tIdx by simp [ringAddrs, tIdx]]
        dsimp only [ringAddrs]; rw [List.getElem?_eq_getElem (by simp [ht_r]), List.getElem_map]
        change (match st.groups.find? (fun x => x.groupId == tailId) with | some x => x.metaAddr | none => 0#64) = _
        rw [← hgt_id, find_gid_eq_some hnd_gid hgt_mem]
      have hne_ra : ringAddrs.isEmpty = false := by rw [hra_cons]; rfl
      have hra_ne : ringAddrs ≠ [] := by rw [hra_cons]; simp
      have hp_h : gh.prevMeta = gt.metaAddr := by
        rw [hlinks_h.1]; unfold Pure.ringPrev; rw [hne_ra]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by rw [hra_cons]; simp), hra_last]
      have hlinks_t : gt.prevMeta = Pure.ringPrev ringAddrs tIdx ∧ gt.nextMeta = Pure.ringNext ringAddrs tIdx := by
        rw [← hra_w]; exact hring_links_w tIdx ht_r gt hgtw_mem hgt_id
      have hugh_eq : upd gh = { gh with prevMeta := g.metaAddr } := by
        dsimp only [upd, Pure.enqueueGroupMap]; rw [hgh_id, beq_eq_false_iff_ne.mpr hne_gh]; simp only [Bool.false_eq_true, ↓reduceIte, hidx0]
        rw [hraNext_eq, Pure.ringPrev_append_old hra_ne (by rw [hra_cons]; simp), Pure.ringNext_append_old hra_ne (by rw [hra_cons]; simp)]
        simp only [↓reduceIte, show 0 + 1 ≠ ringAddrs.length by rw [hra_cons]; simp [restAddrs, hrest], ← hlinks_h.2]
      have hugt_eq : upd gt = { gt with nextMeta := g.metaAddr } := by
        dsimp only [upd, Pure.enqueueGroupMap]; rw [hgt_id, beq_eq_false_iff_ne.mpr hne_tg]; simp only [Bool.false_eq_true, ↓reduceIte]
        have ht_rNext : tIdx < ringNext.length := by simp [ringNext]; omega
        rw [show ringNext.idxOf? tailId = some tIdx by rw [show tailId = ringNext[tIdx]'ht_rNext by rw [List.getElem_append_left ht_r]]; exact idxOf_eq_some_of_nodup hringNext_nd ht_rNext]
        have ht_ra : tIdx < ringAddrs.length := by simp [ringAddrs, ht_r]
        dsimp only; rw [hraNext_eq, Pure.ringPrev_append_old hra_ne ht_ra, Pure.ringNext_append_old hra_ne ht_ra]
        simp only [Nat.ne_of_gt ht_pos, ↓reduceIte, show tIdx + 1 = ringAddrs.length by simp [ringAddrs, tIdx]; omega, ← hlinks_t.1]
      have hsl_t := sepList_extract_gid (groupSepAt vg) (nodup_map_filter_gid gh.groupId hndOut_f1)
        (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨by change upd gt ∈ stOut.groups; rw [hstOut_eq]; exact List.mem_map_of_mem hgt_mem,
          by rw [(hcore_u gt).1, hgt_id]; simp [beq_eq_false_iff_ne.mpr hne_tg]⟩,
          by rw [(hcore_u gt).1, hgt_id, hgh_id]; simp [beq_eq_false_iff_ne.mpr hne_th]⟩) (hcore_u gt).1
      have hfilt3 : ((stOut.groups.filter (fun x => !(x.groupId == g.groupId))).filter (fun x => !(x.groupId == gh.groupId))).filter (fun x => !(x.groupId == gt.groupId)) =
          ((st.groups.filter (fun x => !(x.groupId == g.groupId))).filter (fun x => !(x.groupId == gh.groupId))).filter (fun x => !(x.groupId == gt.groupId)) := by
        rw [List.filter_filter, List.filter_filter, List.filter_filter, List.filter_filter, hstOut_eq]
        refine filter_map_eq_rec upd _ (fun x => by rw [(hcore_u x).1]) fun x hxm hx => ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
        exact hupd_unch x hxm hx.2 fun j hj hxj => ⟨fun h0 => by subst h0; simp [hrc, ← hgh_id] at hxj; exact hx.1.2 hxj.symm, fun hl => by
          have hjeq : j = tIdx := by simp [ringAddrs, tIdx] at hl ⊢; omega
          subst hjeq; exact hx.1.1 (hxj.symm.trans hgt_id.symm)⟩
      refine ⟨gt, hgt_mem, hgt_ne_g, fun h => hne_th (hgt_id.symm.trans (h.trans hgh_id)), hmt_al, hmt_lim, hp_h, ?_⟩
      rw [BitVec.zero_or, hsl_g, hsl_h, hsl_t, hugh_eq, hugt_eq, hfilt3]; dsimp only [gEnq]
      rw [show Pure.ringPrev ringAddrsNext (ringNext.length - 1) = gt.metaAddr by rw [hrNext_len, hraNext_eq, Pure.ringPrev_append_new, hne_ra, hra_last]; rfl, hn_new]

theorem nf_v4_rec_queue_blk69 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState} {gPos idx physBudget slotsBudget fuel : Nat}
    (henv : NfEnvOk pl envCtx) (hvac : Pure.VacatedSlotState st gPos idx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hnall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48) (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hav0 : (st.groups[gPos]'hvac.1).availMask = 0#32) (hfm0 : (st.groups[gPos]'hvac.1).freedMask = 0#32) :
    (exclFuel fuel ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 69
        [.int .w64 (BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc),
         .int .w64 ((1#32 <<< idx).zeroExtend 64),
         .int .w64 (st.groups[gPos]'hvac.1).metaAddr] := by
  obtain ⟨hnd_gid, hsc_lt, h_if_head, h_if_ne⟩ := vacated_head_or_unlinked_rec hvac hsc48 hfm0
  obtain ⟨_, hav0_af, hnot_mmap, hlast_ne0, _, hno39⟩ := vacated_not_allfree_props hvac hnall
  obtain ⟨hm_nz, hm_al, hm_lim⟩ := vacated_metaAddr_props hvac; obtain ⟨g, hg_def⟩ : ∃ g, st.groups[gPos]'hvac.1 = g := ⟨_, rfl⟩
  have hg_mem : g ∈ st.groups := hg_def ▸ List.getElem_mem hvac.1
  have hsc48_g := hsc48; have hfm0_g := hfm0; rw [hg_def] at hsc48_g hm_nz hm_al hm_lim
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl; let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hsym1 : arm64V4Arch.symAddr envCtx 1 = ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact henv.ctx_addr
  have hctx_eq : (arm64V4Arch.symAddr envCtx 1 &&& 0xfffffffffffff000#64) + (arm64V4Arch.symAddr envCtx 1 &&& 0xfff#64) = ctxAddr := by
    rw [bv64_hi52_add_lo12, hsym1]
  have hash := ashr32_shl32_lt48 hsc48_g
  have hctx_pre : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗ mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl st hsc48_g physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48_g]
  rw [hg_def, hctx_pre]
  wp_erased_enter
  wp_erased_pure
  nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3)
    (by simp [envGet, hctx_eq, hash]) ?_
  wp_erased_pure
  by_cases hhead : activeHeadMetaAddr st g.sc = g.metaAddr
  · have hin_ring := h_if_head (by rw [hg_def]; exact hhead)
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_true_eq
        (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 g.metaAddr])
        (by simp [envGet, Val.asBool, hhead]) rfl ?_)
    have hll := nf_v4_rec_llsc_blk75 (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
      (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
      hvac hlast0_st ⟨hsc48, hstride, fun _ => hin_ring⟩ (Or.inl hnall)
    rw [hg_def, hctx_pre] at hll
    exact Entails.trans (by sep_perm) hll
  · obtain ⟨hnot_in, hp0, hn0⟩ := h_if_ne (by rw [hg_def]; exact hhead)
    obtain ⟨hinvOut, htblOut, hmaOut, hphysOut, hnon_act, hcases⟩ :=
      enqueue_ring_cases_rec (vg := vg) (physBudget := physBudget) (slotsBudget := slotsBudget) (ctxAddr := ctxAddr) hvac hnd_gid hsc48 hstride hav0 hfm0 hsc_lt hnot_in
    let stOut := Pure.enqueueVacatedGroupState st gPos idx
    have hlast0Out := enqueueVacatedGroupState_last0_sc (gPos := gPos) (idx := idx) hlast0_st
    have hpoolOut : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stOut k := fun k hp => by
      dsimp only [stOut]; rw [enqueueVacatedGroupState_eq_enqueueFreedGroupState]
      exact (Pure.PoolStructInvWithInFlight_enqueueFreedGroup hp hnd_gid hvac.1 hsc_lt (hav0_af hav0)).1
    have hmetaCnt : stOut.nextGroupId = st.nextGroupId ∧ stOut.availMetaCount = st.availMetaCount ∧
        stOut.groups.length + stOut.freeMetaRing.length = st.groups.length + st.freeMetaRing.length := by
      dsimp only [stOut]; unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
      exact ⟨rfl, rfl, by simp [List.length_map]⟩
    rw [hg_def] at hp0 hn0 hfm0_g hnon_act hcases hnot_mmap hlast_ne0 hno39
    have go75 := fun (pNew nNew : BitVec 64) (GRest : SepProp)
        (hreasm : (groupSepAt vg { g with prevMeta := pNew, nextMeta := nNew, freedMask := 0#32 ||| (1#32 <<< idx) } ∗ GRest) = sepList (groupSepAt vg) stOut.groups) =>
      nf_v4_llsc_epilogue_rec_blk75 (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
        (pl := pl) (st0 := st) (stOut := stOut) (g0 := g) (g := g) (idx := idx)
        (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel) (pNew := pNew) (nNew := nNew) (fm := 0#32)
        hm_al hm_lim hinvOut hpoolOut hreasm htblOut hmaOut (UserAllocCountsEq_enqueueVacatedGroup st gPos idx)
        hmetaCnt hlast0Out (GroupsSubPreserved_enqueueVacatedGroup st gPos idx) hphysOut hnot_mmap
        (fun h => hlast_ne0 h.2.1) (fun hp0_st h => hno39 0 (Pure.PoolStructInvWithInFlight_zero_iff.mpr hp0_st) h)
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_false_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc + 10#64), .int .w64 ((1#32 <<< idx).zeroExtend 64),
          .int .w64 ctxAddr, .int .w64 (activeHeadMetaAddr st g.sc), .int .w64 g.metaAddr])
        (by simp [envGet, Val.asBool]; bv_omega)
        (by simp [envGetList, envGet, hctx_eq, hash]) ?_)
    rw [sepList_extract_gid (groupSepAt vg) hnd_gid hg_mem rfl, groupSep_eq_freeBodyRec g g.prevMeta g.nextMeta g.freedMask]
    unfold groupFreeBodySepRec; rw [hp0, hn0, hfm0_g]
    -- blk 70 (+0x440): load [g.metaAddr + 8] == 0 -> blk 71
    wp_erased_enter
    wp_erased_pure
    nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 8#64) rfl ?_
    wp_erased_pure
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_false_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc + 10#64), .int .w64 ((1#32 <<< idx).zeroExtend 64),
          .int .w64 ctxAddr, .int .w64 (activeHeadMetaAddr st g.sc), .int .w64 g.metaAddr])
        (by simp [envGet, Val.asBool]) rfl ?_)
    -- blk 71 (+0x448): load [g.metaAddr] == 0 -> blk 73
    wp_erased_enter
    nf_pull (ptsToU64 g.metaAddr _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr) rfl ?_
    wp_erased_pure
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_true_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc + 10#64), .int .w64 ((1#32 <<< idx).zeroExtend 64),
          .int .w64 ctxAddr, .int .w64 (activeHeadMetaAddr st g.sc), .int .w64 g.metaAddr])
        (by simp [envGet, Val.asBool]) rfl ?_)
    -- blk 73 (+0x458): activeHead == 0 -> blk 79 else blk 74
    wp_erased_enter
    wp_erased_pure
    rcases hcases with ⟨hact0, hactOut, hreasm⟩ | ⟨gh, hgh_mem, hne_gh, hmh_nz, _, _, hact0, hactOut, hsub⟩
    · refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
        (wpTerm_condBr_true_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc + 10#64), .int .w64 ((1#32 <<< idx).zeroExtend 64),
            .int .w64 ctxAddr, .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool, hact0]) rfl ?_)
      -- blk 79 (+0x49c): [m] := m, [m+8] := m, [ctx+(sc+10)*8] := m -> blk 75
      wp_erased_enter
      nf_pull (ptsToU64 g.metaAddr _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := g.metaAddr) rfl rfl ?_
      wp_erased_pure
      nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := g.metaAddr) rfl rfl ?_
      wp_erased_pure
      nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) (newV := g.metaAddr) rfl rfl ?_
      wp_erased_term
      refine Entails.trans ?_ (go75 g.metaAddr g.metaAddr _ hreasm)
      rw [allocMetaStateSepAt_eq_active_split pl stOut hsc48_g physBudget slotsBudget, hactOut, hnon_act, ← active_addr_lsl3 ctxAddr hsc48_g]
      unfold groupFreeBodySepRec; sep_perm
    · refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
        (wpTerm_condBr_false_eq
          (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 gh.metaAddr, .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool, hact0, hmh_nz]) (by simp [envGetList, envGet, hact0]) ?_)
      have hnd_f1 := nodup_map_filter_gid g.groupId hnd_gid
      rw [sepList_extract_gid (groupSepAt vg) hnd_f1 (List.mem_filter.mpr ⟨hgh_mem, by simp [beq_eq_false_iff_ne.mpr hne_gh]⟩) rfl, groupSepAt_eq_links gh]
      have hctx_post : allocMetaStateSepAt vg pl stOut physBudget slotsBudget =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full gh.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
        rw [allocMetaStateSepAt_eq_active_split pl stOut hsc48_g physBudget slotsBudget, hactOut, hnon_act, ← active_addr_lsl3 ctxAddr hsc48_g]
      -- blk 74 (+0x45c): insert g before gh
      wp_erased_enter
      wp_erased_pure
      nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := gh.metaAddr) rfl rfl ?_
      rcases hsub with ⟨hp_h, hreasm⟩ | ⟨gt, hgt_mem, hne_tg, hne_th, _, _, hp_h, hreasm⟩
      · rw [hp_h]
        nf_pull (ptsToU64 gh.metaAddr _ _)
        refine ShallowHelpers.wpOps_load_u64_erased (addr := gh.metaAddr) rfl ?_
        nf_pull (ptsToU64 g.metaAddr _ _)
        refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := gh.metaAddr) rfl rfl ?_
        wp_erased_pure
        nf_pull (ptsToU64 (gh.metaAddr + 8#64) _ _)
        refine ShallowHelpers.wpOps_store_u64_erased (addr := gh.metaAddr + 8#64) (newV := g.metaAddr) rfl rfl ?_
        wp_erased_pure
        nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
        refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 8#64) rfl ?_
        nf_pull (ptsToU64 gh.metaAddr _ _)
        refine ShallowHelpers.wpOps_store_u64_erased (addr := gh.metaAddr) (newV := g.metaAddr) rfl rfl ?_
        wp_erased_term
        refine Entails.trans ?_ (go75 gh.metaAddr gh.metaAddr _ hreasm)
        rw [hctx_post, hact0, groupSepAt_eq_links { gh with prevMeta := g.metaAddr, nextMeta := g.metaAddr }, groupSepLinksRestAt_with_links gh g.metaAddr g.metaAddr]
        unfold groupFreeBodySepRec; sep_perm
      · rw [sepList_extract_gid (groupSepAt vg) (nodup_map_filter_gid gh.groupId hnd_f1)
          (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hgt_mem, by simp [beq_eq_false_iff_ne.mpr hne_tg]⟩, by simp [beq_eq_false_iff_ne.mpr hne_th]⟩) rfl,
          groupSepAt_eq_links gt, hp_h]
        nf_pull (ptsToU64 gh.metaAddr _ _)
        refine ShallowHelpers.wpOps_load_u64_erased (addr := gh.metaAddr) rfl ?_
        nf_pull (ptsToU64 g.metaAddr _ _)
        refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := gt.metaAddr) rfl rfl ?_
        wp_erased_pure
        nf_pull (ptsToU64 (gt.metaAddr + 8#64) _ _)
        refine ShallowHelpers.wpOps_store_u64_erased (addr := gt.metaAddr + 8#64) (newV := g.metaAddr) rfl rfl ?_
        wp_erased_pure
        nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
        refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 8#64) rfl ?_
        nf_pull (ptsToU64 gh.metaAddr _ _)
        refine ShallowHelpers.wpOps_store_u64_erased (addr := gh.metaAddr) (newV := g.metaAddr) rfl rfl ?_
        wp_erased_term
        refine Entails.trans ?_ (go75 gt.metaAddr gh.metaAddr _ hreasm)
        rw [hctx_post, hact0, groupSepAt_eq_links { gh with prevMeta := g.metaAddr }, groupSepLinksRestAt_with_links gh g.metaAddr gh.nextMeta,
          groupSepAt_eq_links { gt with nextMeta := g.metaAddr }, groupSepLinksRestAt_with_links gt gt.prevMeta g.metaAddr]
        unfold groupFreeBodySepRec; sep_perm

end VerifiedLibraries.Mallocng

end
