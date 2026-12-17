/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a

/-!
# Pure `DeserPoolPred` Step Conservation & Summary Exports (`Protocol.PoolAlloc5d`)

Part of [LibsignalBinary](../../../README.md).

Proves `0-sorry` conservation of `DeserPoolPred` / `DeserPoolBPred` across slotted open steps,
`MMAP_SC` open steps, `FreeBlockOpenPost` (via `Common.PoolPotentialCore.freeBlockOpenPost_*`),
`ReallocInplaceStepAt .gib2`, and `ReallocMremapStepAt .gib2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5d

export LibsignalBinary.Proofs.Protocol.PoolAlloc5b
  (poolAllocSlots6400 DeserPoolPred deserPoolPred_shiftMono deserPoolPred_init deserPoolPred_pe_se_floor)
export LibsignalBinary.Proofs.Protocol.PoolAlloc5b
  (DeserPoolPredCore deserPoolPredCore_shiftMono deserPoolPredCore_init deserPoolPredCore_pe_se_floor)

open VerifiedLibraries.Mallocng (HeapStatePred Gib2IfacePred SlottedOpenStepAt Mmap63OpenStepAt
  FreeBlockOpenPost ReallocInplaceStepAt ReallocMremapStepAt ReallocInplaceReqStepAt
  ReallocMremapReqStepAt inv_groupId_nodup mallocngStateInv_group_props)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState MallocngStateInv
  MMAP_THRESHOLD MMAP_SC freePhysRefund reallocPhysCost reallocSlotsCost mallocPhysCost mallocSlotsCost
  mmapAllocPageBytes reallocSlotFacts_of_userAlloc ctz32Pure heapPhysUsed mappedGroupCount
  heapSlotsUsed commitUserAllocState inPlaceResizeState mremapResizeState mremapResizeGroup)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (set_filter_len_eq set_filter_sum_eq
  filter_map_set_eq_cond nodup_length_le_of_gid_sub nodup_sub_sum_le
  freeBlockOpenPost_group_match freeBlockOpenPost_mapped_diff)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply gib2IfacePred_slotted
  gib2IfacePred_mmap gib2IfacePred_free gib2IfacePred_inplace gib2IfacePred_mremap)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (zeroMaskNoFree_of_inv)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isMedSc isMedSc_iff isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64 poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (isOtherRootSc isUserSlot isNestedSlot groupUserSlots
  childTag sumBelow sumBelow_congr sumBelow_add
  isNewLeafAt isNewNested15At isNewNested19 newRootCountAt newRootUserAt
  newLeafUserAt newLeafCountAt newNested15UserAt newNested15CountAt newNested19User newNested19Count
  newOtherPhysSum newOtherCountSum newMedPhysSum newMedCountSum mmap63NewCount
  NewGroupWf OldParentClosed SlotTagWf maxNewGroups DeserCapsOk capsPaidPhys capsPaidS6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (SlotChildSound NewSlotNewChild mem_eq_of_gid
  inv_to_slotChildSound slotChildSound_pullback_commit newGroups_le_maxNewGroups)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b2 (oldParentClosed_of_newSlotNewChild)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b3 (filter_singleton)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d1 (allocSlotStepTrace_deser_step)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d2 (bump_le_poolAlloc poolAlloc_le_mallocCost_slotted
  commitUserAlloc_deser_bump)

/-! ## 1. `DeserPoolBPred` & Monotonicity -/

@[expose] def DeserPoolBPred (gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 : Nat) :
    HeapStatePred :=
  fun st pa pe sa se =>
    DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa (pe + bPhys) sa (se + bSlots) ∧
    Gib2IfacePred st pa pe sa se

@[simp] theorem deserPoolPredCore_and_gib2_iff (gid0 ma0 m0 remPhys remSlots6400 : Nat)
    (st : MallocngState) (pa pe sa se : Nat) :
    (DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se ∧
      Gib2IfacePred st pa pe sa se) ↔
    DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se := Iff.rfl

theorem deserPoolPredCore_mono {gid0 ma0 m0 remPhys remPhys' remSlots6400 remSlots6400' : Nat}
    {st : MallocngState} {pa1 pa2 pe1 pe2 sa1 sa2 se1 se2 : Nat}
    (hrp : remPhys' ≤ remPhys) (hrs : remSlots6400' ≤ remSlots6400)
    (hpe : pe1 ≤ pe2) (hse : se1 ≤ se2)
    (hP : DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa1 pe1 sa1 se1) :
    DeserPoolPredCore gid0 ma0 m0 remPhys' remSlots6400' st pa2 pe2 sa2 se2 := by
  obtain ⟨hgid, hma, hm0, hmb, hop, hwf, tagOf, ru, cuL, cu15, cu19, m63, htwf, hcaps, hmc, hp, hs⟩ := hP
  exact ⟨hgid, hma, hm0, hmb, hop, hwf, tagOf, ru, cuL, cu15, cu19, m63, htwf, hcaps, hmc, by omega, by omega⟩

theorem deserPoolPred_mono {gid0 ma0 m0 remPhys remPhys' remSlots6400 remSlots6400' : Nat}
    {st : MallocngState} {pa1 pa2 pe1 pe2 sa1 sa2 se1 se2 : Nat}
    (hrp : remPhys' ≤ remPhys) (hrs : remSlots6400' ≤ remSlots6400)
    (hpe : pe1 ≤ pe2) (hse : se1 ≤ se2)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st pa1 pe1 sa1 se1)
    (hsum : pa2 + pe2 ≤ pa1 + pe1 := by omega) :
    DeserPoolPred gid0 ma0 m0 remPhys' remSlots6400' st pa2 pe2 sa2 se2 :=
  ⟨deserPoolPredCore_mono hrp hrs hpe hse hP.1, by have := hP.2; unfold Gib2IfacePred at *; omega⟩

theorem deserPoolBPred_shiftMono (gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 : Nat) :
    (DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400).ShiftMono := by
  refine HeapStatePred.ShiftMono.mk ?_
  intro st pa1 pa2 pe1 sa1 sa2 se1 hpa hsa ⟨hc, hg⟩
  exact ⟨deserPoolPredCore_mono (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) hc,
    by unfold Gib2IfacePred at hg ⊢; omega⟩

/-! ## 2. Slotted & `MMAP_SC` Open-Step Conservation -/

private theorem slotChildSound_of_inv {st : MallocngState} (hinv : MallocngStateInv st) :
    SlotChildSound st := by
  have hnd := inv_groupId_nodup hinv
  have hgw := (mallocngStateInv_group_props hinv).1
  refine ⟨hnd, fun pg hpg k hk cgid r o heq => ?_,
    fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => ?_⟩
  · have hsl := (hgw pg hpg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
    dsimp only at hsl; rw [heq] at hsl
    obtain ⟨cg, hcg, hid, hsc, hmp, _, _⟩ := hsl.2.2.2.2; exact ⟨cg, hcg, hid, hsc, hmp⟩
  · have s1 := (hgw p1 hp1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k1 hk1
    have s2 := (hgw p2 hp2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k2 hk2
    dsimp only at s1 s2; rw [e1] at s1; rw [e2] at s2
    obtain ⟨c1, hc1, id1, _, _, ps1, _⟩ := s1.2.2.2.2
    obtain ⟨c2, hc2, id2, _, _, ps2, _⟩ := s2.2.2.2.2
    have heq_c := mem_eq_of_gid hnd hc1 hc2 (id1.trans id2.symm)
    subst heq_c; rw [ps1] at ps2; injection ps2 with hpair; injection hpair with hp_eq hk_eq
    exact ⟨hp_eq, hk_eq⟩

private theorem deserPoolPredCore_slotted_gen
    {gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 dRemP dPa dRemS dSa : Nat}
    {st st'' : MallocngState} {pa pe sa se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hdP_rem : dRemP ≤ remPhys) (hdP_pa : dPa ≤ pa)
    (hdS_rem : dRemS ≤ remSlots6400) (hdS_sa : dSa ≤ sa)
    (hbudP : poolAllocPhys req ≤ dRemP + dPa)
    (hbudS : poolAllocSlots6400 req ≤ dRemS + 6400 * dSa)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa (pe + bPhys) sa (se + bSlots))
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    DeserPoolPredCore gid0 ma0 m0 (remPhys - dRemP) (remSlots6400 - dRemS)
      st'' (pa - dPa) ((physRem - (pa - dPa)) + bPhys) (sa - dSa) ((slotsRem - (sa - dSa)) + bSlots) := by
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0,
    tagOf0, ru, cuL, cu15, cu19, m63Paid, htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ := hstep
  have hgid_le : st.nextGroupId ≤ st'.nextGroupId := hextra.2.2.2.2.1
  have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨_, _, _, hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, hdr3, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  obtain ⟨_, him0, hnc0⟩ := inv_to_slotChildSound hinv hop0
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hsnd_c : SlotChildSound (commitUserAllocState st' gPos g') := by
    dsimp only [g', g]; rw [← hst'']; exact slotChildSound_of_inv hinv''
  have hsnd1 := slotChildSound_pullback_commit (g' := g') hgPos hidx
    (fun cgid r o heq => by rw [hsl_free] at heq; nomatch heq) rfl rfl rfl rfl hsnd_c
  have hnew_gid : ∀ g1 ∈ st'.groups,
      (∀ g0 ∈ st.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) →
      gid0 ≤ g1.groupId := fun g1 hg1 hnot => by
    rcases hgrel.1 g1 hg1 with ⟨g0, hg0, e1, _, _, e4, _⟩ | ⟨hge, _⟩
    · rcases hnot g0 hg0 with h1' | h4'
      · exact absurd e1 h1'
      · exact absurd e4 h4'
    · omega
  obtain ⟨hma1, hold1, hmb1, hwf1, hnc1, ⟨tagOf1, htwf1, hcaps1⟩, hmc1, hpb_eq, hmc_eq⟩ :=
    allocSlotStepTrace_deser_step gid0 ma0 m0 hsc48 htr (zeroMaskNoFree_of_inv hinv)
      hma0 hm0 hmb0 hwf0 hnc0 him0 htwf0 hcaps0 hmc0 hsnd1 hnew_gid
  obtain ⟨hwf'', hnc'', htwf'', ru', cuL', cu15', cu19', dP, dS, hcaps'', hmc'', hcP, hcS, hbd⟩ :=
    commitUserAlloc_deser_bump (off := off) (req := req) hgPos hidx hsl_free hg_sc hsc48
      hwf1 hnc1 htwf1 hcaps1 hmc1
  rw [← hst''] at hwf'' hnc'' htwf'' hcaps'' hmc''
  obtain ⟨hdP_le, hdS_le⟩ := bump_le_poolAlloc h1 hlt hsc48 hch hbd
  have hop'' : OldParentClosed gid0 st'' := oldParentClosed_of_newSlotNewChild hinv'' hnc''
  have hold'' : (st''.groups.filter (fun x => decide (x.groupId < gid0))).length ≤ m0 := by
    rw [hst'']; dsimp only [commitUserAllocState]; rw [set_filter_len_eq st'.groups hgPos g' _ rfl]; exact hold1
  have hrp'' : ∀ r, newRootPhysAt gid0 r st'' = newRootPhysAt gid0 r st' := fun r => by
    unfold newRootPhysAt; rw [hst'']; dsimp only [commitUserAllocState]
    exact set_filter_sum_eq st'.groups hgPos g' _ GroupDesc.physBytes rfl rfl
  have hrc'' : ∀ r, newRootCountAt gid0 r st'' = newRootCountAt gid0 r st' := fun r => by
    unfold newRootCountAt; rw [hst'']; dsimp only [commitUserAllocState]
    exact set_filter_len_eq st'.groups hgPos g' _ rfl
  have hmp'' : newMedPhysSum gid0 st'' = newMedPhysSum gid0 st' := by
    unfold newMedPhysSum; rw [hrp'' 15, hrp'' 19, hrp'' 23]
  have hop_sum'' : newOtherPhysSum gid0 st'' = newOtherPhysSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by split <;> simp [hrp'' r]
  have hmcs'' : newMedCountSum gid0 st'' = newMedCountSum gid0 st' := by
    unfold newMedCountSum; rw [hrc'' 15, hrc'' 19, hrc'' 23]
  have hocs'' : newOtherCountSum gid0 st'' = newOtherCountSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by split <;> simp [hrc'' r]
  have hmeta'' : st''.metaAreas = st'.metaAreas ∧ st''.groups.length = st'.groups.length ∧
      freeMetaSupply st'' = freeMetaSupply st' ∧ st''.nextGroupId = st'.nextGroupId := by
    rw [hst'']; dsimp only [commitUserAllocState]; exact ⟨rfl, List.length_set, rfl, rfl⟩
  unfold heapPhysUsed at hphys_tr; unfold heapSlotsUsed at hslots_tr
  have hp_fin : DESER_WARMUP_PHYS + (remPhys - dRemP) +
      capsPaidPhys ru' cuL' cu15' cu19' m63Paid ≤
      ((physRem - (pa - dPa)) + bPhys) + newMedPhysSum gid0 st'' + newOtherPhysSum gid0 st'' +
        4096 * (st''.metaAreas.length - ma0) := by
    rw [hcP, hmp'', hop_sum'', hmeta''.1]
    generalize DESER_WARMUP_PHYS = W at hp0 ⊢
    generalize capsPaidPhys ru cuL cu15 cu19 m63Paid = CP at hp0 ⊢
    generalize newMedPhysSum gid0 st = MP0 at hp0 hpb_eq
    generalize newOtherPhysSum gid0 st = OP0 at hp0 hpb_eq
    generalize newMedPhysSum gid0 st' = MP1 at hpb_eq ⊢
    generalize newOtherPhysSum gid0 st' = OP1 at hpb_eq ⊢
    generalize (st.groups.map GroupDesc.physBytes).sum = PB0 at hpb_eq hphys_tr
    generalize (st'.groups.map GroupDesc.physBytes).sum = PB1 at hpb_eq hphys_tr
    generalize st.metaAreas.length = MA0 at hma0 hp0 hphys_tr
    generalize st'.metaAreas.length = MA1 at hma1 hphys_tr ⊢
    generalize poolAllocPhys req = PAP at hbudP hdP_le
    clear * - hdP_rem hdP_pa hbudP hdP_le hma0 hma1 hp0 hpb_eq hphys_tr; omega
  have hs_fin : 100 * DESER_WARMUP_SLOTS64 + (remSlots6400 - dRemS) +
      capsPaidS6400 ru' cuL' cu15' cu19' m63Paid ≤
      6400 * ((slotsRem - (sa - dSa)) + bSlots) + 12800 * newMedCountSum gid0 st'' +
        12800 * newOtherCountSum gid0 st'' + 12800 * (st''.metaAreas.length - ma0) := by
    rw [hcS, hmcs'', hocs'', hmeta''.1]
    generalize DESER_WARMUP_SLOTS64 = WS at hs0 ⊢
    generalize capsPaidS6400 ru cuL cu15 cu19 m63Paid = CS at hs0 ⊢
    generalize newMedCountSum gid0 st = MC0 at hs0 hmc_eq
    generalize newOtherCountSum gid0 st = OC0 at hs0 hmc_eq
    generalize newMedCountSum gid0 st' = MC1 at hmc_eq ⊢
    generalize newOtherCountSum gid0 st' = OC1 at hmc_eq ⊢
    generalize mappedGroupCount st = MG0 at hmc_eq hslots_tr
    generalize mappedGroupCount st' = MG1 at hmc_eq hslots_tr
    generalize st.metaAreas.length = MA0 at hma0 hs0 hslots_tr
    generalize st'.metaAreas.length = MA1 at hma1 hslots_tr ⊢
    generalize poolAllocSlots6400 req = PAS at hbudS hdS_le
    clear * - hdS_rem hdS_sa hbudS hdS_le hma0 hma1 hs0 hmc_eq hslots_tr; omega
  exact ⟨by omega, by rw [hmeta''.1]; exact hma1, hold'',
    by rw [hmeta''.1, hmeta''.2.1, hmeta''.2.2.1]; exact hmb1,
    hop'', hwf'', tagOf1, ru', cuL', cu15', cu19', m63Paid, htwf'', hcaps'', hmc'', hp_fin, hs_fin⟩

/-- Pooled slotted allocation (`1 ≤ req < MMAP_THRESHOLD`) spending `poolAllocPhys req` and
`poolAllocSlots6400 req` from `(remPhys, remSlots6400)` with `(pa, sa) = (0, 0)`. -/
theorem deserPoolPred_alloc_slotted {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st st'' : MallocngState} {pe se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hp_rem : poolAllocPhys req ≤ remPhys) (hs_rem : poolAllocSlots6400 req ≤ remSlots6400)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st 0 pe 0 se)
    (hstep : SlottedOpenStepAt .gib2 false req pe se st st'' physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)
      st'' 0 physRem 0 slotsRem := by
  have hcore := deserPoolPredCore_slotted_gen (bPhys := 0) (bSlots := 0)
    h1 hlt hp_rem (Nat.le_refl 0) hs_rem (Nat.le_refl 0)
    (by omega) (by omega) hinv (by simpa using hP.1) (by simpa using hstep)
  have hpe := (deserPoolPredCore_pe_se_floor hP.1).1
  have hmc : mallocPhysCost req ≤ 1081344 := by
    unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  have hgib : Gib2IfacePred st (mallocPhysCost req) (pe - mallocPhysCost req) 0 se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hgib' := gib2IfacePred_slotted h1 hlt (Nat.le_refl _) hgib
    (by simpa [show mallocPhysCost req + (pe - mallocPhysCost req) = pe by omega] using hstep)
  exact ⟨by simpa using hcore, by simpa [Gib2IfacePred] using hgib'⟩

theorem deserPoolPred_slotted_bfloor (gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 : Nat)
    {st st'' : MallocngState} {pa pe sa se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hpc : mallocPhysCost req ≤ pa) (hsc_cost : mallocSlotsCost req ≤ sa)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 st''
      (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  obtain ⟨hbP, hbS⟩ := poolAlloc_le_mallocCost_slotted h1 hlt
  have hcore := deserPoolPredCore_slotted_gen (bPhys := bPhys) (bSlots := bSlots)
    h1 hlt (Nat.zero_le _) hpc (Nat.zero_le _) hsc_cost (by omega) (by omega) hinv hP.1 hstep
  exact ⟨by simpa using hcore, gib2IfacePred_slotted h1 hlt hpc hP.2 hstep⟩

/-- Standard `MallocngIface` slotted allocation spending `mallocPhysCost req` / `mallocSlotsCost req`
from `(pa, sa)` at unchanged `(remPhys, remSlots6400)`. -/
theorem deserPoolPred_slotted_floor (gid0 ma0 m0 remPhys remSlots6400 : Nat)
    {st st'' : MallocngState} {pa pe sa se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hpc : mallocPhysCost req ≤ pa) (hsc_cost : mallocSlotsCost req ≤ sa)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st''
      (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  simpa [DeserPoolBPred] using deserPoolPred_slotted_bfloor gid0 ma0 m0 0 0 remPhys remSlots6400
    h1 hlt hpc hsc_cost hinv (by simpa [DeserPoolBPred] using hP) hstep

private theorem deserPoolPredCore_mmap_gen
    {gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 dRemP dPa dRemS dSa : Nat}
    {st st' : MallocngState} {newG : GroupDesc} {pa pe sa se req physRem slotsRem : Nat}
    (_hge : MMAP_THRESHOLD ≤ req)
    (hdP_rem : dRemP ≤ remPhys) (hdP_pa : dPa ≤ pa)
    (hdS_rem : dRemS ≤ remSlots6400) (hdS_sa : dSa ≤ sa)
    (hbudP : Arm64.pageAlignUp (req + 20) + 41 ≤ dRemP + dPa)
    (hbudS : 12928 ≤ dRemS + 6400 * dSa)
    (_hinv : MallocngStateInv st)
    (hP : DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa (pe + bPhys) sa (se + bSlots))
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    DeserPoolPredCore gid0 ma0 m0 (remPhys - dRemP) (remSlots6400 - dRemS)
      st' (pa - dPa) ((physRem - (pa - dPa)) + bPhys) (sa - dSa) ((slotsRem - (sa - dSa)) + bSlots) := by
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0,
    tagOf, ru, cuL, cu15, cu19, m63Paid, htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP
  obtain ⟨_, _, hng_slots⟩ := VerifiedLibraries.Mallocng.Mmap63OpenStepAt.nextAllocId_eq hstep
  obtain ⟨hinv', _, _, _, hng_gid, _, hsc63, _, _, _, _, hgrps', _, _, hout⟩ := hstep
  have hng_mp_pos : 0 < newG.mapPages := by
    have hg_wf := (mallocngStateInv_group_props hinv').1 newG
      (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    exact (hg_wf.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  obtain ⟨_, _, hnc0⟩ := inv_to_slotChildSound _hinv hop0
  have hng_ge : gid0 ≤ newG.groupId := by omega
  have hold' : (st'.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 := by
    rw [hgrps', List.filter_append, filter_singleton, List.length_append]
    simp [show ¬ newG.groupId < gid0 by omega, hm0]
  have hnc' : NewSlotNewChild gid0 st' := by
    intro pg hpg hge k hk cgid r o heq
    rw [hgrps', List.mem_append] at hpg
    rcases hpg with h0 | hn
    · exact hnc0 pg h0 hge k hk cgid r o heq
    · simp only [List.mem_singleton] at hn; subst pg
      have hm := heq ▸ List.getElem_mem hk; rw [hng_slots, List.mem_singleton] at hm; nomatch hm
  have hop' : OldParentClosed gid0 st' := oldParentClosed_of_newSlotNewChild hinv' hnc'
  have hwf' : NewGroupWf gid0 st' := by
    refine ⟨fun g hg => ?_, fun g hg hge h48 => ?_⟩
    · rw [hgrps', List.mem_append] at hg
      rcases hg with h0 | hn
      · exact hwf0.1 g h0
      · simp only [List.mem_singleton] at hn; subst g; exact Or.inr hsc63
    · rw [hgrps', List.mem_append] at hg
      rcases hg with h0 | hn
      · exact hwf0.2 g h0 hge h48
      · simp only [List.mem_singleton] at hn; subst g; rw [hsc63] at h48; unfold MMAP_SC at h48; omega
  have htwf' : SlotTagWf gid0 tagOf st' := by
    refine ⟨fun g hg hge hmp0 => ?_, fun pg hpg hge cgid preq0 off0 hm => ?_⟩
    · rw [hgrps', List.mem_append] at hg
      rcases hg with h0 | hn
      · exact htwf0.1 g h0 hge hmp0
      · simp only [List.mem_singleton] at hn; subst g; exact absurd hmp0 (Nat.ne_of_gt hng_mp_pos)
    · rw [hgrps', List.mem_append] at hpg
      rcases hpg with h0 | hn
      · exact htwf0.2 pg h0 hge cgid preq0 off0 hm
      · simp only [List.mem_singleton] at hn; subst pg
        rw [hng_slots, List.mem_singleton] at hm; nomatch hm
  have h63' : mmap63NewCount gid0 st' = mmap63NewCount gid0 st + 1 := by
    unfold mmap63NewCount; rw [hgrps', List.filter_append, filter_singleton, List.length_append]
    simp [hng_ge, hsc63]
  have hnr : ∀ r < 48, isNewRootAt gid0 r newG = false := fun r hr => by
    unfold isNewRootAt; rw [hsc63]; unfold MMAP_SC; simp [show 63 ≠ r by omega]
  have hrp' : ∀ r < 48, newRootPhysAt gid0 r st' = newRootPhysAt gid0 r st := fun r hr => by
    unfold newRootPhysAt; rw [hgrps', List.filter_append, filter_singleton, hnr r hr]; simp
  have hrc' : ∀ r < 48, newRootCountAt gid0 r st' = newRootCountAt gid0 r st := fun r hr => by
    unfold newRootCountAt; rw [hgrps', List.filter_append, filter_singleton, hnr r hr]; simp
  have hru' : ∀ r < 48, newRootUserAt gid0 r st' = newRootUserAt gid0 r st := fun r hr => by
    unfold newRootUserAt; rw [hgrps', List.filter_append, filter_singleton, hnr r hr]; simp
  have hmap0' : ∀ (p : GroupDesc → Bool), p newG = false →
      (st'.groups.filter p).length = (st.groups.filter p).length ∧
      ((st'.groups.filter p).map groupUserSlots).sum = ((st.groups.filter p).map groupUserSlots).sum :=
    fun p hp => by rw [hgrps', List.filter_append, filter_singleton, hp]; simp
  have hcaps' : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 (m63Paid + 1) st' := by
    refine ⟨by rw [h63']; have := hcaps0.1; omega, fun r hr => hru' r hr ▸ hcaps0.2.1 r hr,
      fun c hc t ht => ?_, fun t ht => ?_, ?_, ?_,
      fun r hr ho => by rw [hrp' r hr, hrc' r hr]; exact hcaps0.2.2.2.2.2.2.1 r hr ho,
      fun r hr => ?_⟩
    · obtain ⟨h1, h2⟩ := hmap0' (isNewLeafAt gid0 tagOf c t) (by unfold isNewLeafAt; simp [Nat.ne_of_gt hng_mp_pos])
      unfold newLeafUserAt newLeafCountAt; rw [h2, h1]; exact hcaps0.2.2.1 c hc t ht
    · obtain ⟨h1, h2⟩ := hmap0' (isNewNested15At gid0 tagOf t) (by unfold isNewNested15At; simp [Nat.ne_of_gt hng_mp_pos])
      unfold newNested15UserAt newNested15CountAt; rw [h2, h1]; exact hcaps0.2.2.2.1 t ht
    · obtain ⟨_, h2⟩ := hmap0' (isNewNested19 gid0) (by unfold isNewNested19; simp [Nat.ne_of_gt hng_mp_pos])
      unfold newNested19User; rw [h2]; exact hcaps0.2.2.2.2.1
    · obtain ⟨h1, _⟩ := hmap0' (isNewNested19 gid0) (by unfold isNewNested19; simp [Nat.ne_of_gt hng_mp_pos])
      unfold newNested19Count; rw [h1]; exact hcaps0.2.2.2.2.2.1
    · have hr48 : r < 48 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      rw [hrp' r hr48]; exact hcaps0.2.2.2.2.2.2.2 r hr
  have hmp_sum : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by
    unfold newMedPhysSum; rw [hrp' 15 (by omega), hrp' 19 (by omega), hrp' 23 (by omega)]
  have hop_sum : newOtherPhysSum gid0 st' = newOtherPhysSum gid0 st :=
    sumBelow_congr 48 fun r hr => by split <;> simp [hrp' r hr]
  have hmcs_sum : newMedCountSum gid0 st' = newMedCountSum gid0 st := by
    unfold newMedCountSum; rw [hrc' 15 (by omega), hrc' 19 (by omega), hrc' 23 (by omega)]
  have hocs_sum : newOtherCountSum gid0 st' = newOtherCountSum gid0 st :=
    sumBelow_congr 48 fun r hr => by split <;> simp [hrc' r hr]
  have hlen' : st'.groups.length = st.groups.length + 1 := by
    rw [hgrps', List.length_append, List.length_singleton]
  have hgrp_b := newGroups_le_maxNewGroups hm0 hwf0 htwf0 hcaps0
  have hng_mono : maxNewGroups ru cuL cu15 cu19 m63Paid + 1 = maxNewGroups ru cuL cu15 cu19 (m63Paid + 1) := by
    unfold maxNewGroups; dsimp only; omega
  have hcP : capsPaidPhys ru cuL cu15 cu19 (m63Paid + 1) = capsPaidPhys ru cuL cu15 cu19 m63Paid + 41 := by
    unfold capsPaidPhys; omega
  have hcS : capsPaidS6400 ru cuL cu15 cu19 (m63Paid + 1) = capsPaidS6400 ru cuL cu15 cu19 m63Paid + 128 := by
    unfold capsPaidS6400; omega
  unfold freeMetaSupply at hmb0
  rcases hout with ⟨_, hma_eq, _, _, _⟩ | ⟨_, hf0, ha0, hma_inc, hf', ha', _, _, _, _⟩
  · refine ⟨by omega, by omega, hold', by unfold freeMetaSupply; omega, hop', hwf',
      tagOf, ru, cuL, cu15, cu19, m63Paid + 1, htwf', hcaps',
      by rw [hma_eq, ← hng_mono]; omega,
      by rw [hcP, hmp_sum, hop_sum, hma_eq]; omega,
      by rw [hcS, hmcs_sum, hocs_sum, hma_eq]; omega⟩
  · rw [hf0, ha0] at hmb0; simp only [List.length_nil] at hmb0
    refine ⟨by omega, by omega, hold',
      by unfold freeMetaSupply; rw [hlen', hf', ha', hma_inc]; simp only [List.length_nil]; omega,
      hop', hwf', tagOf, ru, cuL, cu15, cu19, m63Paid + 1, htwf', hcaps', ?_,
      by rw [hcP, hmp_sum, hop_sum, hma_inc]; omega,
      by rw [hcS, hmcs_sum, hocs_sum, hma_inc]; omega⟩
    rw [hma_inc, ← hng_mono]
    have hsub : (st.metaAreas.length + 1 - ma0) - 1 = st.metaAreas.length - ma0 := by omega
    rw [hsub]; generalize maxNewGroups ru cuL cu15 cu19 m63Paid = M at hgrp_b ⊢; omega

/-- Pooled `MMAP_SC` allocation (`MMAP_THRESHOLD ≤ req`) spending `poolAllocPhys req` and
`poolAllocSlots6400 req` from `(remPhys, remSlots6400)` with `(pa, sa) = (0, 0)`. -/
theorem deserPoolPred_alloc_mmap {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st st' : MallocngState} {newG : GroupDesc} {pe se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req)
    (hp_rem : poolAllocPhys req ≤ remPhys) (hs_rem : poolAllocSlots6400 req ≤ remSlots6400)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st 0 pe 0 se)
    (hstep : Mmap63OpenStepAt .gib2 false req pe se st st' newG physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)
      st' 0 physRem 0 slotsRem := by
  have hp_b : Arm64.pageAlignUp (req + 20) + 41 ≤ poolAllocPhys req := by
    have ha : Arm64.pageAlignUp (req + 20) = (req + 20 + 4095) / 4096 * 4096 := rfl
    unfold MMAP_THRESHOLD at hge; unfold poolAllocPhys
    simp only [show req ≠ 0 by omega, show ¬ req ≤ 126 by omega, ↓reduceIte, ha]; omega
  have hs_b : 12928 ≤ poolAllocSlots6400 req := by
    unfold MMAP_THRESHOLD at hge; unfold poolAllocSlots6400
    simp only [show req ≠ 0 by omega, show ¬ req ≤ 64 by omega, show ¬ req ≤ 108 by omega,
      show ¬ req ≤ 126 by omega, ↓reduceIte]; omega
  have hcore := deserPoolPredCore_mmap_gen (bPhys := 0) (bSlots := 0)
    hge hp_rem (Nat.le_refl 0) hs_rem (Nat.le_refl 0)
    (by omega) (by omega) hinv (by simpa using hP.1) (by simpa using hstep)
  have hpe := (deserPoolPredCore_pe_se_floor hP.1).1
  have hm_phys : mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  have hgib : Gib2IfacePred st (mallocPhysCost req) (pe - mallocPhysCost req) 0 se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hgib' := gib2IfacePred_mmap hge (Nat.le_refl _) hgib
    (by simpa [show mallocPhysCost req + (pe - mallocPhysCost req) = pe by omega] using hstep)
  exact ⟨by simpa using hcore, by simpa [Gib2IfacePred] using hgib'⟩

theorem deserPoolPred_mmap_bfloor (gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 : Nat)
    {st st' : MallocngState} {newG : GroupDesc} {pa pe sa se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req)
    (hpc : mallocPhysCost req ≤ pa) (hsc_cost : mallocSlotsCost req ≤ sa)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 st'
      (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  have hm_phys : mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  have hm_slots : mallocSlotsCost req = 12 := by unfold mallocSlotsCost; simp [Nat.not_lt.mpr hge]
  have hcore := deserPoolPredCore_mmap_gen (bPhys := bPhys) (bSlots := bSlots)
    hge (Nat.zero_le _) hpc (Nat.zero_le _) hsc_cost (by omega) (by omega) hinv hP.1 hstep
  exact ⟨by simpa using hcore, gib2IfacePred_mmap hge hpc hP.2 hstep⟩

/-- Standard `MallocngIface` `MMAP_SC` allocation spending `mallocPhysCost req` / `mallocSlotsCost req`
from `(pa, sa)` at unchanged `(remPhys, remSlots6400)`. -/
theorem deserPoolPred_mmap_floor (gid0 ma0 m0 remPhys remSlots6400 : Nat)
    {st st' : MallocngState} {newG : GroupDesc} {pa pe sa se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req)
    (hpc : mallocPhysCost req ≤ pa) (hsc_cost : mallocSlotsCost req ≤ sa)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st'
      (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  simpa [DeserPoolBPred] using deserPoolPred_mmap_bfloor gid0 ma0 m0 0 0 remPhys remSlots6400
    hge hpc hsc_cost hinv (by simpa [DeserPoolBPred] using hP) hstep

/-! ## 3. `FreeBlockOpenPost` Conservation (via `Common.PoolPotentialCore`) -/

private theorem sumBelow_zero (n : Nat) : sumBelow (fun _ => 0) n = 0 := by
  induction n with | zero => rfl | succ k ih => unfold sumBelow; exact ih

private theorem sumBelow_ind (c v : Nat) : ∀ n, sumBelow (fun r => if r = c then v else 0) n = if c < n then v else 0
  | 0 => rfl
  | k + 1 => by
    unfold sumBelow; rw [sumBelow_ind c v k]
    by_cases hck : c = k
    · subst hck; simp
    · simp only [Ne.symm hck, ↓reduceIte, Nat.add_zero]
      by_cases hlt : c < k
      · simp [hlt, show c < k + 1 by omega]
      · simp [hlt, show ¬ c < k + 1 by omega]

private theorem rootAt_med_other_sum (gid0 : Nat) (fn : GroupDesc → Nat) (gs : List GroupDesc) :
    (((gs.filter (isNewRootAt gid0 15)).map fn).sum +
     ((gs.filter (isNewRootAt gid0 19)).map fn).sum +
     ((gs.filter (isNewRootAt gid0 23)).map fn).sum) +
    sumBelow (fun r => if isOtherRootSc r then ((gs.filter (isNewRootAt gid0 r)).map fn).sum else 0) 48 =
    ((gs.filter (fun g => decide (0 < g.mapPages))).map
      (fun g => if decide (gid0 ≤ g.groupId) && decide (g.sc < 48) then fn g else 0)).sum := by
  induction gs with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil, ite_self, Nat.add_zero]
    exact sumBelow_zero 48
  | cons g tl ih =>
    have hsplit : ∀ r, (if isOtherRootSc r then (((g :: tl).filter (isNewRootAt gid0 r)).map fn).sum else 0) =
        (if isOtherRootSc r && isNewRootAt gid0 r g then fn g else 0) +
        (if isOtherRootSc r then ((tl.filter (isNewRootAt gid0 r)).map fn).sum else 0) := fun r => by
      rw [List.filter_cons]; cases isOtherRootSc r <;> cases isNewRootAt gid0 r g <;> simp
    rw [sumBelow_congr 48 fun r _ => hsplit r, sumBelow_add]
    have hsingle :
        ((if isNewRootAt gid0 15 g then fn g else 0) +
         (if isNewRootAt gid0 19 g then fn g else 0) +
         (if isNewRootAt gid0 23 g then fn g else 0)) +
        sumBelow (fun r => if isOtherRootSc r && isNewRootAt gid0 r g then fn g else 0) 48 =
        (if decide (0 < g.mapPages) then
          if decide (gid0 ≤ g.groupId) && decide (g.sc < 48) then fn g else 0
        else 0) := by
      by_cases hmp : 0 < g.mapPages
      · by_cases hge : gid0 ≤ g.groupId
        · by_cases h48 : g.sc < 48
          · simp only [hmp, hge, h48, decide_true, Bool.and_self, ↓reduceIte]
            by_cases hm : isMedSc g.sc = true
            · have hoth0 : sumBelow (fun r => if isOtherRootSc r && isNewRootAt gid0 r g then fn g else 0) 48 = 0 := by
                rw [sumBelow_congr 48 (g := fun _ => 0) fun r _ => ?_, sumBelow_zero]
                by_cases hr : r = g.sc
                · subst hr; unfold isOtherRootSc; simp [hm]
                · unfold isNewRootAt; simp [beq_false_of_ne (Ne.symm hr)]
              rw [hoth0, Nat.add_zero]
              rcases (isMedSc_iff g.sc).mp hm with h | h | h <;> simp [isNewRootAt, hmp, hge, h]
            · have h15 : g.sc ≠ 15 := fun h => by rw [h] at hm; simp [isMedSc] at hm
              have h19 : g.sc ≠ 19 := fun h => by rw [h] at hm; simp [isMedSc] at hm
              have h23 : g.sc ≠ 23 := fun h => by rw [h] at hm; simp [isMedSc] at hm
              have hoth_eq : sumBelow (fun r => if isOtherRootSc r && isNewRootAt gid0 r g then fn g else 0) 48 =
                  sumBelow (fun r => if r = g.sc then fn g else 0) 48 :=
                sumBelow_congr 48 fun r _ => by
                  by_cases hr : r = g.sc
                  · subst hr; unfold isOtherRootSc isNewRootAt; simp [h48, hm, hmp, hge]
                  · unfold isNewRootAt; simp [hr, beq_false_of_ne (Ne.symm hr)]
              rw [hoth_eq, sumBelow_ind g.sc (fn g) 48]
              simp [isNewRootAt, h15, h19, h23, h48]
          · have hoth0 : sumBelow (fun r => if isOtherRootSc r && isNewRootAt gid0 r g then fn g else 0) 48 = 0 := by
              rw [sumBelow_congr 48 (g := fun _ => 0) fun r hr => ?_, sumBelow_zero]
              unfold isNewRootAt; simp [show g.sc ≠ r by omega]
            rw [hoth0]; simp [isNewRootAt, h48, show g.sc ≠ 15 by omega, show g.sc ≠ 19 by omega, show g.sc ≠ 23 by omega]
        · have hoth0 : sumBelow (fun r => if isOtherRootSc r && isNewRootAt gid0 r g then fn g else 0) 48 = 0 := by
            rw [sumBelow_congr 48 (g := fun _ => 0) fun _ _ => by unfold isNewRootAt; simp [hge], sumBelow_zero]
          rw [hoth0]; simp [isNewRootAt, hge]
      · have hoth0 : sumBelow (fun r => if isOtherRootSc r && isNewRootAt gid0 r g then fn g else 0) 48 = 0 := by
          rw [sumBelow_congr 48 (g := fun _ => 0) fun _ _ => by unfold isNewRootAt; simp [hmp], sumBelow_zero]
        rw [hoth0]; simp [isNewRootAt, hmp]
    rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons]
    cases h15 : isNewRootAt gid0 15 g <;> cases h19 : isNewRootAt gid0 19 g <;>
      cases h23 : isNewRootAt gid0 23 g <;> cases hmp : decide (0 < g.mapPages) <;>
      simp only [h15, h19, h23, hmp, List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte] at hsingle ⊢ <;>
      omega

private theorem map_ones_sum (xs : List GroupDesc) : (xs.map (fun _ => 1)).sum = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem deserPoolPredCore_free_floor (gid0 ma0 m0 remPhys remSlots6400 : Nat)
    {st st2 : MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st2 (pa + freePhysRefund req)
      (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0,
    tagOf, ru, cuL, cu15, cu19, m63Paid, htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP
  have hmatch := freeBlockOpenPost_group_match hgPos hidx hinv hpost
  have hmd := freeBlockOpenPost_mapped_diff hgPos hidx hinv hpost
  have hnd_st : (st.groups.map GroupDesc.groupId).Nodup := inv_groupId_nodup hinv
  have hnd_st2 : (st2.groups.map GroupDesc.groupId).Nodup := inv_groupId_nodup hpost.inv
  have hfl_le : ∀ (p : GroupDesc → Bool),
      (∀ g' g, g'.groupId = g.groupId → g'.sc = g.sc → g'.mapPages = g.mapPages → p g' = p g) →
      (st2.groups.filter p).length ≤ (st.groups.filter p).length := fun p hp =>
    nodup_length_le_of_gid_sub _ _
      (hnd_st2.sublist (List.Sublist.map _ (List.filter_sublist)))
      (hnd_st.sublist (List.Sublist.map _ (List.filter_sublist)))
      fun g' hg' => by
        obtain ⟨hg'2, hpg'⟩ := List.mem_filter.mp hg'
        obtain ⟨g, hg, hid, hsc, hmp, _⟩ := hmatch g' hg'2
        exact ⟨g, List.mem_filter.mpr ⟨hg, hp g' g hid hsc hmp ▸ hpg'⟩, hid⟩
  have hfs_le : ∀ (p : GroupDesc → Bool) (w : GroupDesc → Nat),
      (∀ g' g, g'.groupId = g.groupId → g'.sc = g.sc → g'.mapPages = g.mapPages → p g' = p g) →
      (∀ g' g, g'.groupId = g.groupId → g'.sc = g.sc → g'.mapPages = g.mapPages →
        groupUserSlots g' ≤ groupUserSlots g → w g' ≤ w g) →
      ((st2.groups.filter p).map w).sum ≤ ((st.groups.filter p).map w).sum := fun p w hp hw =>
    nodup_sub_sum_le w _ _
      (hnd_st2.sublist (List.Sublist.map _ (List.filter_sublist)))
      (hnd_st.sublist (List.Sublist.map _ (List.filter_sublist)))
      fun g' hg' => by
        obtain ⟨hg'2, hpg'⟩ := List.mem_filter.mp hg'
        obtain ⟨g, hg, hid, hsc, hmp, _, _, hu_le, _⟩ := hmatch g' hg'2
        exact ⟨g, List.mem_filter.mpr ⟨hg, hp g' g hid hsc hmp ▸ hpg'⟩, hid, hw g' g hid hsc hmp hu_le⟩
  have hold2 : (st2.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 :=
    Nat.le_trans (hfl_le _ fun _ _ hid _ _ => by rw [hid]) hm0
  have hmb2 : st2.groups.length + freeMetaSupply st2 = m0 + 101 * (st2.metaAreas.length - ma0) := by
    have hbe := hpost.meta_budget_eq; unfold freeMetaSupply at hmb0 ⊢; rw [hpost.meta_next.1]; omega
  have hop2 : OldParentClosed gid0 st2 := fun g' hg' hlt pid pidx hps => by
    obtain ⟨g, hg, hid, _, _, hps0, _⟩ := hmatch g' hg'
    exact hop0 g hg (hid ▸ hlt) pid pidx (hps0 ▸ hps)
  have hwf2 : NewGroupWf gid0 st2 := by
    refine ⟨fun g' hg' => ?_, fun g' hg' hge h48 => ?_⟩
    · obtain ⟨g, hg, _, hsc, _⟩ := hmatch g' hg'; rw [hsc]; exact hwf0.1 g hg
    · obtain ⟨g, hg, hid, hsc, hmp, _, hlen, _, _, _, _, _, hnp⟩ := hmatch g' hg'
      have hw := hwf0.2 g hg (hid ▸ hge) (hsc ▸ h48)
      have hpb : g'.physBytes = g.physBytes := by unfold GroupDesc.physBytes; rw [hmp]
      rw [hsc, hmp, hpb, hlen]
      refine ⟨hw.1, fun sl hsl hns => ?_, hw.2.2.1, hw.2.2.2⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsl
      cases heq : g'.slots[k]'hk with
      | free _ | userAlloc _ _ _ => rw [heq] at hns; cases hns
      | nestedGroup cgid' preq' off' =>
        obtain ⟨preq0, off0, h0⟩ := hnp k hk cgid' preq' off' heq
        exact hw.2.1 _ (h0 ▸ List.getElem_mem _) rfl
  have htwf2 : SlotTagWf gid0 tagOf st2 := by
    refine ⟨fun g' hg' hge hmp0 => ?_, fun pg' hpg' hge cgid preq0 off0 hm => ?_⟩
    · obtain ⟨g, hg, hid, hsc, hmp, _, hlen, _⟩ := hmatch g' hg'
      rw [hid, hsc, hlen]; exact htwf0.1 g hg (hid ▸ hge) (hmp ▸ hmp0)
    · obtain ⟨pg, hpg, hid, hsc, hmp, _, hlen, _, _, _, _, _, hnp⟩ := hmatch pg' hpg'
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
      obtain ⟨preq1, off1, h0⟩ := hnp k hk cgid preq0 off0 heq
      have hct : childTag pg' (tagOf pg'.groupId) = childTag pg (tagOf pg.groupId) := by
        unfold childTag; rw [hid, hsc, hmp, hlen]
      rw [hct]; exact htwf0.2 pg hpg (hid ▸ hge) cgid preq1 off1 (h0 ▸ List.getElem_mem _)
  have hcaps2 : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st2 := by
    have hrp_le : ∀ r, newRootPhysAt gid0 r st2 ≤ newRootPhysAt gid0 r st := fun r =>
      hfs_le (isNewRootAt gid0 r) GroupDesc.physBytes
        (fun _ _ hid hsc hmp => by unfold isNewRootAt; rw [hid, hsc, hmp])
        (fun _ _ _ _ hmp _ => by unfold GroupDesc.physBytes; rw [hmp])
    have hrc_le : ∀ r, newRootCountAt gid0 r st2 ≤ newRootCountAt gid0 r st := fun r =>
      hfl_le (isNewRootAt gid0 r) fun _ _ hid hsc hmp => by unfold isNewRootAt; rw [hid, hsc, hmp]
    refine ⟨Nat.le_trans (hfl_le _ fun _ _ hid hsc _ => by rw [hid, hsc]) hcaps0.1,
      fun r hr => Nat.le_trans (hfs_le _ groupUserSlots
        (fun _ _ hid hsc hmp => by unfold isNewRootAt; rw [hid, hsc, hmp]) (fun _ _ _ _ _ h => h)) (hcaps0.2.1 r hr),
      fun c hc t ht =>
        ⟨Nat.le_trans (hfs_le _ groupUserSlots
          (fun _ _ hid hsc hmp => by unfold isNewLeafAt; rw [hid, hsc, hmp]) (fun _ _ _ _ _ h => h)) (hcaps0.2.2.1 c hc t ht).1,
         Nat.le_trans (hfl_le _ fun _ _ hid hsc hmp => by unfold isNewLeafAt; rw [hid, hsc, hmp]) (hcaps0.2.2.1 c hc t ht).2⟩,
      fun t ht =>
        ⟨Nat.le_trans (hfs_le _ groupUserSlots
          (fun _ _ hid hsc hmp => by unfold isNewNested15At; rw [hid, hsc, hmp]) (fun _ _ _ _ _ h => h)) (hcaps0.2.2.2.1 t ht).1,
         Nat.le_trans (hfl_le _ fun _ _ hid hsc hmp => by unfold isNewNested15At; rw [hid, hsc, hmp]) (hcaps0.2.2.2.1 t ht).2⟩,
      Nat.le_trans (hfs_le _ groupUserSlots
        (fun _ _ hid hsc hmp => by unfold isNewNested19; rw [hid, hsc, hmp]) (fun _ _ _ _ _ h => h)) hcaps0.2.2.2.2.1,
      Nat.le_trans (hfl_le _ fun _ _ hid hsc hmp => by unfold isNewNested19; rw [hid, hsc, hmp]) hcaps0.2.2.2.2.2.1,
      fun r hr ho =>
        ⟨Nat.le_trans (hrp_le r) (hcaps0.2.2.2.2.2.2.1 r hr ho).1,
         Nat.le_trans (Nat.mul_le_mul_left 12800 (hrc_le r)) (hcaps0.2.2.2.2.2.2.1 r hr ho).2.1,
         Nat.le_trans (hrc_le r) (hcaps0.2.2.2.2.2.2.1 r hr ho).2.2⟩,
      fun r hr => Nat.le_trans (hrp_le r) (hcaps0.2.2.2.2.2.2.2 r hr)⟩
  let fP : GroupDesc → Nat := fun g => if decide (gid0 ≤ g.groupId) && decide (g.sc < 48) then g.physBytes else 0
  let fC : GroupDesc → Nat := fun g => if decide (gid0 ≤ g.groupId) && decide (g.sc < 48) then 1 else 0
  have hP_sum : ∀ s : MallocngState,
      newMedPhysSum gid0 s + newOtherPhysSum gid0 s =
        ((s.groups.filter (fun g => decide (0 < g.mapPages))).map fP).sum :=
    fun s => rootAt_med_other_sum gid0 GroupDesc.physBytes s.groups
  have hC_sum : ∀ s : MallocngState,
      newMedCountSum gid0 s + newOtherCountSum gid0 s =
        ((s.groups.filter (fun g => decide (0 < g.mapPages))).map fC).sum := fun s => by
    have h := rootAt_med_other_sum gid0 (fun _ => 1) s.groups
    have hrc : ∀ r, ((s.groups.filter (isNewRootAt gid0 r)).map (fun _ => 1)).sum = newRootCountAt gid0 r s :=
      fun r => map_ones_sum _
    unfold newMedCountSum newOtherCountSum
    simpa only [hrc] using h
  refine ⟨hpost.meta_next.2 ▸ hgid0, hpost.meta_next.1 ▸ hma0, hold2, hmb2, hop2, hwf2,
    tagOf, ru, cuL, cu15, cu19, m63Paid, htwf2, hcaps2, hpost.meta_next.1 ▸ hmc0, ?_, ?_⟩
  · by_cases hunmap : 0 < unmapPages
    · obtain ⟨g_u, _, _, hgu_pb, hgu_63, hdiff, _, _⟩ := hmd.1 hunmap
      have hdP := hdiff fP fun x y hid hsc hmp => by
        dsimp only [fP]; unfold GroupDesc.physBytes; rw [hid, hsc, hmp]
      rw [← hP_sum st, ← hP_sum st2] at hdP
      have hg0_wf := (mallocngStateInv_group_props hinv).1 (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
      rcases hg0_wf.2.2.2.2.2.2.2.2.1 with hg0_48 | hg0_63
      · have hsl_wf := hg0_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
        rw [hsl] at hsl_wf
        have hreq_lt : req < MMAP_THRESHOLD := Classical.byContradiction fun hge => by
          have := hsl_wf.2.2.2.2.1 (Nat.not_lt.mp hge); unfold MMAP_SC at this; omega
        have href0 : freePhysRefund req = 0 := by unfold freePhysRefund; simp [hreq_lt]
        have hfP_le : fP g_u ≤ unmapPages * 4096 := by dsimp only [fP]; split <;> omega
        rw [href0, hpost.meta_next.1]; omega
      · have hgu_eq := hgu_63 hg0_63
        have hfP0 : fP g_u = 0 := by
          dsimp only [fP]; rw [hgu_eq, hg0_63]; unfold MMAP_SC; simp
        rw [hpost.meta_next.1]; omega
    · have hun0 : unmapPages = 0 := by omega
      have href0 : freePhysRefund req = 0 := by have := hpost.mmap_and_refund.2; omega
      have hdP := (hmd.2 hun0).1 fP fun x y hid hsc hmp => by
        dsimp only [fP]; unfold GroupDesc.physBytes; rw [hid, hsc, hmp]
      rw [← hP_sum st, ← hP_sum st2] at hdP
      rw [href0, hun0, hpost.meta_next.1]; omega
  · by_cases hunmap : 0 < unmapPages
    · obtain ⟨g_u, _, _, _, _, hdiff, _, _⟩ := hmd.1 hunmap
      have hdC := hdiff fC fun x y hid hsc _ => by dsimp only [fC]; rw [hid, hsc]
      rw [← hC_sum st, ← hC_sum st2] at hdC
      have hfC_le : fC g_u ≤ 1 := by dsimp only [fC]; split <;> omega
      simp only [hunmap, ↓reduceIte]; rw [hpost.meta_next.1]; omega
    · have hun0 : unmapPages = 0 := by omega
      have hdC := (hmd.2 hun0).1 fC fun x y hid hsc _ => by dsimp only [fC]; rw [hid, hsc]
      rw [← hC_sum st, ← hC_sum st2] at hdC
      simp only [hunmap, ↓reduceIte, Nat.add_zero]; rw [hpost.meta_next.1]; omega

theorem deserPoolPred_free_floor (gid0 ma0 m0 remPhys remSlots6400 : Nat)
    {st st2 : MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st2 (pa + freePhysRefund req)
      (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) :=
  ⟨deserPoolPredCore_free_floor gid0 ma0 m0 remPhys remSlots6400 hgPos hidx hinv hP.1 hsl hpost,
    gib2IfacePred_free hP.2 hpost⟩

theorem deserPoolPred_free_bfloor (gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 : Nat)
    {st st2 : MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 st2 (pa + freePhysRefund req)
      (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  have hc := deserPoolPredCore_free_floor gid0 ma0 m0 remPhys remSlots6400 hgPos hidx hinv hP.1 hsl hpost
  refine ⟨?_, gib2IfacePred_free hP.2 hpost⟩
  simpa only [Nat.add_right_comm pe _ bPhys, Nat.add_right_comm se _ bSlots] using hc

/-! ## 4. `realloc` In-Place & `mremap` Conservation -/

private theorem filter_set_true_len_eq (p : SlotStatus → Bool) :
    ∀ (sls : List SlotStatus) {idx : Nat} (hidx : idx < sls.length) {v : SlotStatus},
      p (sls[idx]'hidx) = true → p v = true →
      ((sls.set idx v).filter p).length = (sls.filter p).length
  | [], _, hidx, _, _, _ => nomatch hidx
  | _ :: _, 0, _, _, hs, hv => by
    simp only [List.getElem_cons_zero] at hs; dsimp only [List.set, List.filter]; rw [hs, hv]; simp
  | s :: tl, _ + 1, hidx, _, hs, hv => by
    simp only [List.getElem_cons_succ] at hs
    have ih := filter_set_true_len_eq p tl (Nat.lt_of_succ_lt_succ hidx) hs hv
    dsimp only [List.set, List.filter]; cases p s <;> simp [ih]

theorem deserPoolPredCore_inPlaceResize_pres {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st : MallocngState} {peTot seTot allocId oldReq newReq gPos idx off : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hP : DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st 0 peTot 0 seTot) :
    DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400
      (inPlaceResizeState st gPos idx allocId newReq off) 0 peTot 0 seTot := by
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0, tagOf, ru, cuL, cu15, cu19, m63Paid,
    htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP
  let st' := inPlaceResizeState st gPos idx allocId newReq off
  let g0 := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
  have hst'_grps : st'.groups = st.groups.set gPos g' := by
    dsimp only [st']; unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hmeta : st'.metaAreas = st.metaAreas ∧ st'.nextGroupId = st.nextGroupId ∧
      freeMetaSupply st' = freeMetaSupply st ∧ st'.groups.length = st.groups.length := by
    dsimp only [st']; unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
    exact ⟨rfl, rfl, rfl, List.length_set⟩
  have hg'_len : g'.slots.length = g0.slots.length := by dsimp only [g']; rw [List.length_set]
  have hg'_usr : groupUserSlots g' = groupUserSlots g0 := by
    unfold groupUserSlots; dsimp only [g', g0]
    exact filter_set_true_len_eq isUserSlot _ hidx (by rw [hsl]; rfl) rfl
  have hlen_eq : ∀ p : GroupDesc → Bool, p g' = p g0 →
      (st'.groups.filter p).length = (st.groups.filter p).length := fun p hp => by
    rw [hst'_grps]; exact set_filter_len_eq st.groups hgPos g' p hp
  have husr_eq : ∀ p : GroupDesc → Bool, p g' = p g0 →
      ((st'.groups.filter p).map groupUserSlots).sum = ((st.groups.filter p).map groupUserSlots).sum :=
    fun p hp => by rw [hst'_grps]; exact set_filter_sum_eq st.groups hgPos g' p groupUserSlots hp hg'_usr
  have hrp_eq : ∀ r, newRootPhysAt gid0 r st' = newRootPhysAt gid0 r st := fun r => by
    unfold newRootPhysAt; rw [hst'_grps]; exact set_filter_sum_eq st.groups hgPos g' _ GroupDesc.physBytes rfl rfl
  have hrc_eq : ∀ r, newRootCountAt gid0 r st' = newRootCountAt gid0 r st := fun r => hlen_eq _ rfl
  have hop' : OldParentClosed gid0 st' := fun x hx hlt pid pidx hps => by
    rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
    · exact hop0 x hin hlt pid pidx hps
    · exact hop0 g0 (List.getElem_mem hgPos) hlt pid pidx hps
  have hwf' : NewGroupWf gid0 st' := by
    refine ⟨fun x hx => ?_, fun x hx hge h48 => ?_⟩
    · rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact hwf0.1 x hin
      · exact hwf0.1 g0 (List.getElem_mem hgPos)
    · rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact hwf0.2 x hin hge h48
      · have hw := hwf0.2 g0 (List.getElem_mem hgPos) hge h48
        refine ⟨hg'_len ▸ hw.1, fun sl hsl' hn => ?_, hg'_len ▸ hw.2.2.1, hg'_len ▸ hw.2.2.2⟩
        rcases List.mem_or_eq_of_mem_set hsl' with hin | rfl
        · exact hw.2.1 sl hin hn
        · simp [isNestedSlot] at hn
  have htwf' : SlotTagWf gid0 tagOf st' := by
    refine ⟨fun x hx hge hmp0 => ?_, fun px hpx hge cgid preq0 off0 hm => ?_⟩
    · rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact htwf0.1 x hin hge hmp0
      · rw [hg'_len]; exact htwf0.1 g0 (List.getElem_mem hgPos) hge hmp0
    · rw [hst'_grps] at hpx; rcases List.mem_or_eq_of_mem_set hpx with hin | rfl
      · exact htwf0.2 px hin hge cgid preq0 off0 hm
      · have hct : childTag g' (tagOf g'.groupId) = childTag g0 (tagOf g0.groupId) := by
          unfold childTag; rw [hg'_len]
        rw [hct]; rcases List.mem_or_eq_of_mem_set hm with hin | heq_sl
        · exact htwf0.2 g0 (List.getElem_mem hgPos) hge cgid preq0 off0 hin
        · nomatch heq_sl
  have hcaps' : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st' :=
    ⟨by unfold mmap63NewCount; rw [hlen_eq _ rfl]; exact hcaps0.1,
     fun r hr => by unfold newRootUserAt; rw [husr_eq _ rfl]; exact hcaps0.2.1 r hr,
     fun c hc t ht => by unfold newLeafUserAt newLeafCountAt; rw [husr_eq _ rfl, hlen_eq _ rfl]; exact hcaps0.2.2.1 c hc t ht,
     fun t ht => by unfold newNested15UserAt newNested15CountAt; rw [husr_eq _ rfl, hlen_eq _ rfl]; exact hcaps0.2.2.2.1 t ht,
     by unfold newNested19User; rw [husr_eq _ rfl]; exact hcaps0.2.2.2.2.1,
     by unfold newNested19Count; rw [hlen_eq _ rfl]; exact hcaps0.2.2.2.2.2.1,
     fun r hr ho => by rw [hrp_eq r, hrc_eq r]; exact hcaps0.2.2.2.2.2.2.1 r hr ho,
     fun r hr => by rw [hrp_eq r]; exact hcaps0.2.2.2.2.2.2.2 r hr⟩
  have hmp_eq : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by
    unfold newMedPhysSum; rw [hrp_eq 15, hrp_eq 19, hrp_eq 23]
  have hop_s_eq : newOtherPhysSum gid0 st' = newOtherPhysSum gid0 st :=
    sumBelow_congr 48 fun r _ => by split <;> simp [hrp_eq r]
  have hmc_s_eq : newMedCountSum gid0 st' = newMedCountSum gid0 st := by
    unfold newMedCountSum; rw [hrc_eq 15, hrc_eq 19, hrc_eq 23]
  have hoc_eq : newOtherCountSum gid0 st' = newOtherCountSum gid0 st :=
    sumBelow_congr 48 fun r _ => by split <;> simp [hrc_eq r]
  refine ⟨hmeta.2.1 ▸ hgid0, hmeta.1 ▸ hma0, by rw [hlen_eq _ rfl]; exact hm0,
    by rw [hmeta.2.2.2, hmeta.2.2.1, hmeta.1]; exact hmb0,
    hop', hwf', tagOf, ru, cuL, cu15, cu19, m63Paid, htwf', hcaps',
    by rw [hmeta.1]; exact hmc0,
    by rw [hmp_eq, hop_s_eq, hmeta.1]; exact hp0,
    by rw [hmc_s_eq, hoc_eq, hmeta.1]; exact hs0⟩

/-- In-place `realloc` slack resize (`ReallocInplaceStepAt .gib2`) preserves `DeserPoolBPred`. -/
theorem deserPoolPred_inplace_bfloor (gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 oldReq pa sa : Nat) :
    ReallocInplaceStepAt .gib2 (DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400)
      (DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400) oldReq pa sa := by
  intro st pe se allocId newReq gPos idx off hgPos hidx hinv hcap hP hsl hsc hold hstr h131 hpc hsc_c
  refine ⟨?_, gib2IfacePred_inplace oldReq pa sa st pe se allocId newReq gPos idx off hgPos hidx
    hinv hcap hP.2 hsl hsc hold hstr h131 hpc hsc_c⟩
  have h1 := deserPoolPredCore_inPlaceResize_pres (newReq := newReq) hgPos hidx hsl hP.1
  exact deserPoolPredCore_mono (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) h1

theorem deserPoolPred_inplace_floor (gid0 ma0 m0 remPhys remSlots6400 oldReq pa sa : Nat) :
    ReallocInplaceStepAt .gib2 (DeserPoolPred gid0 ma0 m0 remPhys remSlots6400)
      (DeserPoolPred gid0 ma0 m0 remPhys remSlots6400) oldReq pa sa :=
  deserPoolPred_inplace_bfloor gid0 ma0 m0 0 0 remPhys remSlots6400 oldReq pa sa

theorem deserPoolPredCore_mremapResize_pres {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st : MallocngState} {peTot seTot allocId newReq gPos off : Nat}
    (hgPos : gPos < st.groups.length) (newBase : BitVec 64) (newPages : Nat)
    (hinv : MallocngStateInv st)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hmp_le : (st.groups[gPos]'hgPos).mapPages ≤ newPages)
    (hP : DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st 0 peTot 0 seTot) :
    DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400
      (mremapResizeState st gPos newBase newPages allocId newReq off) 0 peTot 0 seTot := by
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0, tagOf, ru, cuL, cu15, cu19, m63Paid,
    htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP
  let st' := mremapResizeState st gPos newBase newPages allocId newReq off
  let g0 := st.groups[gPos]'hgPos
  let g' := mremapResizeGroup g0 newBase newPages allocId newReq off
  have hst'_grps : st'.groups = st.groups.set gPos g' := by
    dsimp only [st']; unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hmeta : st'.metaAreas = st.metaAreas ∧ st'.nextGroupId = st.nextGroupId ∧
      freeMetaSupply st' = freeMetaSupply st ∧ st'.groups.length = st.groups.length := by
    dsimp only [st']; unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
    exact ⟨rfl, rfl, rfl, List.length_set⟩
  have hg0_mp_pos : 0 < g0.mapPages := by
    have hg0_wf := (mallocngStateInv_group_props hinv).1 g0 (List.getElem_mem hgPos)
    exact (hg0_wf.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  have hnp_pos : 0 < newPages := Nat.lt_of_lt_of_le hg0_mp_pos hmp_le
  have hsc' : g'.sc = MMAP_SC := hsc63
  have hold' : (st'.groups.filter (fun x => decide (x.groupId < gid0))).length ≤ m0 := by
    rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact hm0
  have hop' : OldParentClosed gid0 st' := fun x hx hlt pid pidx hps => by
    rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
    · exact hop0 x hin hlt pid pidx hps
    · exact hop0 g0 (List.getElem_mem hgPos) hlt pid pidx hps
  have hwf' : NewGroupWf gid0 st' := by
    refine ⟨fun x hx => ?_, fun x hx hge h48 => ?_⟩
    · rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact hwf0.1 x hin
      · exact Or.inr hsc'
    · rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact hwf0.2 x hin hge h48
      · rw [hsc'] at h48; unfold MMAP_SC at h48; omega
  have htwf' : SlotTagWf gid0 tagOf st' := by
    refine ⟨fun x hx hge hmp0 => ?_, fun px hpx hge cgid preq0 off0 hm => ?_⟩
    · rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact htwf0.1 x hin hge hmp0
      · dsimp only [g', mremapResizeGroup] at hmp0; omega
    · rw [hst'_grps] at hpx; rcases List.mem_or_eq_of_mem_set hpx with hin | rfl
      · exact htwf0.2 px hin hge cgid preq0 off0 hm
      · dsimp only [g', mremapResizeGroup] at hm; rw [List.mem_singleton] at hm; nomatch hm
  have hnr0 : ∀ r < 48, isNewRootAt gid0 r g0 = false := fun r hr => by
    unfold isNewRootAt; dsimp only [g0]; rw [hsc63]; unfold MMAP_SC; simp [show 63 ≠ r by omega]
  have hnr' : ∀ r < 48, isNewRootAt gid0 r g' = false := fun r hr => by
    unfold isNewRootAt; rw [hsc']; unfold MMAP_SC; simp [show 63 ≠ r by omega]
  have hfalse_eq : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat), p g' = false → p g0 = false →
      (st'.groups.filter p).length = (st.groups.filter p).length ∧
      ((st'.groups.filter p).map f).sum = ((st.groups.filter p).map f).sum := fun p f hp' hp0 => by
    rw [hst'_grps]
    exact ⟨set_filter_len_eq st.groups hgPos g' p (by rw [hp', hp0]),
      congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g' p f (by rw [hp', hp0])
        (fun hb => by rw [hp0] at hb; cases hb))⟩
  have hrp_eq : ∀ r < 48, newRootPhysAt gid0 r st' = newRootPhysAt gid0 r st := fun r hr =>
    (hfalse_eq _ GroupDesc.physBytes (hnr' r hr) (hnr0 r hr)).2
  have hrc_eq : ∀ r < 48, newRootCountAt gid0 r st' = newRootCountAt gid0 r st := fun r hr =>
    (hfalse_eq _ GroupDesc.physBytes (hnr' r hr) (hnr0 r hr)).1
  have hru_eq : ∀ r < 48, newRootUserAt gid0 r st' = newRootUserAt gid0 r st := fun r hr =>
    (hfalse_eq _ groupUserSlots (hnr' r hr) (hnr0 r hr)).2
  have h63_eq : mmap63NewCount gid0 st' = mmap63NewCount gid0 st := by
    unfold mmap63NewCount; rw [hst'_grps]; exact set_filter_len_eq st.groups hgPos g' _ rfl
  have hcaps' : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st' := by
    refine ⟨h63_eq ▸ hcaps0.1, fun r hr => (hru_eq r hr) ▸ hcaps0.2.1 r hr,
      fun c hc t ht => ?_, fun t ht => ?_, ?_, ?_,
      fun r hr ho => by rw [hrp_eq r hr, hrc_eq r hr]; exact hcaps0.2.2.2.2.2.2.1 r hr ho,
      fun r hr => ?_⟩
    · obtain ⟨h1, h2⟩ := hfalse_eq (isNewLeafAt gid0 tagOf c t) groupUserSlots
        (by unfold isNewLeafAt; dsimp only [g', mremapResizeGroup]; simp [Nat.ne_of_gt hnp_pos])
        (by unfold isNewLeafAt; simp [Nat.ne_of_gt hg0_mp_pos])
      unfold newLeafUserAt newLeafCountAt; rw [h2, h1]; exact hcaps0.2.2.1 c hc t ht
    · obtain ⟨h1, h2⟩ := hfalse_eq (isNewNested15At gid0 tagOf t) groupUserSlots
        (by unfold isNewNested15At; dsimp only [g', mremapResizeGroup]; simp [Nat.ne_of_gt hnp_pos])
        (by unfold isNewNested15At; simp [Nat.ne_of_gt hg0_mp_pos])
      unfold newNested15UserAt newNested15CountAt; rw [h2, h1]; exact hcaps0.2.2.2.1 t ht
    · obtain ⟨_, h2⟩ := hfalse_eq (isNewNested19 gid0) groupUserSlots
        (by unfold isNewNested19; dsimp only [g', mremapResizeGroup]; simp [Nat.ne_of_gt hnp_pos])
        (by unfold isNewNested19; simp [Nat.ne_of_gt hg0_mp_pos])
      unfold newNested19User; rw [h2]; exact hcaps0.2.2.2.2.1
    · obtain ⟨h1, _⟩ := hfalse_eq (isNewNested19 gid0) groupUserSlots
        (by unfold isNewNested19; dsimp only [g', mremapResizeGroup]; simp [Nat.ne_of_gt hnp_pos])
        (by unfold isNewNested19; simp [Nat.ne_of_gt hg0_mp_pos])
      unfold newNested19Count; rw [h1]; exact hcaps0.2.2.2.2.2.1
    · have hr48 : r < 48 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      rw [hrp_eq r hr48]; exact hcaps0.2.2.2.2.2.2.2 r hr
  have hmp_eq : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by
    unfold newMedPhysSum; rw [hrp_eq 15 (by omega), hrp_eq 19 (by omega), hrp_eq 23 (by omega)]
  have hop_s_eq : newOtherPhysSum gid0 st' = newOtherPhysSum gid0 st :=
    sumBelow_congr 48 fun r hr => by split <;> simp [hrp_eq r hr]
  have hmc_s_eq : newMedCountSum gid0 st' = newMedCountSum gid0 st := by
    unfold newMedCountSum; rw [hrc_eq 15 (by omega), hrc_eq 19 (by omega), hrc_eq 23 (by omega)]
  have hoc_eq : newOtherCountSum gid0 st' = newOtherCountSum gid0 st :=
    sumBelow_congr 48 fun r hr => by split <;> simp [hrc_eq r hr]
  refine ⟨hmeta.2.1 ▸ hgid0, hmeta.1 ▸ hma0, hold',
    by rw [hmeta.2.2.2, hmeta.2.2.1, hmeta.1]; exact hmb0,
    hop', hwf', tagOf, ru, cuL, cu15, cu19, m63Paid, htwf', hcaps',
    by rw [hmeta.1]; exact hmc0,
    by rw [hmp_eq, hop_s_eq, hmeta.1]; exact hp0,
    by rw [hmc_s_eq, hoc_eq, hmeta.1]; exact hs0⟩

theorem deserPoolPred_mremap_bfloor (gid0 ma0 m0 bPhys bSlots remPhys remSlots6400 oldReq pa sa : Nat) :
    ReallocMremapStepAt .gib2 (DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400)
      (DeserPoolBPred gid0 ma0 m0 bPhys bSlots remPhys remSlots6400) oldReq pa sa := by
  intro st pe se allocId newReq gPos off hgPos hidx0 newBase newPages hinv hcap hP
    hsl hsc63 hmp_le hnp hold hge hmax hpc hsc_c hmin hmod hlim
  exact ⟨deserPoolPredCore_mremapResize_pres hgPos newBase newPages hinv hsc63 hmp_le hP.1,
    gib2IfacePred_mremap oldReq pa sa st pe se allocId newReq gPos off hgPos hidx0 newBase newPages
      hinv hcap hP.2 hsl hsc63 hmp_le hnp hold hge hmax hpc hsc_c hmin hmod hlim⟩

theorem deserPoolPred_mremap_floor (gid0 ma0 m0 remPhys remSlots6400 oldReq pa sa : Nat) :
    ReallocMremapStepAt .gib2 (DeserPoolPred gid0 ma0 m0 remPhys remSlots6400)
      (DeserPoolPred gid0 ma0 m0 remPhys remSlots6400) oldReq pa sa :=
  deserPoolPred_mremap_bfloor gid0 ma0 m0 0 0 remPhys remSlots6400 oldReq pa sa

@[expose] def DeserReallocPre (gid0 ma0 m0 totPhys totSlots6400 pa0 sa0 : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    pa = pa0 ∧ sa = sa0 ∧ DeserPoolPred gid0 ma0 m0 totPhys totSlots6400 st 0 (pa + pe) 0 (sa + se)

@[expose] def DeserReallocPost (gid0 ma0 m0 totPhys' totSlots6400' : Nat) : HeapStatePred :=
  fun st pa pe sa se => DeserPoolPred gid0 ma0 m0 totPhys' totSlots6400' st 0 (pa + pe) 0 (sa + se)

theorem deserReallocPost_shiftMono (gid0 ma0 m0 totPhys' totSlots6400' : Nat) :
    (DeserReallocPost gid0 ma0 m0 totPhys' totSlots6400').ShiftMono := by
  refine HeapStatePred.ShiftMono.mk ?_
  intro st pa1 pa2 pe1 sa1 sa2 se1 hpa hsa hQ
  unfold DeserReallocPost at hQ ⊢
  exact deserPoolPred_mono (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) hQ

theorem deserPoolPred_inplace_req (gid0 ma0 m0 totPhys totPhys' totSlots6400 totSlots6400' : Nat)
    (ptr : BitVec 64) (oldReq newReq : Nat)
    (hrp : totPhys' ≤ totPhys) (hrs : totSlots6400' ≤ totSlots6400) :
    ReallocInplaceReqStepAt .gib2
      (DeserReallocPre gid0 ma0 m0 totPhys totSlots6400 (reallocPhysCost newReq) (reallocSlotsCost newReq))
      (DeserReallocPost gid0 ma0 m0 totPhys' totSlots6400')
      ptr oldReq newReq (reallocPhysCost newReq) (reallocSlotsCost newReq) := by
  intro st pe se allocId _ gPos idx off hgPos hidx hinv hcap ⟨_, _, hP⟩ _ _ _ _ hsl hsc hold_le hstr h131 hpc hsc_c
  have href : freePhysRefund oldReq = 0 := by
    unfold freePhysRefund MMAP_THRESHOLD; simp [show oldReq < 131052 by omega]
  have h1 := deserPoolPredCore_inPlaceResize_pres (newReq := newReq) hgPos hidx hsl hP.1
  have hg : Gib2IfacePred st (reallocPhysCost newReq) pe (reallocSlotsCost newReq) se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hg' := gib2IfacePred_inplace oldReq (reallocPhysCost newReq) (reallocSlotsCost newReq)
    st pe se allocId newReq gPos idx off hgPos hidx hinv hcap hg hsl hsc hold_le hstr h131 hpc hsc_c
  unfold DeserReallocPost; rw [href]
  refine ⟨deserPoolPredCore_mono hrp hrs (by omega) (by omega) h1, ?_⟩
  rw [href] at hg'; unfold Gib2IfacePred at hg' ⊢; omega

theorem deserPoolPred_mremap_req (gid0 ma0 m0 totPhys totSlots6400 : Nat)
    (ptr : BitVec 64) (oldReq newReq : Nat)
    (hrp : poolAllocPhys newReq ≤ totPhys)
    (hrs : poolAllocSlots6400 newReq ≤ totSlots6400) :
    ReallocMremapReqStepAt .gib2
      (DeserReallocPre gid0 ma0 m0 totPhys totSlots6400 (reallocPhysCost newReq) (reallocSlotsCost newReq))
      (DeserReallocPost gid0 ma0 m0 (totPhys - poolAllocPhys newReq) (totSlots6400 - poolAllocSlots6400 newReq))
      ptr oldReq newReq (reallocPhysCost newReq) (reallocSlotsCost newReq) := by
  intro st pe se allocId _ gPos off hgPos hidx0 newBase newPages hinv hcap ⟨_, _, hP⟩
    _ _ _ _ hsl hsc63 hmp_le hnp_bytes hold_le hge_mmap hmax _ hpc hsc_c hmin hmod hlim
  have hoff : off ≤ 255 :=
    (reallocSlotFacts_of_userAlloc ((mallocngStateInv_group_props hinv).1 _ (List.getElem_mem hgPos))
      hidx0 hsl).off_ok.1 hsc63
  have hnp_le : newPages * 4096 ≤ newReq + 8195 := by
    rw [hnp_bytes]; unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hpa0_ge : newReq + 16404 ≤ reallocPhysCost newReq := by
    unfold reallocPhysCost mallocPhysCost
    simp only [Nat.not_lt.mpr hge_mmap, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]; omega
  have hpool_ge : newPages * 4096 ≤ poolAllocPhys newReq := by
    unfold MMAP_THRESHOLD at hge_mmap; unfold poolAllocPhys
    simp only [show newReq ≠ 0 by omega, show ¬ newReq ≤ 126 by omega, ↓reduceIte]; omega
  have h1 := deserPoolPredCore_mremapResize_pres (allocId := allocId) (newReq := newReq) (off := off)
    hgPos newBase newPages hinv hsc63 hmp_le hP.1
  have hg : Gib2IfacePred st (reallocPhysCost newReq) pe (reallocSlotsCost newReq) se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hg' := gib2IfacePred_mremap oldReq (reallocPhysCost newReq) (reallocSlotsCost newReq)
    st pe se allocId newReq gPos off hgPos hidx0 newBase newPages hinv hcap hg hsl hsc63 hmp_le
    hnp_bytes hold_le hge_mmap hmax hpc hsc_c hmin hmod hlim
  obtain ⟨hgid, hma, hm0, hmb, hop, hwf, tagOf, ru, cuL, cu15, cu19, m63, htwf, hcaps, hmc, hp, hs⟩ := h1
  unfold DeserReallocPost
  have hvma_delta : AtomSep.vmaTokenSlotCost .gib2 (newPages * 4096) -
      AtomSep.vmaTokenSlotCost .gib2 ((st.groups[gPos]'hgPos).mapPages * 4096) = 0 := rfl
  rw [hvma_delta, Nat.sub_zero]
  refine ⟨⟨hgid, hma, hm0, hmb, hop, hwf, tagOf, ru, cuL, cu15, cu19, m63, htwf, hcaps, hmc,
    by omega, by omega⟩, ?_⟩
  unfold Gib2IfacePred at hg' ⊢; omega

end LibsignalBinary.Proofs.Protocol.PoolAlloc5d
