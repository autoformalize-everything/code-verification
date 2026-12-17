/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b2
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d2

/-!
# Tight `DeserPoolPred` Cost Functions & Pure Step Obligations (`Spqr.PoolAlloc3a1`)

Part of [LibsignalBinary](../../../README.md).

Defines `tightPoolPhys` and `tightPoolSlots6400` and proves `0-sorry` pure `DeserPoolPred`
step obligations across slotted (`SlottedOpenStepAt .gib2`), `MMAP_SC` (`Mmap63OpenStepAt .gib2`),
and `mremap` (`ReallocMremapReqStepAt .gib2`) allocations.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3a1

open VerifiedLibraries.Mallocng (
  Gib2IfacePred SlottedSizeClassChoice SlottedOpenStepAt Mmap63OpenStepAt ReallocMremapReqStepAt
  inv_groupId_nodup mallocngStateInv_group_props
)
open VerifiedLibraries.Mallocng.Pure (
  MallocngState GroupDesc MallocngStateInv
  MMAP_THRESHOLD MMAP_SC
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
  ctz32Pure heapPhysUsed mappedGroupCount heapSlotsUsed commitUserAllocState
  mmapAllocPageBytes reallocSlotFacts_of_userAlloc
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (
  freeMetaSupply gib2IfacePred_slotted gib2IfacePred_mmap gib2IfacePred_mremap
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (zeroMaskNoFree_of_inv filter_map_set_eq_cond)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (
  isMedSc isMedSc_iff isNewRootAt newRootPhysAt
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (
  DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64 poolAllocPhys
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (
  poolAllocSlots6400 rootPaidPhys rootPaidS6400
  slottedChoice_stride_le_of_ge127 leafPaid_bounds_fin sumBelow_congr
  isNewLeafAt isNewNested15At isNewNested19 newRootCountAt newRootUserAt
  newLeafUserAt newLeafCountAt newNested15UserAt newNested15CountAt newNested19User newNested19Count
  newOtherPhysSum newOtherCountSum newMedPhysSum newMedCountSum mmap63NewCount
  NewGroupWf OldParentClosed SlotTagWf maxNewGroups DeserCapsOk
  capsPaidPhys capsPaidS6400 DeserPoolPredCore DeserPoolPred deserPoolPredCore_pe_se_floor
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (
  SlotChildSound NewSlotNewChild mem_eq_of_gid
  inv_to_slotChildSound slotChildSound_pullback_commit newGroups_le_maxNewGroups
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b2 (oldParentClosed_of_newSlotNewChild)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b3 (filter_singleton)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (
  DeserReallocPre DeserReallocPost deserPoolPredCore_mremapResize_pres
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d1 (allocSlotStepTrace_deser_step)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d2 (
  BumpDelta bump_le_poolAlloc commitUserAlloc_deser_bump
)

/-- Tight physical-byte cost on `DeserHeap0` (`≤ 2 * req + 4160` for slotted, `≤ req + 8240` for
`MMAP_SC` and `mremap`). -/
@[expose] def tightPoolPhys (req : Nat) : Nat :=
  if req = 0 then 0
  else if req ≤ 126 then 384
  else if req < MMAP_THRESHOLD then 2 * req + 4160
  else req + 8240

/-- Tight `1/6400`-slot cost on `DeserHeap0` (`≤ 12928` ≈ `2.02` VMA slots across all `1 ≤ req`). -/
@[expose] def tightPoolSlots6400 (req : Nat) : Nat :=
  if req = 0 then 0
  else if req ≤ 126 then poolAllocSlots6400 req
  else 12928

theorem tightPoolPhys_mono_slotted {a b : Nat} (hab : a ≤ b) (hb : b < MMAP_THRESHOLD) :
    tightPoolPhys a ≤ tightPoolPhys b := by
  unfold tightPoolPhys MMAP_THRESHOLD at *; repeat (first | split | omega)

theorem tightPoolPhys_le_of_le524288 {r : Nat} (hr : r ≤ 524288) :
    tightPoolPhys r ≤ 532528 := by
  unfold tightPoolPhys MMAP_THRESHOLD; repeat (first | split | omega)

theorem tightPoolSlots6400_le_12928 (req : Nat) : tightPoolSlots6400 req ≤ 12928 := by
  unfold tightPoolSlots6400 poolAllocSlots6400; repeat (first | split | omega)

theorem mallocCost_le_floor_add_tight {r : Nat} (hr1 : 1 ≤ r) :
    mallocPhysCost r ≤ 9500000 + tightPoolPhys r ∧ mallocSlotsCost r ≤ 32 := by
  by_cases hlt : r < MMAP_THRESHOLD
  · have hmp : mallocPhysCost r ≤ 1081344 := by
      unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
    have hms : mallocSlotsCost r = 32 := by unfold mallocSlotsCost; simp [hlt]
    exact ⟨by omega, by omega⟩
  · have hge : MMAP_THRESHOLD ≤ r := Nat.le_of_not_lt hlt
    have hmp : mallocPhysCost r ≤ r + 20500 := by
      unfold mallocPhysCost
      simp only [hlt, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]; omega
    have hms : mallocSlotsCost r = 12 := by unfold mallocSlotsCost; simp [hlt]
    have htp : tightPoolPhys r = r + 8240 := by
      unfold MMAP_THRESHOLD at hge; unfold tightPoolPhys
      simp [show r ≠ 0 by omega, show ¬ r ≤ 126 by omega, hlt]
    exact ⟨by omega, by omega⟩

theorem bump_le_tightPool {req sc dP dS : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD) (hsc48 : sc < 48)
    (hch : SlottedSizeClassChoice req sc) (hb : BumpDelta sc dP dS) :
    dP ≤ tightPoolPhys req ∧ dS ≤ tightPoolSlots6400 req := by
  by_cases h126 : req ≤ 126
  · obtain ⟨hp, hs⟩ := bump_le_poolAlloc h1 hlt hsc48 hch hb
    have hp_eq : tightPoolPhys req = poolAllocPhys req := by
      unfold tightPoolPhys poolAllocPhys; simp [show req ≠ 0 by omega, h126]
    have hs_eq : tightPoolSlots6400 req = poolAllocSlots6400 req := by
      unfold tightPoolSlots6400; simp [show req ≠ 0 by omega, h126]
    exact ⟨hp_eq ▸ hp, hs_eq ▸ hs⟩
  · have h127 : 127 ≤ req := by omega
    obtain ⟨_, hstr_le⟩ := slottedChoice_stride_le_of_ge127 h127 hlt hch
    have hp_eq : tightPoolPhys req = 2 * req + 4160 := by
      unfold tightPoolPhys; simp [show req ≠ 0 by omega, h126, hlt]
    have hs_eq : tightPoolSlots6400 req = 12928 := by
      unfold tightPoolSlots6400; simp [show req ≠ 0 by omega, h126]
    rw [hp_eq, hs_eq]
    rcases hb with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨t, ht7, hsc20, _, _, hk_pos, rfl, rfl⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · by_cases hle9 : sc ≤ 9
      · rcases (by omega : sc = 7 ∨ sc = 8 ∨ sc = 9) with rfl | rfl | rfl
        · have : rootPaidPhys 7 = 135 ∧ rootPaidS6400 7 = 418 := by decide
          omega
        · have : rootPaidPhys 8 = 149 ∧ rootPaidS6400 8 = 463 := by decide
          omega
        · have : rootPaidPhys 9 = 173 ∧ rootPaidS6400 9 = 540 := by decide
          omega
      · by_cases hm : isMedSc sc = true
        · rcases (isMedSc_iff sc).mp hm with rfl | rfl | rfl
          · have : rootPaidPhys 15 = 594 ∧ rootPaidS6400 15 = 1854 := by decide
            omega
          · have : rootPaidPhys 19 = 1188 ∧ rootPaidS6400 19 = 3708 := by decide
            omega
          · have : rootPaidPhys 23 = 2376 ∧ rootPaidS6400 23 = 7416 := by decide
            omega
        · unfold rootPaidPhys rootPaidS6400
          simp only [show ¬ sc < 7 by omega, show sc ≠ 7 by omega, show sc ≠ 8 by omega,
            show sc ≠ 9 by omega, hm, Bool.false_eq_true, hsc48, ↓reduceIte]
          omega
    · omega
    · omega
    · obtain ⟨_, _, hbP, hbS, _⟩ := leafPaid_bounds_fin ⟨sc, hsc20⟩ ⟨t, ht7⟩ hk_pos
      exact ⟨hbP.trans (by omega), hbS.trans (by decide)⟩

theorem deserPoolPred_alloc_tight_slotted {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st st'' : MallocngState} {pe se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hp_rem : tightPoolPhys req ≤ remPhys) (hs_rem : tightPoolSlots6400 req ≤ remSlots6400)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st 0 pe 0 se)
    (hstep : SlottedOpenStepAt .gib2 false req pe se st st'' physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 (remPhys - tightPoolPhys req) (remSlots6400 - tightPoolSlots6400 req)
      st'' 0 physRem 0 slotsRem := by
  have hstep' : SlottedOpenStepAt .gib2 false req (0 + pe) (0 + se) st st'' physRem slotsRem := by
    simpa only [Nat.zero_add] using hstep
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0,
    tagOf0, ru, cuL, cu15, cu19, m63Paid, htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP.1
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ :=
    hstep'
  have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨_, _, _, hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, hdr3, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  obtain ⟨_, him0, hnc0⟩ := inv_to_slotChildSound hinv hop0
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hsnd'' : SlotChildSound st'' := by
    have hnd'' := inv_groupId_nodup hinv''
    have hgw'' := (mallocngStateInv_group_props hinv'').1
    refine ⟨hnd'', fun pg hpg k hk cgid r o heq => ?_,
      fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => ?_⟩
    · have hsl := (hgw'' pg hpg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
      dsimp only at hsl; rw [heq] at hsl
      obtain ⟨cg, hcg, hid, hsc, hmp, _, _⟩ := hsl.2.2.2.2; exact ⟨cg, hcg, hid, hsc, hmp⟩
    · have s1 := (hgw'' p1 hp1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k1 hk1
      have s2 := (hgw'' p2 hp2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k2 hk2
      dsimp only at s1 s2; rw [e1] at s1; rw [e2] at s2
      obtain ⟨c1, hc1, id1, _, _, ps1, _⟩ := s1.2.2.2.2
      obtain ⟨c2, hc2, id2, _, _, ps2, _⟩ := s2.2.2.2.2
      have heq_c := mem_eq_of_gid hnd'' hc1 hc2 (id1.trans id2.symm)
      subst heq_c; rw [ps1] at ps2; injection ps2 with hpair; injection hpair with hp_eq hk_eq
      exact ⟨hp_eq, hk_eq⟩
  have hsnd_c : SlotChildSound (commitUserAllocState st' gPos g') := by
    dsimp only [g', g]; rwa [← hst'']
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
  have hgid_le : st.nextGroupId ≤ st'.nextGroupId := hextra.2.2.2.2.1
  obtain ⟨hma1, hold1, hmb1, hwf1, hnc1, ⟨tagOf1, htwf1, hcaps1⟩, hmc1, hpb_eq, hmc_eq⟩ :=
    allocSlotStepTrace_deser_step gid0 ma0 m0 hsc48 htr (zeroMaskNoFree_of_inv hinv)
      hma0 hm0 hmb0 hwf0 hnc0 him0 htwf0 hcaps0 hmc0 hsnd1 hnew_gid
  obtain ⟨hwf'', hnc'', htwf'', ru', cuL', cu15', cu19', dP, dS, hcaps'', hmc'', hcP, hcS, hbd⟩ :=
    commitUserAlloc_deser_bump (off := off) (req := req) hgPos hidx hsl_free hg_sc hsc48
      hwf1 hnc1 htwf1 hcaps1 hmc1
  rw [← hst''] at hwf'' hnc'' htwf'' hcaps'' hmc''
  obtain ⟨hdP_le, hdS_le⟩ := bump_le_tightPool h1 hlt hsc48 hch hbd
  have hop'' : OldParentClosed gid0 st'' := oldParentClosed_of_newSlotNewChild hinv'' hnc''
  have hold'' : (st''.groups.filter (fun x => decide (x.groupId < gid0))).length ≤ m0 := by
    rw [hst'']; dsimp only [commitUserAllocState]
    have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
      (fun x => decide (x.groupId < gid0)) (fun _ => ()) rfl (fun _ => rfl))
    simp only [List.length_map] at hs; rw [hs]; exact hold1
  have hmp'' : newMedPhysSum gid0 st'' = newMedPhysSum gid0 st' := by
    have hrp : ∀ r, newRootPhysAt gid0 r st'' = newRootPhysAt gid0 r st' := fun r => by
      unfold newRootPhysAt; rw [hst'']; dsimp only [commitUserAllocState]
      exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g'
        (isNewRootAt gid0 r) GroupDesc.physBytes rfl (fun _ => rfl))
    unfold newMedPhysSum; rw [hrp 15, hrp 19, hrp 23]
  have hop_sum'' : newOtherPhysSum gid0 st'' = newOtherPhysSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by
      split
      · unfold newRootPhysAt; rw [hst'']; dsimp only [commitUserAllocState]
        exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g'
          (isNewRootAt gid0 r) GroupDesc.physBytes rfl (fun _ => rfl))
      · rfl
  have hmcs'' : newMedCountSum gid0 st'' = newMedCountSum gid0 st' := by
    have hrc : ∀ r, newRootCountAt gid0 r st'' = newRootCountAt gid0 r st' := fun r => by
      unfold newRootCountAt; rw [hst'']; dsimp only [commitUserAllocState]
      have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
        (isNewRootAt gid0 r) (fun _ => ()) rfl (fun _ => rfl))
      simp only [List.length_map] at hs; exact hs
    unfold newMedCountSum; rw [hrc 15, hrc 19, hrc 23]
  have hocs'' : newOtherCountSum gid0 st'' = newOtherCountSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by
      split
      · unfold newRootCountAt; rw [hst'']; dsimp only [commitUserAllocState]
        have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
          (isNewRootAt gid0 r) (fun _ => ()) rfl (fun _ => rfl))
        simp only [List.length_map] at hs; exact hs
      · rfl
  have hmeta'' : st''.metaAreas = st'.metaAreas ∧ st''.groups.length = st'.groups.length ∧
      freeMetaSupply st'' = freeMetaSupply st' ∧ st''.nextGroupId = st'.nextGroupId := by
    rw [hst'']; dsimp only [commitUserAllocState]; exact ⟨rfl, List.length_set, rfl, rfl⟩
  unfold heapPhysUsed at hphys_tr; unfold heapSlotsUsed at hslots_tr
  have hp_fin : DESER_WARMUP_PHYS + (remPhys - tightPoolPhys req) +
      capsPaidPhys ru' cuL' cu15' cu19' m63Paid ≤
      physRem + newMedPhysSum gid0 st'' + newOtherPhysSum gid0 st'' +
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
    generalize tightPoolPhys req = TPP at hp_rem hdP_le ⊢
    clear * - hp_rem hdP_le hma0 hma1 hp0 hpb_eq hphys_tr
    omega
  have hs_fin : 100 * DESER_WARMUP_SLOTS64 + (remSlots6400 - tightPoolSlots6400 req) +
      capsPaidS6400 ru' cuL' cu15' cu19' m63Paid ≤
      6400 * slotsRem + 12800 * newMedCountSum gid0 st'' +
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
    generalize tightPoolSlots6400 req = TPS at hs_rem hdS_le ⊢
    clear * - hs_rem hdS_le hma0 hma1 hs0 hmc_eq hslots_tr
    omega
  have hpe := (deserPoolPredCore_pe_se_floor hP.1).1
  have hmc : mallocPhysCost req ≤ 1081344 := by
    unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  have hgib : Gib2IfacePred st (mallocPhysCost req) (pe - mallocPhysCost req) 0 se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hgib' := gib2IfacePred_slotted h1 hlt (Nat.le_refl _) hgib
    (by simpa [show mallocPhysCost req + (pe - mallocPhysCost req) = pe by omega] using hstep)
  exact ⟨⟨by omega, by rw [hmeta''.1]; exact hma1, hold'',
    by rw [hmeta''.1, hmeta''.2.1, hmeta''.2.2.1]; exact hmb1,
    hop'', hwf'', tagOf1, ru', cuL', cu15', cu19', m63Paid, htwf'', hcaps'', hmc'', hp_fin, hs_fin⟩,
    by simpa [Gib2IfacePred] using hgib'⟩

theorem deserPoolPred_alloc_tight_mmap {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st st' : MallocngState} {newG : GroupDesc} {pe se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req)
    (hp_rem : tightPoolPhys req ≤ remPhys) (hs_rem : tightPoolSlots6400 req ≤ remSlots6400)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st 0 pe 0 se)
    (hstep : Mmap63OpenStepAt .gib2 false req pe se st st' newG physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 (remPhys - tightPoolPhys req) (remSlots6400 - tightPoolSlots6400 req)
      st' 0 physRem 0 slotsRem := by
  have hstep' : Mmap63OpenStepAt .gib2 false req (0 + pe) (0 + se) st st' newG physRem slotsRem := by
    simpa only [Nat.zero_add] using hstep
  have hbudP : Arm64.pageAlignUp (req + 20) + 41 ≤ tightPoolPhys req := by
    have ha : Arm64.pageAlignUp (req + 20) = (req + 20 + 4095) / 4096 * 4096 := rfl
    have hge' : 131052 ≤ req := hge
    unfold tightPoolPhys MMAP_THRESHOLD
    simp only [show req ≠ 0 by omega, show ¬ req ≤ 126 by omega, show ¬ req < 131052 by omega,
      ↓reduceIte, ha]
    omega
  have hbudS : 12928 ≤ tightPoolSlots6400 req := by
    have hge' : 131052 ≤ req := hge
    unfold tightPoolSlots6400
    simp [show req ≠ 0 by omega, show ¬ req ≤ 126 by omega]
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0,
    tagOf, ru, cuL, cu15, cu19, m63Paid, htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP.1
  obtain ⟨_, off, hng_slots⟩ := VerifiedLibraries.Mallocng.Mmap63OpenStepAt.nextAllocId_eq hstep'
  obtain ⟨hinv', _, _, _, hng_gid, _, hsc63, _, _, _, _, hgrps', _, _, hout⟩ := hstep'
  have hng_mp_pos : 0 < newG.mapPages := by
    have hg_wf := (mallocngStateInv_group_props hinv').1 newG
      (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    exact (hg_wf.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  obtain ⟨_, _, hnc0⟩ := inv_to_slotChildSound hinv hop0
  have hng_ge : gid0 ≤ newG.groupId := by omega
  have hold' : (st'.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 := by
    rw [hgrps', List.filter_append, filter_singleton, List.length_append]
    simp [show ¬ newG.groupId < gid0 by omega, hm0]
  have hnc' : NewSlotNewChild gid0 st' := by
    intro pg hpg hge' k hk cgid r o heq
    rw [hgrps', List.mem_append] at hpg
    rcases hpg with h0 | hn
    · exact hnc0 pg h0 hge' k hk cgid r o heq
    · simp only [List.mem_singleton] at hn; subst pg
      have hm := heq ▸ List.getElem_mem hk; rw [hng_slots, List.mem_singleton] at hm; nomatch hm
  have hop' : OldParentClosed gid0 st' := oldParentClosed_of_newSlotNewChild hinv' hnc'
  have hwf' : NewGroupWf gid0 st' := by
    refine ⟨fun g hg => ?_, fun g hg hge' h48 => ?_⟩
    · rw [hgrps', List.mem_append] at hg
      rcases hg with h0 | hn
      · exact hwf0.1 g h0
      · simp only [List.mem_singleton] at hn; subst g; exact Or.inr hsc63
    · rw [hgrps', List.mem_append] at hg
      rcases hg with h0 | hn
      · exact hwf0.2 g h0 hge' h48
      · simp only [List.mem_singleton] at hn; subst g; rw [hsc63] at h48; unfold MMAP_SC at h48; omega
  have htwf' : SlotTagWf gid0 tagOf st' := by
    refine ⟨fun g hg hge' hmp0 => ?_, fun pg hpg hge' cgid preq0 off0 hm => ?_⟩
    · rw [hgrps', List.mem_append] at hg
      rcases hg with h0 | hn
      · exact htwf0.1 g h0 hge' hmp0
      · simp only [List.mem_singleton] at hn; subst g; exact absurd hmp0 (Nat.ne_of_gt hng_mp_pos)
    · rw [hgrps', List.mem_append] at hpg
      rcases hpg with h0 | hn
      · exact htwf0.2 pg h0 hge' cgid preq0 off0 hm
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
  have hlu' : ∀ c t, newLeafUserAt gid0 tagOf c t st' = newLeafUserAt gid0 tagOf c t st ∧
      newLeafCountAt gid0 tagOf c t st' = newLeafCountAt gid0 tagOf c t st := fun c t => by
    have hf : isNewLeafAt gid0 tagOf c t newG = false := by
      unfold isNewLeafAt; simp [Nat.ne_of_gt hng_mp_pos]
    unfold newLeafUserAt newLeafCountAt; rw [hgrps', List.filter_append, filter_singleton, hf]; simp
  have h15' : ∀ t, newNested15UserAt gid0 tagOf t st' = newNested15UserAt gid0 tagOf t st ∧
      newNested15CountAt gid0 tagOf t st' = newNested15CountAt gid0 tagOf t st := fun t => by
    have hf : isNewNested15At gid0 tagOf t newG = false := by
      unfold isNewNested15At; simp [Nat.ne_of_gt hng_mp_pos]
    unfold newNested15UserAt newNested15CountAt; rw [hgrps', List.filter_append, filter_singleton, hf]; simp
  have h19' : newNested19User gid0 st' = newNested19User gid0 st ∧
      newNested19Count gid0 st' = newNested19Count gid0 st := by
    have hf : isNewNested19 gid0 newG = false := by
      unfold isNewNested19; simp [Nat.ne_of_gt hng_mp_pos]
    unfold newNested19User newNested19Count; rw [hgrps', List.filter_append, filter_singleton, hf]; simp
  have hcaps' : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 (m63Paid + 1) st' := by
    refine ⟨by rw [h63']; have := hcaps0.1; omega, fun r hr => hru' r hr ▸ hcaps0.2.1 r hr,
      fun c hc t ht => by rw [(hlu' c t).1, (hlu' c t).2]; exact hcaps0.2.2.1 c hc t ht,
      fun t ht => by rw [(h15' t).1, (h15' t).2]; exact hcaps0.2.2.2.1 t ht,
      h19'.1 ▸ hcaps0.2.2.2.2.1, h19'.2 ▸ hcaps0.2.2.2.2.2.1,
      fun r hr ho => by rw [hrp' r hr, hrc' r hr]; exact hcaps0.2.2.2.2.2.2.1 r hr ho,
      fun r hr => ?_⟩
    have hr48 : r < 48 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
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
  have hpe := (deserPoolPredCore_pe_se_floor hP.1).1
  have hm_phys : mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  have hgib : Gib2IfacePred st (mallocPhysCost req) (pe - mallocPhysCost req) 0 se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hgib' := gib2IfacePred_mmap hge (Nat.le_refl _) hgib
    (by simpa [show mallocPhysCost req + (pe - mallocPhysCost req) = pe by omega] using hstep)
  have hgib_fin : Gib2IfacePred st' 0 physRem 0 slotsRem := by simpa [Gib2IfacePred] using hgib'
  unfold freeMetaSupply at hmb0
  rcases hout with ⟨_, hma_eq, _, _, _⟩ | ⟨_, hf0, ha0, hma_inc, hf', ha', _, _, _, _⟩
  · refine ⟨⟨by omega, by omega, hold', ?_, hop', hwf',
      tagOf, ru, cuL, cu15, cu19, m63Paid + 1, htwf', hcaps', ?_, ?_, ?_⟩, hgib_fin⟩
    · unfold freeMetaSupply; omega
    · rw [hma_eq, ← hng_mono]; omega
    · rw [hcP, hmp_sum, hop_sum, hma_eq]; omega
    · rw [hcS, hmcs_sum, hocs_sum, hma_eq]; omega
  · rw [hf0, ha0] at hmb0
    simp only [List.length_nil] at hmb0
    refine ⟨⟨by omega, by omega, hold', ?_, hop', hwf',
      tagOf, ru, cuL, cu15, cu19, m63Paid + 1, htwf', hcaps', ?_, ?_, ?_⟩, hgib_fin⟩
    · unfold freeMetaSupply; rw [hlen', hf', ha', hma_inc]; simp only [List.length_nil]; omega
    · rw [hma_inc, ← hng_mono]
      have hsub : (st.metaAreas.length + 1 - ma0) - 1 = st.metaAreas.length - ma0 := by omega
      rw [hsub]
      generalize maxNewGroups ru cuL cu15 cu19 m63Paid = M at hgrp_b ⊢; omega
    · rw [hcP, hmp_sum, hop_sum, hma_inc]; omega
    · rw [hcS, hmcs_sum, hocs_sum, hma_inc]; omega

theorem deserPoolPred_mremap_tight_req (gid0 ma0 m0 totPhys totSlots6400 : Nat)
    (ptr : BitVec 64) (oldReq newReq : Nat)
    (hrp : tightPoolPhys newReq ≤ totPhys)
    (hrs : tightPoolSlots6400 newReq ≤ totSlots6400) :
    ReallocMremapReqStepAt .gib2
      (DeserReallocPre gid0 ma0 m0 totPhys totSlots6400 (reallocPhysCost newReq) (reallocSlotsCost newReq))
      (DeserReallocPost gid0 ma0 m0 (totPhys - tightPoolPhys newReq) (totSlots6400 - tightPoolSlots6400 newReq))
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
    simp only [Nat.not_lt.mpr hge_mmap, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]
    omega
  have hpool_ge : newPages * 4096 ≤ tightPoolPhys newReq := by
    have hge' : 131052 ≤ newReq := hge_mmap
    unfold tightPoolPhys MMAP_THRESHOLD
    simp only [show newReq ≠ 0 by omega, show ¬ newReq ≤ 126 by omega,
      show ¬ newReq < 131052 by omega, ↓reduceIte]; omega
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

end LibsignalBinary.Proofs.Spqr.PoolAlloc3a1
