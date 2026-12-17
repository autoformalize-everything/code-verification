/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplMmapBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Individual-`mmap` Path (`sc = 63`, `BLK 24 .. 29 -> 20`, `MallocImplMmap`)

Verifies the individual-`mmap` allocation path of `__libc_malloc_impl`
(`MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`) on ProofLib V4:
1. Open-state `sc = 63` spatial (`mmapOpenHeapSepAt`) and pure-step (`Mmap63OpenStepAt`) specs.
2. V4 callee specs and `Arm64EnvCtx` (`__unlock`, `__mmap`, `__malloc_alloc_meta`).
3. `step_mmap63_blk29` (`BLK 29 -> 20`): `sc = 63` `meta` + `group` initialization,
   `mallocImpl_enframe_blk20_zero_single_mmap_at`, `Pure.insertMmap63Group_inv`, and
   `ghostNatMap_insert`.
4. `step_mmap63_blk24` (`BLK 24 -> 25 -> 26 -> 28 -> 29 -> 20`) and symbol-level `AbiCallOk`
   theorems `libc_malloc_impl_mmap_*`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.ErasedSteps

/-! ## 1. Open-State `sc = 63` Spatial & Step Predicates -/

/-- Granularity-parameterized open-state `Mallocng` heap components (`allocMetaStateSepAt vg`,
    including `ErrnoOwn`, plus `ghostNatMapAuth`, retired fragments, lock/replaced `.bss` words,
    and `groupSepAt vg`s). -/
@[expose] def mmapOpenHeapSepAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (physBudget slotsBudget : Nat) : SepProp :=
  allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
  ghostNatMapAuth γ st.allocTable ∗
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  sepList (groupSepAt vg) st.groups

/-- Open-state `Mallocng` heap components (`allocMetaStateSep`, including `ErrnoOwn`, plus
    `ghostNatMapAuth`, retired fragments, lock/replaced `.bss` words, and `groupSep`s). -/
@[expose] def mmapOpenHeapSep (γ : GName) (pl : LinkPlacement) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physBudget slotsBudget : Nat) : SepProp :=
  allocMetaStateSep pl st physBudget slotsBudget ∗
  ghostNatMapAuth γ st.allocTable ∗
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  sepList groupSep st.groups

@[simp] theorem mmapOpenHeapSepAt_gib64 : mmapOpenHeapSepAt .gib64 = mmapOpenHeapSep := by
  funext γ pl st retiredIds pb sb
  unfold mmapOpenHeapSepAt mmapOpenHeapSep
  simp [allocMetaStateSepAt_gib64, groupSepAt_gib64]

/-- Duplicate `tpidrOwn .discarded tp` out of `ErrnoOwn` inside `mmapOpenHeapSepAt`. -/
theorem mmapOpenHeapSepAt_dup_tpidr (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (physBudget slotsBudget : Nat) :
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget := by
  unfold mmapOpenHeapSepAt allocMetaStateSepAt
  refine Entails.trans (Q := ErrnoOwn ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun _ => ?_
  sep_perm

/-- Granularity-parameterized pure state-transition and exact resource-conservation relation for
    the individual-`mmap` (`sc = 63`, `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`) path of
    `__libc_malloc_impl`. -/
@[expose] def Mmap63OpenStepAt (vg : VaGranularity) (fastOnly : Bool)
    (req physBudget slotsBudget : Nat) (st st' : Pure.MallocngState)
    (newG : Pure.GroupDesc) (physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st' ∧
  4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
    physRem ≤ maxHeapPhysInit vg ∧
  (∃ (st2 : Pure.MallocngState) (m grpAddr : BitVec 64) (off : Nat),
    AllocMetaPostPure (advanceSeqState st) st2 m ∧
    let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    newG = Pure.mkMmap63Group st2_mc m grpAddr (Arm64.pageAlignUp (req + 20) / 4096) req off ∧
    st' = Pure.insertMmap63GroupState st2_mc newG) ∧
  newG.groupId = st.nextGroupId ∧
  st'.nextGroupId = st.nextGroupId + 1 ∧
  st'.nextAllocId = st.nextAllocId + 1 ∧
  newG.sc = Pure.MMAP_SC ∧
  newG.lastIdx = 0 ∧
  newG.mapPages = Arm64.pageAlignUp (req + 20) / 4096 ∧
  newG.physBytes = Arm64.pageAlignUp (req + 20) ∧
  (∃ off, newG.slots = [.userAlloc st.nextAllocId req off]) ∧
  st'.groups = st.groups ++ [newG] ∧
  st'.activeRings = st.activeRings ∧
  st'.usageByClass = st.usageByClass ∧
  (match vg with
   | .mib64 =>
     (((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         st'.metaAreas.length = st.metaAreas.length ∧
         st'.freeMetaRing.length + st'.availMetaCount + 1 =
           st.freeMetaRing.length + st.availMetaCount ∧
         physRem = physBudget - Arm64.pageAlignUp (req + 20) ∧
         slotsRem = slotsBudget - vmaTokenSlotCost .mib64 (Arm64.pageAlignUp (req + 20))) ∨
       (fastOnly = false ∧
         st.freeMetaRing = [] ∧
         st.availMetaCount = 0 ∧
         st'.metaAreas.length = st.metaAreas.length + 1 ∧
         st'.freeMetaRing = [] ∧
         st'.availMetaCount = 100 ∧
         physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
         physRem ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
         slotsBudget - (vmaTokenSlotCost .mib64 (Arm64.pageAlignUp (req + 20)) + 2) ≤ slotsRem ∧
         slotsRem ≤ slotsBudget - vmaTokenSlotCost .mib64 (Arm64.pageAlignUp (req + 20))))
   | _ =>
     (((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         st'.metaAreas.length = st.metaAreas.length ∧
         st'.freeMetaRing.length + st'.availMetaCount + 1 =
           st.freeMetaRing.length + st.availMetaCount ∧
         physRem = physBudget - Arm64.pageAlignUp (req + 20) ∧
         slotsRem = slotsBudget - 2) ∨
       (fastOnly = false ∧
         st.freeMetaRing = [] ∧
         st.availMetaCount = 0 ∧
         st'.metaAreas.length = st.metaAreas.length + 1 ∧
         st'.freeMetaRing = [] ∧
         st'.availMetaCount = 100 ∧
         physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
         physRem ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
         slotsBudget - 4 ≤ slotsRem ∧
         slotsRem ≤ slotsBudget - 2)))

theorem Mmap63OpenStepAt.slot_outcome {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
      st'.metaAreas.length = st.metaAreas.length ∧
      st'.freeMetaRing.length + st'.availMetaCount + 1 =
        st.freeMetaRing.length + st.availMetaCount ∧
      physRem = physBudget - Arm64.pageAlignUp (req + 20) ∧
      slotsRem = slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))) ∨
    (fastOnly = false ∧
      st.freeMetaRing = [] ∧
      st.availMetaCount = 0 ∧
      st'.metaAreas.length = st.metaAreas.length + 1 ∧
      st'.freeMetaRing = [] ∧
      st'.availMetaCount = 100 ∧
      physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
      physRem ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
      slotsBudget - (vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20)) + 2) ≤ slotsRem ∧
      slotsRem ≤ slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))) := by
  have hout := hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases vg <;> exact hout

/-- Pure state-transition and exact resource-conservation relation for the individual-`mmap`
    (`sc = 63`, `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`) path of `__libc_malloc_impl`. -/
@[expose] def Mmap63OpenStep (fastOnly : Bool) (req physBudget slotsBudget : Nat)
    (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat) : Prop :=
  Mmap63OpenStepAt .gib64 fastOnly req physBudget slotsBudget st st' newG physRem slotsRem

@[simp] theorem Mmap63OpenStepAt_gib64 : Mmap63OpenStepAt .gib64 = Mmap63OpenStep := rfl

theorem Mmap63OpenStepAt.nextAllocId_eq {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    st'.nextAllocId = st.nextAllocId + 1 ∧
    ∃ off, newG.slots = [.userAlloc st.nextAllocId req off] :=
  ⟨hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.1⟩

/-- `Mmap63OpenStepAt` preserves `Pure.PoolStructInv`, keeps `slottedUserAllocCount` and
    `slottedUserAllocCountAfter` unchanged, increments `mmap63UserAllocCount` by `1`, and adds
    `pageAlignUp (req + 20)` to `(groups.map physBytes).sum`. -/
theorem Mmap63OpenStepAt.poolStructInv {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hp : Pure.PoolStructInv st)
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    newG.isAllFree = false ∧
    Pure.PoolStructInv st' ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st + 1 ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) := by
  have hslot_out := Mmap63OpenStepAt.slot_outcome hstep
  obtain ⟨_, _, ⟨st2, m, grpAddr, off, ham, hnewG_eq, hst'_eq⟩,
    _, _, _, _, _, _, hpb_eq, _, _, _, _, _⟩ := hstep
  have hadv :
      let s1 := advanceSeqState st
      s1.groups = st.groups ∧ s1.activeRings = st.activeRings ∧ s1.usageByClass = st.usageByClass ∧
      s1.metaAreas = st.metaAreas ∧ s1.freeMetaRing = st.freeMetaRing ∧
      s1.availMetaCount = st.availMetaCount := by
    dsimp only [advanceSeqState]
    cases st.seq == 0xff#8 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hp1, hsl1, hmm1, hsla1⟩ :=
    Pure.PoolStructInvWithInFlight_of_aux_eq (hp.toInFlight 0)
      hadv.1 hadv.2.1 hadv.2.2.1 (congrArg List.length hadv.2.2.2.1)
      (congrArg List.length hadv.2.2.2.2.1) hadv.2.2.2.2.2
  have hst'_meta : st'.metaAreas = st2.metaAreas ∧ st'.freeMetaRing = st2.freeMetaRing ∧
      st'.availMetaCount = st2.availMetaCount := by
    rw [hst'_eq]; exact ⟨rfl, rfl, rfl⟩
  have hout2 :
      (st2.metaAreas.length = (advanceSeqState st).metaAreas.length ∧
        st2.freeMetaRing.length + st2.availMetaCount + 1 =
          (advanceSeqState st).freeMetaRing.length + (advanceSeqState st).availMetaCount) ∨
      ((advanceSeqState st).availMetaCount = 0 ∧
        st2.metaAreas.length = (advanceSeqState st).metaAreas.length + 1 ∧
        st2.freeMetaRing.length = (advanceSeqState st).freeMetaRing.length ∧
        st2.availMetaCount = 100) := by
    rcases hslot_out with ⟨_, hma, hfm, _, _⟩ | ⟨_, hring0, hav0, hma, hring', hav', _, _, _, _⟩
    · left
      rw [← hst'_meta.1, ← hst'_meta.2.1, ← hst'_meta.2.2,
        hadv.2.2.2.1, hadv.2.2.2.2.1, hadv.2.2.2.2.2]
      exact ⟨hma, hfm⟩
    · right
      rw [← hst'_meta.1, ← hst'_meta.2.1, ← hst'_meta.2.2,
        hadv.2.2.2.1, hadv.2.2.2.2.1, hadv.2.2.2.2.2]
      exact ⟨hav0, hma, by rw [hring', hring0], hav'⟩
  obtain ⟨hp2, hsl2, hmm2, hsla2⟩ := AllocMetaPostPure_poolStructInvWithInFlight hp1 ham hout2
  let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
  obtain ⟨hp2_mc, hsl2_mc, hmm2_mc, hsla2_mc⟩ :=
    Pure.PoolStructInvWithInFlight_of_aux_eq hp2 rfl rfl rfl rfl rfl rfl
      (st' := st2_mc)
  have hinv2 : Pure.MallocngStateInv st2 := ham.1
  have hinv2_mc : Pure.MallocngStateInv st2_mc := by
    have ⟨_, _, _, _, husg2, hunm2, hbnc2, _⟩ := hinv2
    exact (Pure.updateAuxCounters_inv hinv2 (Nat.mod_lt _ (by decide)) husg2 hunm2 hbnc2).1
  let mapPages := Arm64.pageAlignUp (req + 20) / 4096
  have hpg_mul : mapPages * 4096 = Arm64.pageAlignUp (req + 20) := by
    dsimp only [mapPages]
    unfold Arm64.pageAlignUp PAGE_SIZE
    omega
  have hmp_pos : 0 < mapPages := by
    have : 20 ≤ Arm64.pageAlignUp (req + 20) := by
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    omega
  obtain ⟨hnf, hp', hsl', hmm', hsla', hsum'⟩ :=
    Pure.PoolStructInv_insertMmap63Group (metaAddr := m) (groupAddr := grpAddr)
      (mapPages := mapPages) (req := req) (off := off) hinv2_mc hp2_mc hmp_pos
  rw [← hnewG_eq] at hnf hp' hsl' hmm' hsla' hsum'
  rw [← hst'_eq] at hp' hsl' hmm' hsla' hsum'
  have hgrps_mc : st2_mc.groups = st.groups := ham.2.2.1.trans hadv.1
  refine ⟨hnf, hp', ?_, ?_, ?_, ?_⟩
  · rw [hsl', hsl2_mc, hsl2, hsl1]
  · rw [hmm', hmm2_mc, hmm2, hmm1]
  · intro gidLo; rw [hsla' gidLo, hsla2_mc gidLo, hsla2 gidLo, hsla1 gidLo]
  · rw [hsum', hgrps_mc, hpg_mul]

theorem Mmap63OpenStep.poolStructInv {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hp : Pure.PoolStructInv st)
    (hstep : Mmap63OpenStep fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    newG.isAllFree = false ∧
    Pure.PoolStructInv st' ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st + 1 ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) :=
  Mmap63OpenStepAt.poolStructInv hp hstep

/-- Open-state `AbiSpec` exposing `MallocngBlockWithId γ st.nextAllocId ptr req` for
    `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` at `VaGranularity` `vg`. -/
@[expose] def mallocImplMmapOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastOnly with
     | false =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
         Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧
         Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg ∧
         metaShiftGuardAt vg st 0⌝
     | true =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
         Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         Arm64.pageAlignUp (req + 20) ≤ physBudget ∧
         2 ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg⌝) ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗
      MallocngBlockWithId γ st.nextAllocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

@[expose] def mallocImplMmapOpenIdSpec (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec :=
  mallocImplMmapOpenIdSpecAt .gib64 γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly

@[simp] theorem mallocImplMmapOpenIdSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mallocImplMmapOpenIdSpecAt .gib64 γ pl st retiredIds pb sb sn fastOnly =
      mallocImplMmapOpenIdSpec γ pl st retiredIds pb sb sn fastOnly := rfl

/-- Return postcondition at `rb0.x30` for ID-exposing open-state individual-`mmap` allocation. -/
@[expose] def mmapOpenIdRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

@[expose] def mmapOpenIdRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  mmapOpenIdRetPostAt .gib64 γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc

@[simp] theorem mmapOpenIdRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mmapOpenIdRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastOnly =
      mmapOpenIdRetPost γ pl rb0 st retiredIds pb sb sn fastOnly := rfl

/-- Zero-preserving ID-exposing open-state `AbiSpec` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg` (`sc = 63`): identical to
    `mallocImplMmapOpenIdSpecAt`, except keeping the freshly `mmap`-ed user payload zero-filled
    (`ptsTo ptr .full (List.replicate req 0#8)`). -/
@[expose] def mallocImplMmapZeroOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate req 0#8) ∗
      MallocngBlockWithId γ st.nextAllocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

/-- Return postcondition at `rb0.x30` for zero-preserving ID-exposing individual-`mmap` allocation. -/
@[expose] def mmapOpenZeroIdRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

theorem mmapOpenZeroIdRetPostAt_to_uninit (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool) (retPc : BitVec 64) :
    mmapOpenZeroIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc ⊢
      |==> mmapOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc := by
  dsimp only [mmapOpenZeroIdRetPostAt, mmapOpenIdRetPostAt,
    mallocImplMmapZeroOpenIdSpecAt, mallocImplMmapOpenIdSpecAt]
  refine pure_sepConj_elim_left fun hret => ?_
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  refine Entails.trans (Q := (regsOwn rb' ∗ StackBelow rb0.sp stackNeed) ∗
      ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
        ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
          rb'.x0.toNat + rb0.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb0.x0.toNat ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg fastOnly rb0.x0.toNat physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
        ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8) ∗
        MallocngBlockWithId γ st.nextAllocId rb'.x0 rb0.x0.toNat ∗
        mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem) (by sep_perm) ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun st' => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun newG => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun physRem => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun slotsRem => ?_
  refine Entails.trans (Q := ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8) ∗
      (regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
        ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
          rb'.x0.toNat + rb0.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb0.x0.toNat ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg fastOnly rb0.x0.toNat physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
        MallocngBlockWithId γ st.nextAllocId rb'.x0 rb0.x0.toNat ∗
        mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem)) (by sep_perm) ?_
  have hpu : ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8) ⊢
      |==> ptsToUninit rb'.x0 rb0.x0.toNat := by
    simpa only [List.length_replicate] using
      ptsTo_uninit_of_full rb'.x0 (List.replicate rb0.x0.toNat 0#8)
  refine Entails.trans (mmap63_bupd_sep_left hpu) (bupd_mono ?_)
  refine pure_sepConj_intro_left hret ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs ?_
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ st')))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ newG)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ physRem)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ slotsRem)))
  sep_frame

/-- Granularity-parameterized open-state `AbiSpec` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`.
    When `fastOnly = true`, requires `freeMetaRing ≠ [] ∨ 0 < availMetaCount`, only
    `pageAlignUp (req + 20) ≤ physBudget`, and `2 ≤ slotsBudget` (zero `16,384` B meta reserve). -/
@[expose] def mallocImplMmapOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗
      MallocngBlock γ ptr req ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

/-- Open-state `AbiSpec` for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`.
    When `fastOnly = true`, requires `freeMetaRing ≠ [] ∨ 0 < availMetaCount`, only
    `pageAlignUp (req + 20) ≤ physBudget`, and `2 ≤ slotsBudget` (zero `16,384` B meta reserve). -/
@[expose] def mallocImplMmapOpenSpec (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastOnly with
     | false =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
         Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧
         Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝
     | true =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
         Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         Arm64.pageAlignUp (req + 20) ≤ physBudget ∧
         2 ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝) ∗
    mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStep fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗
      MallocngBlock γ ptr req ∗
      mmapOpenHeapSep γ pl st' retiredIds physRem slotsRem

@[simp] theorem mallocImplMmapOpenSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mallocImplMmapOpenSpecAt .gib64 γ pl st retiredIds pb sb sn fastOnly =
      mallocImplMmapOpenSpec γ pl st retiredIds pb sb sn fastOnly := by
  cases fastOnly <;>
    (unfold mallocImplMmapOpenSpecAt mallocImplMmapOpenIdSpecAt mallocImplMmapOpenSpec
     simp [mmapOpenHeapSepAt_gib64])

/-- Granularity-parameterized return postcondition at `rb0.x30` for open-state individual-`mmap` allocation. -/
@[expose] def mmapOpenRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

/-- Return postcondition at `rb0.x30` for open-state individual-`mmap` allocation. -/
@[expose] def mmapOpenRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

@[simp] theorem mmapOpenRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mmapOpenRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastOnly =
      mmapOpenRetPost γ pl rb0 st retiredIds pb sb sn fastOnly := by
  funext retPc
  unfold mmapOpenRetPostAt mmapOpenRetPost
  simp [mallocImplMmapOpenSpecAt_gib64]

theorem mallocImplMmapOpenIdSpecAt_post_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool) (rb0 rb' : MachineRegs) :
    (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb' ⊢
    (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb' := by
  dsimp only [mallocImplMmapOpenIdSpecAt, mallocImplMmapOpenSpecAt]
  refine sepExists_mono fun st' => sepExists_mono fun newG =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block))

theorem mmapOpenIdRetPostAt_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool) (retPc : BitVec 64) :
    mmapOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc ⊢
    mmapOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc := by
  unfold mmapOpenIdRetPostAt mmapOpenRetPostAt
  exact sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _
      (mallocImplMmapOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget
        stackNeed fastOnly rb0 rb'))))

/-! ## 2. V4 Callee Specs & Arithmetic Helpers -/

private def unlockAtAddrSpec (lockAddr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = lockAddr⌝ ∗ ptsToU32 lockAddr .full 0#32
  post := fun _ _ => ptsToU32 lockAddr .full 0#32

private theorem unlock_at_addr_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64} (lockAddr : BitVec 64)
    (h : AbiCallOk onExit entry ctx (unlockNoopSpec .full)) :
    AbiCallOk onExit entry ctx (unlockAtAddrSpec lockAddr) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [unlockAtAddrSpec]
  refine Reaches.assert_pure (φ := rb.x0 = lockAddr) (by sep_frame) fun hx0 => ?_
  refine Reaches.mono_pre (by dsimp only [unlockNoopSpec]; rw [hx0]; sep_frame)
    (Reaches.mono_post (fun _ => by dsimp only [unlockNoopSpec]; rw [hx0]; exact Entails.rfl)
      (h rb 0 hsp (Nat.le_refl 0)))

/-- Bridge `deps.unlock_ok .full` into `FnSpecAt` for `mallocLockNoopV4Spec` at any `stackNeed`. -/
theorem mallocLockNoop_fnSpecAt {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64} (lockAddr : BitVec 64) (stackNeed : Nat)
    (h : AbiCallOk onExit entry ctx (unlockNoopSpec .full)) :
    ctx ⊢ ABI.V2.FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (ABI.V2.CallSig.c 1 0 stackNeed .sysv) (mallocLockNoopV4Spec lockAddr)) :=
  fnSpecAt_of_abiCallOk_v4_cc (cc := cc1_0) (stackNeed := stackNeed)
    (callConvToCallSig?_cc1_0 stackNeed) rfl (Nat.zero_le stackNeed)
    (fun rb => by
      change (⌜([Val.int .w64 rb.x0] : List Val) = [Val.int .w64 lockAddr]⌝ ∗ ptsToU32 lockAddr .full 0#32) ⊢
        (⌜rb.x0 = lockAddr⌝ ∗ ptsToU32 lockAddr .full 0#32)
      refine pure_sepConj_elim_left fun heq => ?_
      have h0 : rb.x0 = lockAddr := by injection heq with h1; injection h1
      exact pure_sepConj_intro_left h0 Entails.rfl)
    (fun _ _ => by
      change ptsToU32 lockAddr .full 0#32 ⊢ (⌜([] : List Val) = []⌝ ∗ ptsToU32 lockAddr .full 0#32)
      exact pure_sepConj_intro_left rfl Entails.rfl)
    (unlock_at_addr_ok lockAddr h)

private def mmapLargeV4Spec (vg : VaGranularity) (k : Nat) : V4CallSpec SepProp where
  cc := miCcMmap
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5] =>
      let pgLen := Arm64.pageAlignUp x1.toNat
      ⌜x0 = 0#64 ∧ 0 < x1.toNat ∧ pgLen ≤ vg.maxLargeVmaBytes ∧
        vg.largeMmapReserve pgLen ≤ k + vmaTokenSlotCost vg pgLen ∧
        x2.truncate 32 = 3#32 ∧ (x3.truncate 32 = 0x22#32 ∨ x3.truncate 32 = 0x20022#32) ∧
        x4.truncate 32 = 0xffffffff#32 ∧ x5 = 0#64⌝ ∗
      physMem pgLen ∗ vaSlotsAt vg (k + vmaTokenSlotCost vg pgLen)
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [_, .int .w64 x1, _, _, _, _], [.int .w64 r0] =>
      let pgLen := Arm64.pageAlignUp x1.toNat
      ⌜MMAP_MIN_ADDR ≤ r0.toNat ∧ r0.toNat % PAGE_SIZE = 0 ∧ r0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsTo r0 .full (List.replicate pgLen 0#8) ∗
      anonRange r0 pgLen ∗ vmaTokenAt vg r0 pgLen ∗ vaSlotsAt vg k
    | _, _ => ⌜False⌝

private def allocMetaV4Spec (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (pb sb : Nat) (fastOnly : Bool) : V4CallSpec SepProp where
  cc := miCcAllocMeta
  pre := fun args =>
    match args with
    | [] => (allocMetaSpecAt vg pl st pb sb fastOnly).pre {}
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [], [.int .w64 m] => (allocMetaSpecAt vg pl st pb sb fastOnly).post {} { x0 := m }
    | _, _ => ⌜False⌝

private def mmapEnvCtx (vg : VaGranularity) (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s == miSymDebruijn4681 then pl.atomAddr debruijn32_4681AtomId
    else if s == miSymSizeClasses then pl.atomAddr malloc_size_classesAtomId
    else if s == miSymLibc then pl.symAddr "__libc"
    else if s == miSymMallocLock then pl.symAddr "__malloc_lock"
    else if s == miSymMallocContext then pl.atomAddr malloc_contextAtomId
    else 0#64
  calls := fun sym cc spec =>
    (sym = miSymUnlock ∧ cc = miCcUnlock ∧ spec = mallocLockNoopV4Spec (pl.atomAddr malloc_lockAtom.id)) ∨
    (sym = miSymMmap ∧ cc = miCcMmap ∧ ∃ k, spec = mmapLargeV4Spec vg k) ∨
    (sym = miSymAllocMeta ∧ cc = miCcAllocMeta ∧
      ∃ st pb sb fast, spec = allocMetaV4Spec vg pl st pb sb fast)
  callsInd := fun _ _ _ => False

private theorem mmapEnvCtx_ok (vg : VaGranularity) (pl : LinkPlacement) :
    MallocImplEnvOk pl (mmapEnvCtx vg pl) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem mmap_meta_split (m : BitVec 64) :
    ptsToUninit (m + 16#64) 24 =
      (ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗
        ptsToUninit (m + 28#64) 4 ∗ ptsToUninit (m + 32#64) 8) := by
  rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl,
      ptsToUninit_add (by decide), show (m + 16#64) + BitVec.ofNat 64 8 = m + 24#64 by bv_omega,
      ptsToUninit_add (by decide), show (m + 24#64) + BitVec.ofNat 64 4 = m + 28#64 by bv_omega,
      ptsToUninit_add (by decide), show (m + 28#64) + BitVec.ofNat 64 4 = m + 32#64 by bv_omega]

private theorem mmap_mc_bv (mc : Nat) :
    BitVec.ofNat 32 mc + 1#32 = BitVec.ofNat 32 ((mc + 1) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem mmap_len_bv_and_tn {req : Nat} (hreq : req ≤ Pure.MAX_MALLOC_REQ) :
    BitVec.ofNat 64 req + 0x14#64 = BitVec.ofNat 64 (req + 20) ∧
    (BitVec.ofNat 64 (req + 20)).toNat = req + 20 := by
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hlt : req + 20 < 2 ^ 64 := by omega
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem mmap_cmn_false {grpAddr : BitVec 64} {pgLen : Nat}
    (hpg_pos : 1 ≤ pgLen) (hva : grpAddr.toNat + pgLen ≤ USER_VA_LIMIT) :
    ((grpAddr + 1#64) == 0#64) = false := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  apply beq_false_of_ne
  bv_omega

private theorem mmap_pg_le_maxLargeVmaBytes {vg : VaGranularity} {req : Nat}
    (hreq_slot_hi : req ≤ maxMmapSlotReqAt vg) :
    Arm64.pageAlignUp (req + 20) ≤ vg.maxLargeVmaBytes := by
  have hmax_req : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  cases vg with
  | gib64 =>
    change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 36
    have hle : req ≤ Pure.MAX_MALLOC_REQ := hreq_slot_hi
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  | gib2 =>
    change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 31
    have hmax2 : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  | gib1 =>
    change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 30 + 2 ^ 17
    have hmax1 : maxMmapSlotReqAt .gib1 = 2 ^ 30 + 2 ^ 17 - 4096 := rfl
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  | mib512 =>
    change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 29
    have hmax512 : maxMmapSlotReqAt .mib512 = 2 ^ 29 - 4096 := rfl
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  | mib256 =>
    change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 28 + 2 ^ 17
    have hmax3 : maxMmapSlotReqAt .mib256 = 2 ^ 28 + 2 ^ 17 - 4096 := rfl
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  | mib64 =>
    change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 29 + 2 ^ 17
    have hmax4 : maxMmapSlotReqAt .mib64 = 2 ^ 29 + 2 ^ 17 - 4096 := rfl
    unfold Arm64.pageAlignUp PAGE_SIZE; omega

private theorem mmap_zero_or64 (x : BitVec 64) : (0#64 ||| x) = x := BitVec.zero_or

private theorem mmap_post_arith {req mapPages off : Nat} {grpAddr : BitVec 64}
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req) (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hmp_eq : mapPages = Arm64.pageAlignUp (req + 20) / 4096)
    (hgrp_min : MMAP_MIN_ADDR ≤ grpAddr.toNat)
    (hgrp_pg : grpAddr.toNat % PAGE_SIZE = 0)
    (hgrp_va : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT)
    (hfit_off : 16 * off + req + 4 ≤ mapPages * 4096 - 16) :
    let ptr := (grpAddr + 16#64) + BitVec.ofNat 64 (16 * off)
    ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
    ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
    mapPages * 4096 - (16 + 16 * off + req + 4) < 4096 := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hthr : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hpg_mul : mapPages * 4096 = Arm64.pageAlignUp (req + 20) := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hmp_ge32 : 32 ≤ mapPages := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hptr_tn : ((grpAddr + 16#64) + BitVec.ofNat 64 (16 * off)).toNat =
      grpAddr.toNat + (16 + 16 * off) := by bv_omega
  have hmin_pos : 0 < MMAP_MIN_ADDR := by decide
  change grpAddr.toNat % 4096 = 0 at hgrp_pg
  have hslack : mapPages * 4096 - (16 + 16 * off + req + 4) < 4096 := by
    rw [hpg_mul]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  refine ⟨?_, by omega, by omega, by omega, hslack⟩
  intro hz; have : ((grpAddr + 16#64) + BitVec.ofNat 64 (16 * off)).toNat = 0 := by rw [hz]; rfl
  omega

private theorem mmap_g0_arith {req mapPages : Nat} {grpAddr : BitVec 64}
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req) (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hmp_eq : mapPages = Arm64.pageAlignUp (req + 20) / 4096)
    (hgrp_va : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT) :
    mapPages * 4096 = Arm64.pageAlignUp (req + 20) ∧
    1 ≤ mapPages ∧ 32 ≤ mapPages ∧ mapPages < 2 ^ 52 ∧
    req + 4 ≤ mapPages * 4096 - 16 ∧
    (mapPages * 4096 - 16) - 4 - req < 2 ^ 31 ∧
    grpAddr.toNat + 12 + (0 + 1) * (mapPages * 4096 - 16) ≤ USER_VA_LIMIT ∧
    12 + (0 + 1) * (mapPages * 4096 - 16) = mapPages * 4096 - 4 ∧
    mapPages * 4096 - (13 + (0 + 1) * (mapPages * 4096 - 16)) = 3 := by
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hthr : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hpg_mul : mapPages * 4096 = Arm64.pageAlignUp (req + 20) := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hmp32 : 32 ≤ mapPages := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hmp52 : mapPages < 2 ^ 52 := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hfit : req + 4 ≤ mapPages * 4096 - 16 := by
    rw [hpg_mul]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hrem : (mapPages * 4096 - 16) - 4 - req < 2 ^ 31 := by
    rw [hpg_mul]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  exact ⟨hpg_mul, by omega, hmp32, hmp52, hfit, hrem, by omega, by omega, by omega⟩

private theorem mmap_budget_arith {vg : VaGranularity} {req physBudget slotsBudget : Nat}
    {fastOnly : Bool} {st : Pure.MallocngState}
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ maxMmapSlotReqAtBudget vg slotsBudget)
    (hbudget : match fastOnly with
      | false => Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 0
      | true => (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget) :
    let pgLen := Arm64.pageAlignUp (req + 20)
    let slotCost := vmaTokenSlotCost vg pgLen
    req ≤ Pure.MAX_MALLOC_REQ ∧
    1 ≤ pgLen ∧
    pgLen ≤ vg.maxLargeVmaBytes ∧
    pgLen ≤ physBudget ∧
    2 ≤ slotsBudget ∧
    slotCost ≤ slotsBudget ∧
    slotCost ≤ 10 ∧
    vg.largeMmapReserve pgLen ≤ (slotsBudget - slotCost) + slotCost ∧
    physBudget = pgLen + (physBudget - pgLen) ∧
    (fastOnly = false → 16384 ≤ physBudget - pgLen ∧ 4 ≤ slotsBudget - slotCost) := by
  intro pgLen slotCost
  have hreq_slot_hi : req ≤ maxMmapSlotReqAt vg :=
    Nat.le_trans hreq_hi (maxMmapSlotReqAtBudget_le_maxMmapSlotReqAt vg slotsBudget)
  have hreq_max : req ≤ Pure.MAX_MALLOC_REQ := Nat.le_trans hreq_slot_hi (maxMmapSlotReqAt_le_max vg)
  have hpg_pos : 1 ≤ pgLen := by dsimp only [pgLen]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hpg_slot : pgLen ≤ vg.maxLargeVmaBytes := mmap_pg_le_maxLargeVmaBytes hreq_slot_hi
  have hcost_p : Pure.mallocPhysCost req = pgLen + 16384 := by
    unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hreq_lo, ↓reduceIte]; rfl
  have hcost_s : Pure.mallocSlotsCost req = 12 := by
    unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hreq_lo, ↓reduceIte]
  have hpg_le_pb : pgLen ≤ physBudget := by
    cases fastOnly
    · dsimp only at hbudget; have := hbudget.1; omega
    · exact hbudget.2.1
  have h2_le_sb : 2 ≤ slotsBudget := by
    cases fastOnly
    · dsimp only at hbudget; have := hbudget.2.1; omega
    · exact hbudget.2.2
  have hva_guard : largeVaReserveGuardAt vg pgLen slotsBudget :=
    largeVaReserveGuardAt_of_le_maxMmapSlotReqAtBudget hreq_hi
  have hslot_le_sb : slotCost ≤ slotsBudget :=
    vmaTokenSlotCost_le_of_guard h2_le_sb hva_guard
  have hslot_le10 : slotCost ≤ 10 := vmaTokenSlotCost_le_ten vg pgLen
  have hres_le_sb : vg.largeMmapReserve pgLen ≤ (slotsBudget - slotCost) + slotCost := by
    rw [Nat.sub_add_cancel hslot_le_sb]
    exact largeMmapReserve_le_of_guard (by omega) hva_guard
  refine ⟨hreq_max, hpg_pos, hpg_slot, hpg_le_pb, h2_le_sb, hslot_le_sb, hslot_le10,
    hres_le_sb, by omega, ?_⟩
  intro hf
  subst hf
  dsimp only at hbudget
  exact ⟨by omega, slots_sub_vmaTokenSlotCost_ge_four (by omega) hva_guard⟩

private theorem mmap_cap_sub_arith {a b c d m : Nat}
    (hcap : a + b + c ≤ m) (hd : d ≤ c) : a + b + (c - d) ≤ m := by omega

private theorem mmap_cap_fast_after {a b c d m : Nat}
    (hcap : a + b + c ≤ m) (hd : d ≤ c) : a + (b + d) + (c - d) ≤ m := by omega

private theorem mmap_cap_slow_after {a b c d m : Nat}
    (hcap : 4096 * a + b + c ≤ m) (hd : d + 4096 ≤ c) :
    4096 * (a + 1) + (b + d) + (c - d - 4096) ≤ m := by omega

private theorem mmap_phys_weaken_arith {pb pgLen pb' : Nat}
    (hlo : pb - pgLen - 4096 ≤ pb') :
    pb' = (pb - pgLen - 4096) + (pb' - (pb - pgLen - 4096)) := by omega

private theorem mmap_slots_sub2 {sb sc s' : Nat} (h : sb - sc - 2 ≤ s') :
    sb - (sc + 2) ≤ s' := by omega

private theorem mmap_phys_ins_arith {vg : VaGranularity} {a b c d : Nat}
    (h : a + (b + c) + d ≤ maxHeapPhysInit vg) :
    a + b + c ≤ Pure.MAX_HEAP_PHYS_INIT := by
  have hle : maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by cases vg <;> decide
  omega

private theorem mmap_grp_nz {grpAddr : BitVec 64} (hmin : MMAP_MIN_ADDR ≤ grpAddr.toNat) :
    grpAddr ≠ 0#64 := by
  intro hz; rw [hz] at hmin; simp [MMAP_MIN_ADDR] at hmin

private theorem mmap_m_eq0_false {m : BitVec 64} (hm : m ≠ 0#64) : (m == 0#64) = false :=
  beq_false_of_ne hm

/-! ## 3. V4 `BLK 29 -> 20` (`meta` + `group` Init & `enframe` Commit) -/

private theorem step_mmap63_blk29 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st st2 : Pure.MallocngState} {m grpAddr : BitVec 64}
    {req mapPages physBudget slotsBudget physAfterAm slotsAfterAm : Nat}
    {retiredIds : List Nat} {fastOnly : Bool}
    (hpl : MallocngPlacement pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hmp_eq : mapPages = Arm64.pageAlignUp (req + 20) / 4096)
    (ham : AllocMetaPostPure (advanceSeqState st) st2 m)
    (hphys_cap_after : 4096 * st2.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096) +
      physAfterAm ≤ maxHeapPhysInit vg)
    (hstep_out :
      ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        st2.metaAreas.length = st.metaAreas.length ∧
        st2.freeMetaRing.length + st2.availMetaCount + 1 =
          st.freeMetaRing.length + st.availMetaCount ∧
        physAfterAm = physBudget - Arm64.pageAlignUp (req + 20) ∧
        slotsAfterAm = slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))) ∨
      (fastOnly = false ∧
        st.freeMetaRing = [] ∧
        st.availMetaCount = 0 ∧
        st2.metaAreas.length = st.metaAreas.length + 1 ∧
        st2.freeMetaRing = [] ∧
        st2.availMetaCount = 100 ∧
        physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physAfterAm ∧
        physAfterAm ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
        slotsBudget - (vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20)) + 2) ≤ slotsAfterAm ∧
        slotsAfterAm ≤ slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))))
    (hgrp_min : MMAP_MIN_ADDR ≤ grpAddr.toNat)
    (hgrp_pg : grpAddr.toNat % PAGE_SIZE = 0)
    (hgrp_va : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT) :
    let post : List Val → SepProp := fun rets =>
      |==> (match rets with
        | [.int .w64 ptr] =>
          ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
              Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
            ptsTo ptr .full (List.replicate req 0#8) ∗
            MallocngBlockWithId γ st.nextAllocId ptr req ∗
            mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem
        | _ => ⌜False⌝)
    (ctx ∗
      ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ∗
      anonRange grpAddr (mapPages * 4096) ∗
      vmaTokenAt vg grpAddr (mapPages * 4096) ∗
      ptsToU64 m .full 0#64 ∗
      ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st2 physAfterAm slotsAfterAm ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      sepList (groupSepAt vg) st.groups) ⊢
    miWp (mmapEnvCtx vg pl) cfg ab post tailPost onExit 29
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 grpAddr,
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64),
       .int .w64 m] := by
  intro post
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have hctx_sym : (mmapEnvCtx vg pl).symAddr miSymMallocContext = ctxAddr := rfl
  have hctx_add : (ctxAddr &&& 0xfffffffffffff000#64) + (ctxAddr &&& 0xfff#64) = ctxAddr :=
    bv64_add_page_lo12 ctxAddr
  have hlock_pg : (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64) =
      (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64) := by
    rw [hpl.sym_malloc_lock]
  have ⟨hpg_mul, hmp1, hmp32, hmp52, hfit0_raw, hrem_raw, hva_raw, hend_eq_raw, htail_raw⟩ :=
    mmap_g0_arith hreq_lo hreq_hi hmp_eq hgrp_va
  have hgrp_nz : grpAddr ≠ 0#64 := mmap_grp_nz hgrp_min
  have hflags_eq :
      (((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64) =
        Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages := by
    rw [hmp_eq]; exact mmap63_packMetaFlags_eq hreq_hi
  have hmc_bv := mmap_mc_bv st2.mmapCounter
  have hadv_eq :
      (advanceSeqState st).allocTable = st.allocTable ∧
      (advanceSeqState st).groups = st.groups ∧
      (advanceSeqState st).activeRings = st.activeRings ∧
      (advanceSeqState st).usageByClass = st.usageByClass ∧
      (advanceSeqState st).nextGroupId = st.nextGroupId ∧
      (advanceSeqState st).nextAllocId = st.nextAllocId := by
    unfold advanceSeqState
    cases st.seq == 0xff#8 <;>
      exact ⟨by funext aid; rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ham_keep := ham
  have htbl2 := AllocMetaPostPure_allocTable_eq ham
  obtain ⟨hinv2, hinit2, hgrps2, hrings2, husg2, _, _, _, _, hgid2, haid2, hm_nz, hm_al, _, hm_lim,
    hm_carved, hm_not_free, hm_fresh, _, _⟩ := ham
  let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
  have hinv2_mc : Pure.MallocngStateInv st2_mc ∧ st2_mc.allocTable = st2.allocTable := by
    have hinv2' := hinv2
    obtain ⟨_, _, _, _, husg2', hunm2', hbnc2', _⟩ := hinv2'
    exact Pure.updateAuxCounters_inv hinv2 (Nat.mod_lt _ (by decide)) husg2' hunm2' hbnc2'
  let g0 : Pure.GroupDesc :=
    { Pure.mkMmap63Group st2_mc m grpAddr mapPages req 0 with
      slots := [.free (some (0#8, 0#16))] }
  have hg0_stride : g0.stride = mapPages * 4096 - 16 := by
    unfold Pure.GroupDesc.stride Pure.groupStride
    dsimp only [g0, Pure.mkMmap63Group, Pure.MMAP_SC]
    simp
  have hfit0 : req + 4 ≤ g0.stride := by rw [hg0_stride]; exact hfit0_raw
  have hrem_lt : (g0.stride - 4) - req < 2 ^ 31 := by rw [hg0_stride]; exact hrem_raw
  have hva_g0 : g0.groupAddr.toNat + 12 + (g0.lastIdx + 1) * g0.stride ≤ USER_VA_LIMIT := by
    rw [hg0_stride]; exact hva_raw
  have hmp_pos_g0 : 0 < g0.mapPages := hmp1
  let g0Rest : SepProp :=
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
    ptsToU32 (m + 24#64) .full 0#32 ∗ ptsToU32 (m + 28#64) .full 0#32 ∗
    ptsToU64 grpAddr .full m ∗ ptsTo (grpAddr + 8#64) .full [0#8] ∗
    ptsToUninit (grpAddr + 9#64) 3 ∗
    ptsTo (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) .full [0#8] ∗
    ptsToUninit (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) + 1#64) 3 ∗
    anonRange grpAddr (mapPages * 4096) ∗
    vmaTokenAt vg grpAddr (mapPages * 4096)
  have hg0_rest : g0Rest ⊢ groupSepEnframeRestAt vg g0 0 := by
    dsimp only [g0Rest]
    have hend_eq : 12 + (0 + 1) * g0.stride = mapPages * 4096 - 4 := by rw [hg0_stride]; exact hend_eq_raw
    have htail_len : mapPages * 4096 - (13 + (0 + 1) * g0.stride) = 3 := by rw [hg0_stride]; exact htail_raw
    have hg0_slots : g0.slots = [.free (some (0#8, 0#16))] := rfl
    have hg0_meta : g0.metaAddr = m := rfl
    have hg0_grp : g0.groupAddr = grpAddr := rfl
    have hg0_mp : g0.mapPages = mapPages := rfl
    have hg0_last0 : g0.lastIdx = 0 := rfl
    unfold groupSepEnframeRestAt
    simp only [hmp_pos_g0, ↓reduceIte]
    rw [hg0_slots, hg0_meta, hg0_grp, hg0_last0]
    dsimp only [List.zipIdx, List.take, List.drop, List.nil_append, sepList]
    rw [hg0_mp, hend_eq, htail_len, emp_sepConj]
    dsimp only [g0, Pure.mkMmap63Group]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))))
    refine Entails.trans ?_ (sepExists_intro _ 0#8)
    have hand0 : (0#8 : BitVec 8) &&& 0x1f#8 = BitVec.ofNat 8 (0 % 32) := rfl
    rw [hand0]; sep_frame
  -- Now step BLK 29
  wp_erased_enter_l2
  mi_v4_pures
  -- Op 6: store w64 grpAddr to (m + 16#64)
  let rCommon : SepProp :=
    ctx ∗
    anonRange grpAddr (mapPages * 4096) ∗
    vmaTokenAt vg grpAddr (mapPages * 4096) ∗
    ptsToU64 m .full 0#64 ∗
    ptsToU64 (m + 8#64) .full 0#64 ∗
    mmap63_unmapSeqSep ctxAddr st2.unmapSeq ∗
    mmap63_seqByteSep ctxAddr st2.seq ∗
    mallocCtxSeqRest ctxAddr st2 ∗
    brkOwn st2.brkStart st2.brkCur ∗
    ErrnoOwn ∗
    protNoneRange st2.availMetaAreaBrk (4096 * st2.availMetaAreas) ∗
    sepList (metaAreaSep st2.secret) st2.metaAreas ∗
    sepList (freeMetaNodeSep st2.freeMetaRing) st2.freeMetaRing.zipIdx ∗
    physMem physAfterAm ∗
    vaSlotsAt vg slotsAfterAm ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    sepList (groupSepAt vg) st.groups
  let r6 : SepProp :=
    ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ∗
    ptsToUninit (m + 24#64) 4 ∗
    ptsToUninit (m + 28#64) 4 ∗
    ptsToUninit (m + 32#64) 8 ∗
    ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st2.mmapCounter) ∗
    rCommon
  refine Entails.trans (Q := ptsToUninit (m + 16#64) 8 ∗ r6)
    (by
      rw [mmap_meta_split m]
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_seqFields ctxAddr st2]
      unfold r6 rCommon; sep_perm) ?_
  refine wpOps_store_uninit_u64_erased (P := r6) (addr := m + 16#64) rfl rfl ?_
  -- Op 7: bupd zero-page slice, then store w64 m to grpAddr
  let r7Page : SepProp :=
    ptsTo (grpAddr + 8#64) .full [0#8] ∗
    ptsToUninit (grpAddr + 9#64) 3 ∗
    ptsTo (grpAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
    ptsTo (grpAddr + 16#64) .full (List.replicate (mapPages * 4096 - 20) 0#8) ∗
    ptsTo (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) .full [0#8] ∗
    ptsToUninit (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) + 1#64) 3
  let r7 : SepProp :=
    ptsToU64 (m + 16#64) .full grpAddr ∗
    ptsToUninit (m + 24#64) 4 ∗
    ptsToUninit (m + 28#64) 4 ∗
    ptsToUninit (m + 32#64) 8 ∗
    ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st2.mmapCounter) ∗
    rCommon
  refine wpOps_store_bupd_uninit_w64 (R := r7Page ∗ r7) (addr := grpAddr) rfl rfl
    (by
      refine Entails.trans (Q := ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ∗ r7)
        (by unfold r6 r7; sep_perm) ?_
      refine Entails.trans (mmap63_bupd_sep_left (mmap63_zero_page_to_slices_zero grpAddr mapPages hmp1 hgrp_va)) ?_
      exact bupd_mono (by unfold r7Page; sep_perm)) ?_
  mi_v4_pures
  -- Op 13: store w32 0#32 to (m + 28#64)
  let r13 : SepProp :=
    ptsToU64 grpAddr .full m ∗ r7Page ∗
    ptsToU64 (m + 16#64) .full grpAddr ∗
    ptsToUninit (m + 24#64) 4 ∗
    ptsToUninit (m + 32#64) 8 ∗
    ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st2.mmapCounter) ∗
    rCommon
  refine Entails.trans (Q := ptsToUninit (m + 28#64) 4 ∗ r13)
    (by unfold r13 r7; sep_perm) ?_
  refine wpOps_store_uninit_u32_erased (P := r13) (addr := m + 28#64) rfl rfl ?_
  mi_v4_pures
  -- Op 16: load w32 from (ctxAddr + 0x0c#64)
  let r16 : SepProp :=
    ptsToU32 (m + 28#64) .full 0#32 ∗
    ptsToU64 grpAddr .full m ∗ r7Page ∗
    ptsToU64 (m + 16#64) .full grpAddr ∗
    ptsToUninit (m + 24#64) 4 ∗
    ptsToUninit (m + 32#64) 8 ∗
    rCommon
  refine Entails.trans (Q := ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st2.mmapCounter) ∗ r16)
    (by unfold r16 r13; sep_perm) ?_
  refine wpOps_load_u32_erased (P := r16) (addr := ctxAddr + 0x0c#64)
    (by simp only [mi_envGet_zero, hctx_sym]; exact congrArg (· + 0x0c#64) hctx_add) ?_
  mi_v4_pures
  -- Op 28: store w32 (mc + 1) to (ctxAddr + 0x0c#64)
  refine wpOps_store_u32_erased (P := r16) (addr := ctxAddr + 0x0c#64)
    (by simp only [mi_envGet_zero, hctx_sym]; exact congrArg (· + 0x0c#64) hctx_add) rfl ?_
  mi_v4_pures
  -- Op 32: store w32 0#32 to (m + 24#64)
  let r32 : SepProp :=
    ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st2.mmapCounter + 1#32) ∗
    ptsToU32 (m + 28#64) .full 0#32 ∗
    ptsToU64 grpAddr .full m ∗ r7Page ∗
    ptsToU64 (m + 16#64) .full grpAddr ∗
    ptsToUninit (m + 32#64) 8 ∗
    rCommon
  refine Entails.trans (Q := ptsToUninit (m + 24#64) 4 ∗ r32)
    (by unfold r32 r16; sep_perm) ?_
  refine wpOps_store_uninit_u32_erased (P := r32) (addr := m + 24#64) rfl rfl ?_
  mi_v4_pures
  -- Op 35: store w64 flags to (m + 32#64)
  let r35 : SepProp :=
    ptsToU32 (m + 24#64) .full 0#32 ∗
    ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st2.mmapCounter + 1#32) ∗
    ptsToU32 (m + 28#64) .full 0#32 ∗
    ptsToU64 grpAddr .full m ∗ r7Page ∗
    ptsToU64 (m + 16#64) .full grpAddr ∗
    rCommon
  refine Entails.trans (Q := ptsToUninit (m + 32#64) 8 ∗ r35)
    (by unfold r35 r32; sep_perm) ?_
  refine wpOps_store_uninit_u64_erased (P := r35) (addr := m + 32#64) rfl rfl ?_
  apply wpOps_nil_erased
  refine mi_wpTerm_br_eq (by
    simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hlock_pg]; rfl) ?_
  -- Jump into BLK 20 via `mallocImpl_enframe_blk20_zero_single_mmap_at`
  let F_enframe : SepProp :=
    mallocCtxSep ctxAddr st2_mc ∗ brkOwn st2_mc.brkStart st2_mc.brkCur ∗ ErrnoOwn ∗
    protNoneRange st2_mc.availMetaAreaBrk (4096 * st2_mc.availMetaAreas) ∗
    sepList (metaAreaSep st2_mc.secret) st2_mc.metaAreas ∗
    sepList (freeMetaNodeSep st2_mc.freeMetaRing) st2_mc.freeMetaRing.zipIdx ∗
    physMem physAfterAm ∗ vaSlotsAt vg slotsAfterAm ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ sepList (groupSepAt vg) st.groups
  have hseq_mc : mallocCtxSeqRest ctxAddr st2_mc = mallocCtxSeqRest ctxAddr st2 :=
    mallocCtxSeqRest_with_mmapCounter ctxAddr st2 _
  have hunm_mc : mmap63_unmapSeqSep ctxAddr st2_mc.unmapSeq =
      mmap63_unmapSeqSep ctxAddr st2.unmapSeq := rfl
  have hunl : (mmapEnvCtx vg pl).calls miSymUnlock miCcUnlock
      (mallocLockNoopV4Spec (pl.atomAddr malloc_lockAtom.id)) := Or.inl ⟨rfl, rfl, rfl⟩
  refine Entails.trans (Q :=
      ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g0.metaAddr + 16#64) .full g0.groupAddr ∗
      ptsToU64 (g0.metaAddr + 32#64) .full (Pure.packMetaFlags g0.lastIdx g0.freeable g0.sc g0.mapPages) ∗
      ptsTo (g0.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
      ptsTo (g0.groupAddr + 16#64) .full (List.replicate (g0.mapPages * 4096 - 20) 0#8) ∗
      groupSepEnframeRestAt vg g0 0 ∗ F_enframe)
    (by
      refine Entails.trans (Q := g0Rest ∗ (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU64 (m + 16#64) .full grpAddr ∗
          ptsToU64 (m + 32#64) .full (Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages) ∗
          ptsTo (grpAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
          ptsTo (grpAddr + 16#64) .full (List.replicate (mapPages * 4096 - 20) 0#8) ∗ F_enframe))
        (by
          dsimp only [F_enframe, g0Rest, r35, r7Page, rCommon]
          rw [hflags_eq, hmc_bv, mallocCtxSep_eq_seqFields ctxAddr st2_mc, hseq_mc, hunm_mc]
          dsimp only [st2_mc]
          sep_perm) ?_
      refine mmap63_sep_apply_left hg0_rest ?_
      dsimp only [g0, Pure.mkMmap63Group]
      sep_perm) ?_
  refine mallocImpl_enframe_blk20_zero_single_mmap_at (vg := vg) (ctx := ctx) (F := F_enframe)
    (g := g0) (req := req) (allocId := st2_mc.nextAllocId)
    hpl (mmapEnvCtx_ok vg pl) hunl hsc_ro
    (Or.inr rfl) rfl hmp_pos_g0 hg0_stride hmp52 (Nat.zero_lt_succ 0) hfit0 hrem_lt hva_g0
    fun off hoff255 hfit_off => ?_
  -- Post-enframe: commit `Pure.insertMmap63Group_inv` and `ghostNatMap_insert` inside `|==>`
  let newG := Pure.mkMmap63Group st2_mc m grpAddr mapPages req off
  let st3 := Pure.insertMmap63GroupState st2_mc newG
  have hg'_eq : { g0 with slots := g0.slots.set 0 (.userAlloc st2_mc.nextAllocId req off) } = newG := rfl
  have hgrps_mc : st2_mc.groups = st.groups := hgrps2.trans hadv_eq.2.1
  have hphys_ins :
      4096 * st2_mc.metaAreas.length +
        (st2_mc.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096 ≤
        Pure.MAX_HEAP_PHYS_INIT := by
    have hm_mc : st2_mc.metaAreas = st2.metaAreas := rfl
    rw [hm_mc, hgrps_mc]
    exact mmap_phys_ins_arith hphys_cap_after
  have hfit_raw : 16 * off + req + 4 ≤ mapPages * 4096 - 16 := by
    rw [← hg0_stride]; exact hfit_off
  have hfit_str : 16 * off + req + 4 ≤ Pure.groupStride Pure.MMAP_SC 0 mapPages := by
    simpa [g0, Pure.mkMmap63Group, Pure.GroupDesc.stride] using hfit_off
  have ⟨hptr_nz, hptr_al16, hptr_va, hptr_64, hslack_off⟩ :=
    mmap_post_arith hreq_lo hreq_hi hmp_eq hgrp_min hgrp_pg hgrp_va hfit_raw
  obtain ⟨hinv3, hfresh_aid, htbl3⟩ := Pure.insertMmap63Group_inv hinv2_mc.1 hinit2
    hm_nz hm_carved hm_not_free hm_fresh hgrp_nz hgrp_min hgrp_pg hgrp_va
    hmp1 hoff255 hfit_str hslack_off hphys_ins
  have hslot0_eq : g0.slotAddr 0 = grpAddr + 16#64 := by
    unfold Pure.GroupDesc.slotAddr; dsimp only [g0, Pure.mkMmap63Group]; simp
  let ptr := g0.slotAddr 0 + BitVec.ofNat 64 (16 * off)
  have hptr_eq : ptr = (grpAddr + 16#64) + BitVec.ofNat 64 (16 * off) := by
    dsimp only [ptr]; rw [hslot0_eq]
  rw [← hptr_eq] at hptr_nz hptr_al16 hptr_va hptr_64
  let info : Pure.BlockInfo := {
    ptr := newG.slotAddr 0 + BitVec.ofNat 64 (16 * off)
    reqSize := req
    groupId := st2_mc.nextGroupId
    slotIdx := 0
    offUnits := off
    sc := Pure.MMAP_SC
    mapPages := mapPages }
  have htbl_eq : st.allocTable = st2_mc.allocTable := by
    rw [hinv2_mc.2, htbl2, hadv_eq.1]
  have hghost := ghostNatMap_insert (γ := γ) (m := st.allocTable) (k := st2_mc.nextAllocId)
    (Pure.encodeBlockInfo info) (by rw [htbl_eq]; exact hfresh_aid)
  have hsum3 : (st3.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096 := by
    dsimp only [st3, Pure.insertMmap63GroupState]
    rw [List.map_append, List.sum_append, hgrps_mc]
    simp [newG, Pure.mkMmap63Group, Pure.GroupDesc.physBytes]
  have hcap3 :
      4096 * st3.metaAreas.length + (st3.groups.map Pure.GroupDesc.physBytes).sum +
        physAfterAm ≤ maxHeapPhysInit vg := by
    have hm3_eq : st3.metaAreas = st2.metaAreas := rfl
    rw [hm3_eq, hsum3]; exact hphys_cap_after
  have hgrps_sep :
      (sepList (groupSepAt vg) st.groups ∗ groupSepAt vg newG) =
        sepList (groupSepAt vg) st3.groups := by
    dsimp only [st3, Pure.insertMmap63GroupState]
    rw [← hgrps_mc, sepList_append]
    dsimp only [sepList]; rw [sepConj_emp]
  have hctx_ins := mallocCtxSep_insertMmap63 ctxAddr st2_mc newG hinv2_mc.1
  have hgid_eq : st2_mc.nextGroupId = st.nextGroupId := hgid2.trans hadv_eq.2.2.2.2.1
  have haid_eq : st2_mc.nextAllocId = st.nextAllocId := haid2.trans hadv_eq.2.2.2.2.2
  have hstep3 : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st3 newG physAfterAm slotsAfterAm := by
    refine ⟨hinv3, hcap3, ⟨st2, m, grpAddr, off, ham_keep, hmp_eq ▸ rfl, rfl⟩,
      hgid_eq, by dsimp only [st3, Pure.insertMmap63GroupState]; rw [hgid_eq],
      by dsimp only [st3, Pure.insertMmap63GroupState]; rw [haid_eq],
      rfl, rfl, hmp_eq, ?_, ⟨off, by dsimp only [newG, Pure.mkMmap63Group]; rw [haid_eq]⟩,
      by dsimp only [st3, Pure.insertMmap63GroupState]; rw [hgrps_mc],
      hrings2.trans hadv_eq.2.2.1, husg2.trans hadv_eq.2.2.2.1, by cases vg <;> exact hstep_out⟩
    dsimp only [newG, Pure.mkMmap63Group, Pure.GroupDesc.physBytes]; exact hpg_mul
  dsimp only [post]
  let restGhost : SepProp :=
    ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    groupSepAt vg newG ∗ ptsTo ptr .full (List.replicate req 0#8) ∗
    mallocCtxSep ctxAddr st2_mc ∗ brkOwn st2_mc.brkStart st2_mc.brkCur ∗ ErrnoOwn ∗
    protNoneRange st2_mc.availMetaAreaBrk (4096 * st2_mc.availMetaAreas) ∗
    sepList (metaAreaSep st2_mc.secret) st2_mc.metaAreas ∗
    sepList (freeMetaNodeSep st2_mc.freeMetaRing) st2_mc.freeMetaRing.zipIdx ∗
    physMem physAfterAm ∗ vaSlotsAt vg slotsAfterAm ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ sepList (groupSepAt vg) st.groups
  refine Entails.trans (Q := ghostNatMapAuth γ st.allocTable ∗ restGhost)
    (by dsimp only [F_enframe, restGhost, ptr]; rw [hg'_eq]; sep_perm) ?_
  refine Entails.trans (mmap63_bupd_sep_left hghost) (bupd_mono ?_)
  rw [← htbl_eq] at htbl3
  rw [← htbl3]
  have hblk_intro :
      ghostNatMapFrag γ st2_mc.nextAllocId .full (Pure.encodeBlockInfo info) ⊢
        MallocngBlockWithId γ st.nextAllocId ptr req := by
    rw [haid_eq]
    unfold MallocngBlockWithId
    refine Entails.trans ?_ (sepExists_intro _ info)
    have hp_blk : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        info.ptr = ptr ∧ info.reqSize = req :=
      ⟨hptr_nz, hptr_al16, hptr_64, rfl, rfl⟩
    sep_frame
  let heapPre : SepProp :=
    ghostNatMapAuth γ st3.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep ctxAddr st2_mc ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st2_mc.brkStart st2_mc.brkCur ∗ ErrnoOwn ∗
    protNoneRange st2_mc.availMetaAreaBrk (4096 * st2_mc.availMetaAreas) ∗
    sepList (metaAreaSep st2_mc.secret) st2_mc.metaAreas ∗
    sepList (freeMetaNodeSep st2_mc.freeMetaRing) st2_mc.freeMetaRing.zipIdx ∗
    (sepList (groupSepAt vg) st.groups ∗ groupSepAt vg newG) ∗
    physMem physAfterAm ∗ vaSlotsAt vg slotsAfterAm
  have hheap_open : heapPre ⊢ mmapOpenHeapSepAt vg γ pl st3 retiredIds physAfterAm slotsAfterAm := by
    dsimp only [heapPre, mmapOpenHeapSepAt]
    unfold allocMetaStateSepAt
    rw [hgrps_sep, ← hctx_ins]
    dsimp only [st3, Pure.insertMmap63GroupState]
    sep_frame
  refine Entails.trans (Q := ghostNatMapFrag γ st2_mc.nextAllocId .full (Pure.encodeBlockInfo info) ∗
      (heapPre ∗ ptsTo ptr .full (List.replicate req 0#8)))
    (by dsimp only [heapPre, restGhost]; sep_frame) ?_
  refine mmap63_sep_apply_left hblk_intro ?_
  refine Entails.trans (Q := heapPre ∗
      (MallocngBlockWithId γ st.nextAllocId ptr req ∗ ptsTo ptr .full (List.replicate req 0#8)))
    (by sep_perm) ?_
  refine mmap63_sep_apply_left hheap_open ?_
  refine Entails.trans ?_ (sepExists_intro _ st3)
  refine Entails.trans ?_ (sepExists_intro _ newG)
  refine Entails.trans ?_ (sepExists_intro _ physAfterAm)
  refine Entails.trans ?_ (sepExists_intro _ slotsAfterAm)
  have hpure_post : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st3 newG physAfterAm slotsAfterAm :=
    ⟨hptr_nz, hptr_al16, hptr_va, hptr_64, hstep3⟩
  sep_frame

/-! ## 4. V4 `BLK 24 -> 25 -> 26 -> 28 -> 29` (`__mmap`, `seq`, `__malloc_alloc_meta`) -/

private theorem step_mmap63_blk24 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget : Nat} (fastOnly : Bool)
    (hpl : MallocngPlacement pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hinv : Pure.MallocngStateInv st)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ maxMmapSlotReqAtBudget vg slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hbudget : match fastOnly with
      | false => Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 0
      | true => (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget) :
    let post : List Val → SepProp := fun rets =>
      |==> (match rets with
        | [.int .w64 ptr] =>
          ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
              Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
            ptsTo ptr .full (List.replicate req 0#8) ∗
            MallocngBlockWithId γ st.nextAllocId ptr req ∗
            mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem
        | _ => ⌜False⌝)
    (ctx ∗ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) ⊢
      miWp (mmapEnvCtx vg pl) cfg ab post tailPost onExit 24 [.int .w64 (BitVec.ofNat 64 req)] := by
  intro post
  let pgLen := Arm64.pageAlignUp (req + 20)
  let mapPages := pgLen / 4096
  let slotCost := vmaTokenSlotCost vg pgLen
  have ⟨hreq_max, hpg_pos, hpg_slot, hpg_le_pb, h2_le_sb, hslot_le_sb, hslot_le6,
      hres_le_sb, hpb_split, hslow_b⟩ := mmap_budget_arith hreq_lo hreq_hi hbudget
  have ⟨hlen_bv, hlen_tn⟩ := mmap_len_bv_and_tn hreq_max
  have hphys_split : physMem physBudget = (physMem pgLen ∗ physMem (physBudget - pgLen)) := by
    conv => lhs; rw [hpb_split]
    rw [physMem_add]
  have hslots_eq : vaSlotsAt vg slotsBudget =
      vaSlotsAt vg ((slotsBudget - slotCost) + slotCost) := by
    rw [Nat.sub_add_cancel hslot_le_sb]
  have hlibc_sym : (mmapEnvCtx vg pl).symAddr miSymLibc = pl.symAddr "__libc" := rfl
  have hlock_sym : (mmapEnvCtx vg pl).symAddr miSymMallocLock = pl.symAddr "__malloc_lock" := rfl
  -- Step BLK 24: call `__mmap`
  wp_erased_enter_l2
  mi_v4_pures
  let F_mmap : SepProp :=
    ctx ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    physMem (physBudget - pgLen) ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    sepList (groupSepAt vg) st.groups
  have hcall_mmap : (mmapEnvCtx vg pl).calls miSymMmap miCcMmap
      (mmapLargeV4Spec vg (slotsBudget - slotCost)) :=
    Or.inr (Or.inl ⟨rfl, rfl, slotsBudget - slotCost, rfl⟩)
  refine Entails.trans ?hpre_mmap
    (wpOps_cons_call_1_erased (spec := mmapLargeV4Spec vg (slotsBudget - slotCost)) (P := F_mmap)
      (QPost := fun grpAddr =>
        ⌜MMAP_MIN_ADDR ≤ grpAddr.toNat ∧ grpAddr.toNat % PAGE_SIZE = 0 ∧
          grpAddr.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
        ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗
        anonRange grpAddr pgLen ∗ vmaTokenAt vg grpAddr pgLen ∗ vaSlotsAt vg (slotsBudget - slotCost))
      hcall_mmap
      (fun grpAddr => by
        dsimp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, mmapLargeV4Spec]
        rw [hlen_bv, hlen_tn]; exact Entails.rfl)
      (fun rets hne => by
        dsimp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, mmapLargeV4Spec]
        rcases rets with _ | ⟨r0, _ | _⟩
        · exact Entails.rfl
        · cases r0 with
          | int w v =>
            cases w with
            | w64 => exact absurd rfl (hne v)
            | _ => exact Entails.rfl
          | _ => exact Entails.rfl
        · cases r0 with
          | int w _ => cases w <;> exact Entails.rfl
          | _ => exact Entails.rfl)
      fun grpAddr => ?_)
  case hpre_mmap =>
    dsimp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, mmapLargeV4Spec]
    rw [hlen_bv, hlen_tn]
    have hmmap_pre :
        0#64 = 0#64 ∧ 0 < req + 20 ∧ pgLen ≤ vg.maxLargeVmaBytes ∧
        vg.largeMmapReserve pgLen ≤ (slotsBudget - slotCost) + slotCost ∧
        BitVec.truncate 32 3#64 = 3#32 ∧
        (BitVec.truncate 32 0x22#64 = 0x22#32 ∨ BitVec.truncate 32 0x22#64 = 0x20022#32) ∧
        BitVec.truncate 32 0xffffffff#64 = 0xffffffff#32 ∧ 0#64 = 0#64 :=
      ⟨rfl, Nat.zero_lt_succ _, hpg_slot, hres_le_sb, rfl, Or.inl rfl, rfl, rfl⟩
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    rw [hphys_split, hslots_eq]
    dsimp only [F_mmap]
    sep_frame
  refine Entails.trans (Q := ⌜MMAP_MIN_ADDR ≤ grpAddr.toNat ∧ grpAddr.toNat % PAGE_SIZE = 0 ∧
      grpAddr.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗
        vmaTokenAt vg grpAddr pgLen ∗ vaSlotsAt vg (slotsBudget - slotCost) ∗ F_mmap))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hgrp_min, hgrp_pg, hgrp_va⟩ => ?_
  mi_v4_pures
  apply wpOps_nil_erased
  have hcmn := mmap_cmn_false hpg_pos hgrp_va
  have hor_grp := mmap_zero_or64 grpAddr
  refine wpTerm_condBr_eq (c := false)
    (by simp only [mi_envGet_zero, hcmn])
    rfl
    (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hor_grp]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Step BLK 25: load `__libc.need_locks == 0`
  wp_erased_enter_l2
  mi_v4_pures
  let r25 : SepProp :=
    ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗
    vmaTokenAt vg grpAddr pgLen ∗ vaSlotsAt vg (slotsBudget - slotCost) ∗ F_mmap
  refine Entails.trans (Q := ptsToU8 (pl.symAddr "__libc" + 3#64) .discarded 0#8 ∗ r25)
    (by
      refine Entails.trans (Q := ctx ∗ r25) (by unfold r25 F_mmap; sep_frame) ?_
      refine sepConj_mono_left r25 ?_
      unfold ptsToU8; exact hnl0) ?_
  refine wpOps_load_u8_erased (P := r25) (addr := pl.symAddr "__libc" + 3#64)
    (by simp only [mi_envGet_zero, hlibc_sym]) ?_
  mi_v4_pures
  apply wpOps_nil_erased
  refine wpTerm_condBr_eq (c := false)
    (by simp only [mi_envGet_zero]; rfl)
    rfl
    (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hlock_sym]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Step BLK 26 -> 28 via `step_seq_advance_blk26`
  let F_am : SepProp :=
    ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    mallocCtxSeqRest (pl.atomAddr malloc_contextAtom.id) st ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    physMem (physBudget - pgLen) ∗ vaSlotsAt vg (slotsBudget - slotCost)
  let F_rest : SepProp :=
    ctx ∗
    ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗
    vmaTokenAt vg grpAddr pgLen ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    sepList (groupSepAt vg) st.groups
  refine Entails.trans (Q :=
      mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) st.unmapSeq ∗
      mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) st.seq ∗ (F_am ∗ F_rest))
    (by
      unfold r25 F_mmap F_am F_rest
      rw [mallocCtxSep_eq_seqFields (pl.atomAddr malloc_contextAtom.id) st]
      sep_frame) ?_
  refine step_seq_advance_blk26 (mmapEnvCtx_ok vg pl) ?_
  -- Step BLK 28: call `__malloc_alloc_meta` (fast vs slow branch)
  let st1 := advanceSeqState st
  obtain ⟨hinv1, _, hma1, hgrps1⟩ := advanceSeqState_inv hinv
  have hst1_meta : st1.freeMetaRing = st.freeMetaRing ∧ st1.availMetaCount = st.availMetaCount := by
    dsimp only [st1]; unfold advanceSeqState; cases st.seq == 0xff#8 <;> exact ⟨rfl, rfl⟩
  have hpg_mul : mapPages * 4096 = pgLen := (mmap_g0_arith hreq_lo hreq_max rfl
    (by
      have hm : mapPages * 4096 = pgLen := by
        dsimp only [mapPages, pgLen]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      rw [hm]; exact hgrp_va)).1
  refine Entails.trans (Q :=
      allocMetaStateSepAt vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) ∗ F_rest)
    (by
      refine Entails.trans (Q :=
          (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) st1.unmapSeq ∗
            mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) st1.seq ∗ F_am) ∗ F_rest)
        (by sep_perm) ?_
      exact mmap63_sep_apply_left
        (advanceSeqState_to_allocMetaStateSepAt vg pl st (physBudget - pgLen) (slotsBudget - slotCost))
        (Entails.refl _)) ?_
  wp_erased_enter_l2
  by_cases hfast : st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount
  · -- Fast meta path
    have hfast1 : st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount := by
      rwa [hst1_meta.1, hst1_meta.2]
    have ham_cap1 : 4096 * st1.metaAreas.length +
        (st1.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - pgLen) ≤ maxHeapPhysInit vg := by
      rw [hma1, hgrps1]; exact mmap_cap_sub_arith hphys_cap hpg_le_pb
    have hcall_am : (mmapEnvCtx vg pl).calls miSymAllocMeta miCcAllocMeta
        (allocMetaV4Spec vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) true) :=
      Or.inr (Or.inr ⟨rfl, rfl, st1, physBudget - pgLen, slotsBudget - slotCost, true, rfl⟩)
    refine Entails.trans
      (Q := (allocMetaV4Spec vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) true).pre (envGetList _ []) ∗ F_rest)
      (by
        dsimp only [envGetList, List.map, allocMetaV4Spec, allocMetaSpecAt]
        have hpre : Pure.MallocngStateInv st1 ∧ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) ∧
            4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
              (physBudget - pgLen) ≤ maxHeapPhysInit vg := ⟨hinv1, hfast1, ham_cap1⟩
        sep_frame)
      (wpOps_cons_call_1_erased
        (spec := allocMetaV4Spec vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) true)
        (P := F_rest)
        (QPost := fun m => (allocMetaSpecAt vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) true).post {} { x0 := m })
        hcall_am
        (fun _ => Entails.rfl)
        (fun rets hne => by
          dsimp only [envGetList, List.map, allocMetaV4Spec]
          rcases rets with _ | ⟨r0, _ | _⟩
          · exact Entails.rfl
          · cases r0 with
            | int w v =>
              cases w with
              | w64 => exact absurd rfl (hne v)
              | _ => exact Entails.rfl
            | _ => exact Entails.rfl
          · cases r0 with
          | int w _ => cases w <;> exact Entails.rfl
          | _ => exact Entails.rfl)
        fun m => ?_)
    dsimp only [allocMetaSpecAt]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun st2 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun physBudget' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun slotsBudget' => ?_
    refine Entails.trans (Q := ⌜AllocMetaPostPure st1 st2 m ∧
        (physBudget - pgLen) - 4096 ≤ physBudget' ∧ physBudget' ≤ physBudget - pgLen ∧
        (slotsBudget - slotCost) - 2 ≤ slotsBudget' ∧ slotsBudget' ≤ slotsBudget - slotCost ∧
        4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ maxHeapPhysInit vg⌝ ∗
      ⌜AllocMetaStepOutcome true st1 st2 (physBudget - pgLen) (slotsBudget - slotCost) physBudget' slotsBudget'⌝ ∗
      (ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ∗ F_rest)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨ham_post, _⟩ => ?_
    refine pure_sepConj_elim_left fun hout => ?_
    rcases hout with ⟨_, hma2, hcnt2, rfl, rfl⟩ | ⟨hfalse, _⟩
    · have hm_nz : m ≠ 0#64 := ham_post.2.2.2.2.2.2.2.2.2.2.2.1
      have hm_eq0 := mmap_m_eq0_false hm_nz
      have hor_m := mmap_zero_or64 m
      mi_v4_pures
      apply wpOps_nil_erased
      refine wpTerm_condBr_eq (c := false)
        (by simp only [mi_envGet_zero, hm_eq0])
        rfl
        (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hor_m]; rfl) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcap_after : 4096 * st2.metaAreas.length +
          ((st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096) +
          (physBudget - pgLen) ≤ maxHeapPhysInit vg := by
        rw [hma2, hma1, hpg_mul]; exact mmap_cap_fast_after hphys_cap hpg_le_pb
      refine Entails.trans ?_
        (step_mmap63_blk29 (vg := vg) (ctx := ctx) (γ := γ) (pl := pl)
          (st := st) (st2 := st2) (m := m) (grpAddr := grpAddr) (req := req) (mapPages := mapPages)
          (physBudget := physBudget) (slotsBudget := slotsBudget)
          (physAfterAm := physBudget - pgLen) (slotsAfterAm := slotsBudget - slotCost)
          (retiredIds := retiredIds) (fastOnly := fastOnly)
          hpl hsc_ro hreq_lo hreq_max rfl ham_post hcap_after
          (Or.inl ⟨hfast, hma2.trans (congrArg List.length hma1),
            by rwa [← hst1_meta.1, ← hst1_meta.2], rfl, rfl⟩)
          hgrp_min hgrp_pg (by rw [hpg_mul]; exact hgrp_va))
      dsimp only [F_rest]; rw [hpg_mul]; sep_perm
    · nomatch hfalse
  · -- Slow meta path (`fastOnly = false`, `freeMetaRing = []`, `availMetaCount = 0`)
    cases fastOnly
    · have ⟨h16k, h4s⟩ := hslow_b rfl
      have hmeta_guard : metaShiftGuardAt vg st 0 := hbudget.2.2
      have hring0 : st.freeMetaRing = [] := Classical.byContradiction fun h => hfast (Or.inl h)
      have hav0 : st.availMetaCount = 0 :=
        Classical.byContradiction fun h => hfast (Or.inr (Nat.pos_of_ne_zero h))
      have ham_cap1 : 4096 * st1.metaAreas.length +
          (st1.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - pgLen) ≤ maxHeapPhysInit vg := by
        rw [hma1, hgrps1]; exact mmap_cap_sub_arith hphys_cap hpg_le_pb
      have ham_guard1 : metaShiftGuardAt vg st1 0 :=
        metaShiftGuardAt_mono hmeta_guard (by rw [hma1]; exact Nat.le_refl _)
      have hcall_am : (mmapEnvCtx vg pl).calls miSymAllocMeta miCcAllocMeta
          (allocMetaV4Spec vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) false) :=
        Or.inr (Or.inr ⟨rfl, rfl, st1, physBudget - pgLen, slotsBudget - slotCost, false, rfl⟩)
      refine Entails.trans
        (Q := (allocMetaV4Spec vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) false).pre (envGetList _ []) ∗ F_rest)
        (by
          dsimp only [envGetList, List.map, allocMetaV4Spec, allocMetaSpecAt]
          have hpre : Pure.MallocngStateInv st1 ∧ 16384 ≤ physBudget - pgLen ∧
              4 ≤ slotsBudget - slotCost ∧
              4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
                (physBudget - pgLen) ≤ maxHeapPhysInit vg ∧
              metaShiftGuardAt vg st1 0 := ⟨hinv1, h16k, h4s, ham_cap1, ham_guard1⟩
          sep_frame)
        (wpOps_cons_call_1_erased
          (spec := allocMetaV4Spec vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) false)
          (P := F_rest)
          (QPost := fun m => (allocMetaSpecAt vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) false).post {} { x0 := m })
          hcall_am
          (fun _ => Entails.rfl)
          (fun rets hne => by
            dsimp only [envGetList, List.map, allocMetaV4Spec]
            rcases rets with _ | ⟨r0, _ | _⟩
            · exact Entails.rfl
            · cases r0 with
              | int w v =>
                cases w with
                | w64 => exact absurd rfl (hne v)
                | _ => exact Entails.rfl
              | _ => exact Entails.rfl
            · cases r0 with
            | int w _ => cases w <;> exact Entails.rfl
            | _ => exact Entails.rfl)
          fun m => ?_)
      dsimp only [allocMetaSpecAt]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun st2 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun physBudget' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun slotsBudget' => ?_
      refine Entails.trans (Q := ⌜AllocMetaPostPure st1 st2 m ∧
          (physBudget - pgLen) - 4096 ≤ physBudget' ∧ physBudget' ≤ physBudget - pgLen ∧
          (slotsBudget - slotCost) - 2 ≤ slotsBudget' ∧ slotsBudget' ≤ slotsBudget - slotCost ∧
          4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget' ≤ maxHeapPhysInit vg⌝ ∗
        ⌜AllocMetaStepOutcome false st1 st2 (physBudget - pgLen) (slotsBudget - slotCost) physBudget' slotsBudget'⌝ ∗
        (ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
          allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ∗ F_rest)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨ham_post, hpb_lo, _, hsb_lo, hsb_hi, _⟩ => ?_
      refine pure_sepConj_elim_left fun hout => ?_
      rcases hout with ⟨hfast1, _⟩ | ⟨_, hma2, hring2, hav2, _, _, _, _⟩
      · exfalso; rw [hst1_meta.1, hst1_meta.2] at hfast1; exact hfast hfast1
      · have hm_nz : m ≠ 0#64 := ham_post.2.2.2.2.2.2.2.2.2.2.2.1
        have hm_eq0 := mmap_m_eq0_false hm_nz
        have hor_m := mmap_zero_or64 m
        mi_v4_pures
        apply wpOps_nil_erased
        refine wpTerm_condBr_eq (c := false)
          (by simp only [mi_envGet_zero, hm_eq0])
          rfl
          (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hor_m]; rfl) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        let physRem := physBudget - pgLen - 4096
        have hpg4k_le : pgLen + 4096 ≤ physBudget :=
          Nat.le_trans (Nat.add_le_add_left (by decide : 4096 ≤ 16384) pgLen)
            (by rw [← Nat.add_sub_of_le hpg_le_pb]; exact Nat.add_le_add_left h16k pgLen)
        have hcap_after : 4096 * st2.metaAreas.length +
            ((st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096) +
            physRem ≤ maxHeapPhysInit vg := by
          dsimp only [physRem]; rw [hma2, hma1, hpg_mul]
          exact mmap_cap_slow_after hphys_cap hpg4k_le
        have ham_weaken : allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ⊢
            allocMetaStateSepAt vg pl st2 physRem slotsBudget' := by
          unfold allocMetaStateSepAt; dsimp only [physRem]
          conv => lhs; rw [mmap_phys_weaken_arith hpb_lo]
          rw [physMem_add]; sep_frame
        refine Entails.trans (Q := allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ∗
            (ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗ F_rest))
          (by sep_perm) ?_
        refine mmap63_sep_apply_left ham_weaken ?_
        refine Entails.trans ?_
          (step_mmap63_blk29 (vg := vg) (ctx := ctx) (γ := γ) (pl := pl)
            (st := st) (st2 := st2) (m := m) (grpAddr := grpAddr) (req := req) (mapPages := mapPages)
            (physBudget := physBudget) (slotsBudget := slotsBudget)
            (physAfterAm := physRem) (slotsAfterAm := slotsBudget')
            (retiredIds := retiredIds) (fastOnly := false)
            hpl hsc_ro hreq_lo hreq_max rfl ham_post hcap_after
            (Or.inr ⟨rfl, hring0, hav0, by rw [hma2, hma1],
              by rw [hring2, hst1_meta.1, hring0], hav2, Nat.le_refl _, Nat.le_refl _,
              mmap_slots_sub2 hsb_lo, hsb_hi⟩)
            hgrp_min hgrp_pg (by rw [hpg_mul]; exact hgrp_va))
        dsimp only [F_rest]; rw [hpg_mul]; sep_perm
    · exact absurd hbudget.1 hfast

/-! ## 5. Symbol-Level Open-State `__libc_malloc_impl` (`sc = 63`) -/

private theorem mmapEnvCtx_lower {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      ctx (mmapEnvCtx vg pl) cc1_1 224 .sysv (FrameChunksAbLayout 80 mallocImplV4Chunks)
      mallocImplV4L2 := by
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeps : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  exact mallocImplV4_lower_l2_noTpidr onExit pl ctx (mmapEnvCtx vg pl) 144 (fun _ => 144) hpl hcode
    (fun _ _ => Nat.le_refl 144)
    (by
      intro desc calleeCc sig spec hd hlu hsig hcall
      simp only [mallocImplV4Callees, Generated.MallocImplDecomp.mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- __unlock
        rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · have hcc : calleeCc = cc1_0 := Option.some.inj (hlu.symm.trans rfl)
          subst hcc
          have hsig_eq : sig = ABI.V2.CallSig.c 1 0 144 .sysv := by
            rw [callConvToCallSig?_cc1_0] at hsig; exact Option.some.inj hsig.symm
          subst hsig_eq
          refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact mallocLockNoop_fnSpecAt (pl.atomAddr malloc_lockAtom.id) 144
            (AbiCallOk.mono_ctx hdeps (deps.unlock_ok .full))
        · nomatch h
        · nomatch h
      · -- ___errno_location (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- __mmap
        rcases hcall with ⟨h, _⟩ | ⟨_, _, k, rfl⟩ | ⟨h, _⟩
        · nomatch h
        · have hcc : calleeCc = cc6_1 := Option.some.inj (hlu.symm.trans rfl)
          subst hcc
          have hsig_eq : sig = ABI.V2.CallSig.c 6 1 144 .sysv := by
            rw [callConvToCallSig?_cc6_1] at hsig; exact Option.some.inj hsig.symm
          subst hsig_eq
          refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          have hmmap_ok : AbiCallOk onExit (pl.symAddr "__mmap") ctx
              (mmapAnonRwZeroVmaLargeSpecAt vg k) := by
            rw [hpl.sym_mmap_alias]
            exact AbiCallOk.mono_ctx hdeps (deps.mmap_anon_rw_zero_vma_large_ok k)
          exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc6_1) (stackNeed := 144)
            (callConvToCallSig?_cc6_1 144) rfl (by decide : 64 ≤ 144)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmmap_ok
        · nomatch h
      · -- __malloc_alloc_meta
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, st', pb', sb', fast', rfl⟩
        · nomatch h
        · nomatch h
        · have hcc : calleeCc = cc0_1 := Option.some.inj (hlu.symm.trans rfl)
          subst hcc
          have hsig_eq : sig = ABI.V2.CallSig.c 0 1 144 .sysv := by
            rw [callConvToCallSig?_cc0_1] at hsig; exact Option.some.inj hsig.symm
          subst hsig_eq
          refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          have ham_ok : AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta") ctx
              (allocMetaSpecAt vg pl st' pb' sb' fast') := by
            cases fast'
            · exact AbiCallOk.mono_ctx hctx
                (malloc_alloc_meta_core_sym_ok_at deps auxvPtr pairs randPtr rand16 secureByte st' pb' sb' hpl)
            · exact AbiCallOk.mono_ctx hctx
                (malloc_alloc_meta_fast_core_sym_ok_at deps auxvPtr pairs randPtr rand16 secureByte st' pb' sb' hpl)
          exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc0_1) (stackNeed := 144)
            (callConvToCallSig?_cc0_1 144) rfl (Nat.le_refl 144)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ham_ok
      · -- __lock (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- munmap (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- alloc_slot (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h)
    rfl rfl rfl rfl rfl

/-- Core (non-`mremap`, non-`realloc`) zero-preserving ID-exposing open-state symbol-level
    `AbiCallOk` for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg`. -/
theorem libc_malloc_impl_mmap_zero_id_core_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  rw [hpl.sym_libc_malloc_impl]
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (Entails.trans (by unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      need_locks_zero_of_libcCtx)
  have hLower := mmapEnvCtx_lower hpl deps hctx
  let spec0 := mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly
  refine abiCallOk_of_ctx_in_pre ?_
  let v4Post : MachineRegs → List Val → SepProp := fun rb0 rets =>
    match rets with
    | [.int .w64 ptr] =>
      let req := rb0.x0.toNat
      ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
        ptsTo ptr .full (List.replicate req 0#8) ∗
        MallocngBlockWithId γ st.nextAllocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem
    | _ => ⌜False⌝
  refine abiCallOk_of_v4_noTpidrWith_rb (post := v4Post) hsp_need
    (fun _ _ _ => Entails.rfl)
    hLower
    fun rb0 ab _hab => ?_
  dsimp only [spec0, mallocImplMmapZeroOpenIdSpecAt, mallocImplMmapOpenIdSpecAt,
    allocaRes, wpFnTerm, sepConj_emp]
  have halloca_emp : allocaResAux 0 mallocImplV4L2.allocas ab = emp := rfl
  simp only [halloca_emp, emp_sepConj]
  have hbx0 : BitVec.ofNat 64 rb0.x0.toNat = rb0.x0 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hargs_eq : readCallConvArgs cc1_1 rb0 = [.int .w64 (BitVec.ofNat 64 rb0.x0.toNat)] := by
    rw [hbx0]; rfl
  cases fastOnly
  · dsimp only
    refine Entails.trans (Q := ⌜Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧
        rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
        Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physBudget ∧
        Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 0⌝ ∗
      (ctx ∗ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hreq_lo, hreq_hi, hinv, hpc, hsc, hcap, hguard⟩ => ?_
    have hreq_max : rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ :=
      Nat.le_trans hreq_hi (maxMmapSlotReqAtBudget_le_max vg slotsBudget)
    have hreq1 : 1 ≤ rb0.x0.toNat := Nat.le_trans (by decide : 1 ≤ Pure.MMAP_THRESHOLD) hreq_lo
    rw [hargs_eq]
    refine step_prologue_blk0 (req := rb0.x0.toNat) hreq1 hreq_max
      (fun hge => ?_) (fun hlt => absurd hreq_lo (Nat.not_le.mpr hlt))
    exact step_mmap63_blk24 (vg := vg) (ctx := ctx) (γ := γ) (pl := pl)
      (st := st) (retiredIds := retiredIds) (req := rb0.x0.toNat)
      (physBudget := physBudget) (slotsBudget := slotsBudget) false
      hpl hsc_ro hnl0 hinv hge hreq_hi hcap ⟨hpc, hsc, hguard⟩
  · dsimp only
    refine Entails.trans (Q := ⌜Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧
        rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
        Pure.MallocngStateInv st ∧ (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        Arm64.pageAlignUp (rb0.x0.toNat + 20) ≤ physBudget ∧ 2 ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg⌝ ∗
      (ctx ∗ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hreq_lo, hreq_hi, hinv, hfast, hp, hs, hcap⟩ => ?_
    have hreq_max : rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ :=
      Nat.le_trans hreq_hi (maxMmapSlotReqAtBudget_le_max vg slotsBudget)
    have hreq1 : 1 ≤ rb0.x0.toNat := Nat.le_trans (by decide : 1 ≤ Pure.MMAP_THRESHOLD) hreq_lo
    rw [hargs_eq]
    refine step_prologue_blk0 (req := rb0.x0.toNat) hreq1 hreq_max
      (fun hge => ?_) (fun hlt => absurd hreq_lo (Nat.not_le.mpr hlt))
    exact step_mmap63_blk24 (vg := vg) (ctx := ctx) (γ := γ) (pl := pl)
      (st := st) (retiredIds := retiredIds) (req := rb0.x0.toNat)
      (physBudget := physBudget) (slotsBudget := slotsBudget) true
      hpl hsc_ro hnl0 hinv hge hreq_hi hcap ⟨hfast, hp, hs⟩

/-- Zero-preserving ID-exposing open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)`
    on `MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg` (`sc = 63`) at `VaGranularity` `vg`. -/
theorem libc_malloc_impl_mmap_zero_id_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_zero_id_core_open_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    st retiredIds physBudget slotsBudget stackNeed fastOnly hsp_need

/-- Core ID-exposing open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`) at `VaGranularity` `vg`. -/
theorem libc_malloc_impl_mmap_id_core_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  exact Reaches.bupd_post
    (Reaches.mono_post
      (mmapOpenZeroIdRetPostAt_to_uninit vg γ pl rb0 st retiredIds physBudget slotsBudget
        stackNeed fastOnly)
      (libc_malloc_impl_mmap_zero_id_core_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget
        stackNeed fastOnly hsp_need rb0 stackNeed hsp0 (Nat.le_refl _)))

/-- ID-exposing open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`) at `VaGranularity` `vg`. -/
theorem libc_malloc_impl_mmap_id_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_id_core_open_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    st retiredIds physBudget slotsBudget stackNeed fastOnly hsp_need

theorem libc_malloc_impl_mmap_id_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenIdSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_id_open_ok_at hpl deps.toAtGib64 hctx st retiredIds physBudget slotsBudget
    stackNeed fastOnly hsp_need

/-- Core granularity-parameterized open-state symbol-level `AbiCallOk` for
    `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`). -/
theorem libc_malloc_impl_mmap_core_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  AbiCallOk.conseq
    (spec := mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (mallocImplMmapOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly)
    (libc_malloc_impl_mmap_id_core_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget
      stackNeed fastOnly hsp_need)

/-- Granularity-parameterized open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`), derived from `libc_malloc_impl_mmap_id_open_ok_at`. -/
theorem libc_malloc_impl_mmap_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_core_open_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    st retiredIds physBudget slotsBudget stackNeed fastOnly hsp_need

/-- Open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req`
    (`sc = 63`), supporting both standard-budget (`fastOnly = false`) and zero-overhead fast-meta
    (`fastOnly = true`) modes. -/
theorem libc_malloc_impl_mmap_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  simpa [mallocImplMmapOpenSpecAt_gib64] using
    libc_malloc_impl_mmap_open_ok_at (γ := γ) hpl deps.toAtGib64 hctx st retiredIds physBudget
      slotsBudget stackNeed fastOnly hsp_need

theorem libc_malloc_impl_mmap_fast_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed true) :=
  libc_malloc_impl_mmap_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget stackNeed true hsp_need

/-- Fast-meta zero-overhead (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) symbol-level `AbiCallOk`
    for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`. -/
theorem libc_malloc_impl_mmap_fast_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed true) :=
  libc_malloc_impl_mmap_open_ok hpl deps hctx st retiredIds physBudget slotsBudget stackNeed true hsp_need

end VerifiedLibraries.Mallocng

end
