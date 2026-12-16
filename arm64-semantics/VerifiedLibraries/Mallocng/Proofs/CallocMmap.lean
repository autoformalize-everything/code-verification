/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Calloc
import VerifiedLibraries.Mallocng.Proofs.CallocClear
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers

/-!
# Verification of Individual-`mmap` (`sc = 63`) `calloc` (`VerifiedLibraries.Mallocng.Proofs.CallocMmap`)

Verifies `callocAtom` (`⟨"mallocng_calloc", 4⟩`, exporting `"calloc"`) with strong
`malloc_allzeropAtom` via ProofLib V4 (`CallocClear.calloc_v4_driver`) on the individual-`mmap`
(`sc = 63`) allocation range `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg` (`total ≥ 131,052`):
1. `0x00 .. 0x20`: overflow-checked multiplication (`UMULH == 0`),
2. `0x20: bl malloc`: zero-preserving `sc = 63` `malloc` (`libc_malloc_impl_mmap_zero_id_open_ok_at`),
   returning a freshly `mmap`-ed zero-filled buffer `ptsTo ptr .full (List.replicate total 0#8)`,
3. `0x24 .. 0x34`: non-null check and `__malloc_replaced == 0#32` branch to `0xac`,
4. `0xac: bl __malloc_allzerop`: strong `malloc_allzeropAtom` observes `newG.sc = Pure.MMAP_SC`
   and returns `1#64` (`mmap63OpenStepAt_allzerop_one`),
5. `0xb0 .. 0xc0`: `cbz w0, #-120` falls straight through to the epilogue (`mov x0, x20`,
   frame teardown, `ret`), returning the already-zeroed buffer without invoking `memset`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. AAPCS64 Individual-`mmap` `calloc` Specifications -/

/-- Non-OOM AAPCS64 `calloc(nmemb, sz)` contract on the individual-`mmap` (`sc = 63`) range
    `Pure.MMAP_THRESHOLD ≤ total ≤ maxReq`, returning a 16-byte-aligned zero-filled buffer. -/
@[expose] def callocMmap63Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxReq ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate total 0#8) ∗ block ptr total ∗
    heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total)

#derive_abi_frames callocMmap63Spec

/-- State-predicate-stepping `calloc(nmemb, sz)` contract (`heapIn → heapOut`) on `sc = 63`. -/
@[expose] def callocMmap63StepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocMmap63Spec heapIn block maxReq physAvail slotsAvail stackNeed).pre
  post := (callocMmap63Spec heapOut block maxReq physAvail slotsAvail stackNeed).post

@[simp] theorem callocMmap63StepSpec_self (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    callocMmap63StepSpec heap heap block maxReq physAvail slotsAvail stackNeed =
      callocMmap63Spec heap block maxReq physAvail slotsAvail stackNeed := rfl

#derive_abi_frames callocMmap63StepSpec

/-- ID-exposing open-state `AbiSpec` for `calloc(nmemb, sz)` on `sc = 63`
    (`Pure.MMAP_THRESHOLD ≤ total ≤ maxMmapSlotReqAt vg`). -/
@[expose] def callocMmap63OpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧ Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧ Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧ metaShiftGuardAt vg st 0⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
        ptr.toNat + total ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg false total physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlockWithId γ st.nextAllocId ptr total ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

#derive_abi_frames callocMmap63OpenIdSpecAt

/-! ## 2. Pure `__malloc_allzerop == 1#64` Lemma & Fast-Return Tail (`0x24 .. 0xc0`) -/

private theorem no_userAlloc_ge_nextAllocId_mmap {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups)
    {idx aid req off : Nat} (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc aid req off) :
    aid < st.nextAllocId := by
  have hgw := inv_groups_wf hinv g hg
  have hslot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hslot
  exact hslot.2.1

/-- Any block freshly committed by `Mmap63OpenStepAt` resides in the appended `sc = 63` group
    `newG`, so strong `__malloc_allzerop` returns `1#64`. -/
theorem mmap63OpenStepAt_allzerop_one {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st)
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem)
    {gPos idx off : Nat} (hgPos : gPos < st'.groups.length)
    (hidx : idx < (st'.groups[gPos]'hgPos).slots.length)
    (hsl : (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc st.nextAllocId req off) :
    allzeropGroupResult (st'.groups[gPos]'hgPos) = 1#64 := by
  have hsc63 : newG.sc = Pure.MMAP_SC := hstep.2.2.2.2.2.2.1
  have hgrps : st'.groups = st.groups ++ [newG] := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  have hgPos_len : gPos < st.groups.length + 1 := by
    rw [hgrps, List.length_append] at hgPos; simpa using hgPos
  have hgPos_eq : gPos = st.groups.length := Classical.byContradiction fun hne => by
    have hlt : gPos < st.groups.length := by omega
    have hg_eq : st'.groups[gPos]'hgPos = st.groups[gPos]'hlt := by
      simp [hgrps, List.getElem_append_left hlt]
    have hsl' : (st.groups[gPos]'hlt).slots[idx]'(hg_eq ▸ hidx) = .userAlloc st.nextAllocId req off := by
      simpa [hg_eq] using hsl
    have hlt_aid := no_userAlloc_ge_nextAllocId_mmap hinv (List.getElem_mem hlt) _ hsl'
    omega
  have hg_new : st'.groups[gPos]'hgPos = newG := by
    subst hgPos_eq
    simp [hgrps]
  rw [hg_new]
  unfold allzeropGroupResult
  simp [hsc63]

/-! ## 3. Open-State & Closed `MallocngHeapPAt` / `MallocngHeapAt` / `MallocngHeap` Contracts -/

/-- Symbol-level ID-exposing open-state `AbiCallOk` for `calloc` on the individual-`mmap`
    (`sc = 63`) range `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`. -/
theorem calloc_mmap63_open_id_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  by_cases hinv : Pure.MallocngStateInv st
  · rw [hplExt.sym_calloc]
    have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
      Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
    have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
      Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
    let mAbi := mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4880 false
    let mSpec := abi1ToV4Spec mAbi
    have hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx mAbi :=
      malloc_wrap_sym_ok hpl hcode_wrap
        (libc_malloc_impl_mmap_zero_id_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget
          4880 false (by decide))
    have hm_fn := fnSpecAt_abi1ToV4Spec (stackNeed := 4880) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hm_ok
    let azCalls : ProofLib.V4.V4CallSpec SepProp → Prop := fun spec =>
      ∃ (st' : Pure.MallocngState) (ptr : BitVec 64) (total physRem slotsRem : Nat),
        spec = abi1ToV4Spec (mallocAllzeropOpenSpecAt vg γ pl st' retiredIds st.nextAllocId ptr total physRem slotsRem)
    refine calloc_v4_driver hcode_calloc hpl.sym_malloc_replaced hplExt.ndef_allzerop
      hplExt.ven_calloc_malloc hplExt.ven_calloc_memset1 hplExt.ven_calloc_allzerop hplExt.ven_calloc_memset2
      (callocMmap63OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [callocMmap63OpenIdSpecAt]
        refine pure_sepConj_elim_left fun hp => ?_
        unfold mmapOpenHeapSepAt allocMetaStateSepAt
        refine Entails.trans (Q := ErrnoOwn ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_mono fun tp => ?_
        rw [sepConj_assoc]
        exact sepConj_mono_right _ (pure_sepConj_intro_left hp (by sep_perm)))
      (fun rb rb1 rb2 hx => by
        dsimp only [callocMmap63OpenIdSpecAt]; rw [hx]; exact Entails.rfl)
      mSpec hm_fn (fun t => abi1ToV4Spec_post_other mAbi [.int .w64 t])
      azCalls
      (fun spec ⟨st', ptr, total, physRem, slotsRem, hspec⟩ => by
        subst hspec
        exact fnSpecAt_abi1ToV4Spec (stackNeed := 0) (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (malloc_allzerop_open_sym_ok_at hpl hplExt hcode_allzerop hsc_ro
            st' retiredIds st.nextAllocId ptr total physRem slotsRem))
      (fun _ => False)
      (fun _ h => False.elim h)
      (fun rb0 => by
        dsimp only [callocMmap63OpenIdSpecAt, mSpec, abi1ToV4Spec, mAbi,
          mallocImplMmapZeroOpenIdSpecAt, mallocImplMmapOpenIdSpecAt]
        refine pure_sepConj_elim_left fun ⟨hge_mmap, hmax, hinv, hpc, hsc, hcap, hmg⟩ => ?_
        have h1 : 1 ≤ rb0.x0.toNat * rb0.x1.toNat := by unfold Pure.MMAP_THRESHOLD at hge_mmap; omega
        have hmax_top : rb0.x0.toNat * rb0.x1.toNat ≤ Pure.MAX_MALLOC_REQ :=
          Nat.le_trans hmax (maxMmapSlotReqAtBudget_le_max vg slotsBudget)
        have hlt64 : rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64 := by
          have : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
          omega
        have htn : (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat = rb0.x0.toNat * rb0.x1.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
        change _ ⊢ ⌜1 ≤ rb0.x0.toNat * rb0.x1.toNat ∧ rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64⌝ ∗
          (⌜Pure.MMAP_THRESHOLD ≤ (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat ∧ _⌝ ∗ _)
        rw [htn]
        exact pure_sepConj_intro_left ⟨h1, hlt64⟩
          (pure_sepConj_intro_left ⟨hge_mmap, hmax, hinv, hpc, hsc, hcap, hmg⟩ Entails.rfl))
      fun tp rb0 ab ptr h1 hlt64 => ?_
    let total := rb0.x0.toNat * rb0.x1.toNat
    have htn : (BitVec.ofNat 64 total).toNat = total := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    dsimp only [mSpec, abi1ToV4Spec, mAbi, mallocImplMmapZeroOpenIdSpecAt]
    change (∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat), _) ⊢ _
    refine sepExists_elim fun st' => sepExists_elim fun newG =>
      sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    rw [htn]
    refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
    refine pure_sepConj_intro_left hptr_nz ?_
    have hinv' : Pure.MallocngStateInv st' := hstep.1
    let azAbi := mallocAllzeropOpenSpecAt vg γ pl st' retiredIds st.nextAllocId ptr total physRem slotsRem
    let azSpec := abi1ToV4Spec azAbi
    have hAzCall : azCalls azSpec := ⟨st', ptr, total, physRem, slotsRem, rfl⟩
    let R_mid : SepProp :=
      MallocngBlockWithId γ st.nextAllocId ptr total ∗
      ghostNatMapAuth γ st'.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      brkOwn st'.brkStart st'.brkCur ∗ ErrnoOwn ∗
      protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
      sepList (metaAreaSep st'.secret) st'.metaAreas ∗
      sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
      physMem physRem ∗ vaSlotsAt vg slotsRem ∗
      sepList (groupSepAt vg) st'.groups
    let R_out : SepProp :=
      MallocngBlockWithId γ st.nextAllocId ptr total ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem
    refine Entails.trans
      (Q := ptsTo ptr .full (List.replicate total 0#8) ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
      (by dsimp only [R_mid]; unfold mmapOpenHeapSepAt allocMetaStateSepAt; sep_frame)
      (calloc_after_malloc_one_v4 (pl := pl) (azSpec := azSpec) (F_az := emp) (R_mid := R_mid) (R_out := R_out)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, hAzCall⟩))
        (by
          rw [sepConj_emp]
          dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropOpenSpecAt, R_mid]
          unfold mmapOpenHeapSepAt allocMetaStateSepAt
          have hp_az : ptr = ptr ∧ Pure.MallocngStateInv st' := ⟨rfl, hinv'⟩
          sep_frame)
        (fun rv => by
          dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropOpenSpecAt, R_out]
          rw [sepConj_emp]
          refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
            sepExists_elim fun idx => sepExists_elim fun hidx => sepExists_elim fun off => ?_
          refine pure_sepConj_elim_left fun ⟨hsl, hx0_az⟩ => ?_
          have hone := mmap63OpenStepAt_allzerop_one hinv hstep hgPos hidx hsl
          exact pure_sepConj_intro_left (hx0_az.trans hone) Entails.rfl)
        (abi1ToV4Spec_post_other azAbi [.int .w64 ptr])
        (by
          refine Entails.trans ?_ (bupd_intro _)
          rw [emp_sepConj]
          dsimp only [callocMmap63OpenIdSpecAt, R_out]
          refine Entails.trans ?_ (sepExists_intro _ st')
          refine Entails.trans ?_ (sepExists_intro _ newG)
          refine Entails.trans ?_ (sepExists_intro _ physRem)
          refine Entails.trans ?_ (sepExists_intro _ slotsRem)
          exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ Entails.rfl))
  · intro rb cap _ _
    dsimp only [callocMmap63OpenIdSpecAt]
    refine Reaches.assert_pure (φ := Pure.MallocngStateInv st)
      (by sep_frame; exact hpure.2.2.1) fun h => absurd h hinv

/-- Closed `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` contract for `calloc` on the
    individual-`mmap` (`sc = 63`) range `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`. -/
theorem calloc_mmap63_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (physAvail slotsAvail : Nat)
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMmapSlotReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 0 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (total : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ total → total ≤ maxMmapSlotReqAt vg →
      Pure.mallocPhysCost total ≤ physAvail → Pure.mallocSlotsCost total ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (total + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63StepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) (maxMmapSlotReqAt vg) physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocMmap63StepSpec, callocMmap63Spec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨hge_mmap, hmax, hpcost, hscost⟩ => ?_
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := calloc_mmap63_open_id_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop
    st retiredIds (physAvail + pe) (slotsAvail + se) rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [callocMmap63OpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hmax_b : total ≤ maxMmapSlotReqAtBudget vg (slotsAvail + se) :=
      le_maxMmapSlotReqAtBudget_of_guard hmax
        (hva_guard total st pe se hge_mmap hmax hpcost hscost hinv hcap hP)
    have hp_in : Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAtBudget vg (slotsAvail + se) ∧
        Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost total ≤ physAvail + pe ∧ Pure.mallocSlotsCost total ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 0 :=
      ⟨hge_mmap, hmax_b, hinv, by omega, by omega, by omega, hmeta_guard st pe se hinv hcap hP⟩
    sep_frame
  · intro retPc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [callocMmap63OpenIdSpecAt]
    refine sepExists_elim fun st' => sepExists_elim fun newG =>
      sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
    have hinv' : Pure.MallocngStateInv st' := hstep.1
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg := hstep.2.1
    have hout := Mmap63OpenStepAt.slot_outcome hstep
    have hcost_p : Pure.mallocPhysCost total = Arm64.pageAlignUp (total + 20) + 16384 := by
      unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge_mmap, ↓reduceIte]; rfl
    have hcost_s : Pure.mallocSlotsCost total = 12 := by
      unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge_mmap, ↓reduceIte]
    have hsc_le10 : vmaTokenSlotCost vg (Arm64.pageAlignUp (total + 20)) ≤ 10 :=
      vmaTokenSlotCost_le_ten vg (Arm64.pageAlignUp (total + 20))
    have hrem_ge : physAvail - Pure.mallocPhysCost total ≤ physRem ∧
        slotsAvail - Pure.mallocSlotsCost total ≤ slotsRem := by
      rcases hout with ⟨_, _, _, hpr, hsr⟩ | ⟨_, _, _, _, _, _, hpr, _, hsr, _⟩
      · exact ⟨by dsimp only [total] at hcost_p ⊢; omega, by dsimp only [total] at hcost_s hsc_le10 ⊢; omega⟩
      · exact ⟨by dsimp only [total] at hcost_p ⊢; omega, by dsimp only [total] at hcost_s hsc_le10 ⊢; omega⟩
    let pa' := physAvail - Pure.mallocPhysCost (rb0.x0.toNat * rb0.x1.toNat)
    let sa' := slotsAvail - Pure.mallocSlotsCost (rb0.x0.toNat * rb0.x1.toNat)
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa', total] at hrem_ge ⊢; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa', total] at hrem_ge ⊢; omega
    have hQ' := hmmap st st' newG pe se total physRem slotsRem
      hge_mmap hmax hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ⊢
        MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap') hQ'
    refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
    exact sepConj_mono_right _
      (sepConj_mono (MallocngBlockWithId_to_block (allocId := st.nextAllocId)) hfold)

/-- Granularity-generic (`vg : VaGranularity`, covering `.gib2` and `.gib64`) closed `calloc`
    contract over `MallocngHeapAt vg γ pl` on the individual-`mmap` (`sc = 63`) range
    `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`. -/
theorem calloc_mmap63_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 0 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (total : Nat),
      Pure.MMAP_THRESHOLD ≤ total → total ≤ maxMmapSlotReqAt vg →
      Pure.mallocPhysCost total ≤ physAvail → Pure.mallocSlotsCost total ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (total + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63Spec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        (maxMmapSlotReqAt vg) physAvail slotsAvail 4928) := by
  have h0 := calloc_mmap63_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
    (fun total _ _ _ hge hhi hpc hsc _ _ _ =>
      largeVaReserveGuardAt_mono (hva_guard total hge hhi hpc hsc) (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocMmap63StepSpec_self] at h0
  exact h0

/-- `.gib64` symbol-level `calloc` contract on the individual-`mmap` (`sc = 63`) range
    `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ` (`stackNeed := 4928`). -/
theorem calloc_mmap63_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63Spec (MallocngHeap γ pl) (MallocngBlock γ)
        Pure.MAX_MALLOC_REQ physAvail slotsAvail 4928) := by
  simpa only [MallocngHeapAt_gib64, maxMmapSlotReqAt] using
    calloc_mmap63_ok_at (vg := .gib64) hpl hplExt deps.toAtGib64 hctx
      hcode_calloc hcode_allzerop physAvail slotsAvail

/-! ## 4. Full-Range Zeroed `calloc` Contracts (`1 ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`) -/

/-- Closed `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` full-range zeroed `calloc` contract
    (`1 ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`) with strong `malloc_allzeropAtom`, unifying:
    - slotted `mal0_clear` (`__malloc_allzerop = 0`) and trimmed single-slot root-`mmap`
      (`__malloc_allzerop = 1`) for `1 ≤ req < Pure.MMAP_THRESHOLD` (`1 .. 131,051`), and
    - individual-`mmap` (`sc = 63`, `__malloc_allzerop = 1`) for
      `Pure.MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg`. -/
theorem calloc_full_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMmapSlotReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (total : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ total → total ≤ maxMmapSlotReqAt vg →
      Pure.mallocPhysCost total ≤ physAvail → Pure.mallocSlotsCost total ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (total + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) (maxMmapSlotReqAt vg) physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocStepSpec, callocNonOomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  by_cases hlt : total < Pure.MMAP_THRESHOLD
  · have hok := calloc_slotted_pq_sym_ok_at (vg := vg) (P := P) (Q := Q) (γ := γ)
      hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
      hslot hmeta_guard rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hok
    dsimp only [callocStepSpec, callocNonOomSpec]
    have hp : 1 ≤ total ∧ total ≤ Pure.MMAP_THRESHOLD - 1 ∧
        Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail :=
      ⟨h1, by omega, hpcost, hscost⟩
    sep_frame
  · have hge : Pure.MMAP_THRESHOLD ≤ total := Nat.le_of_not_lt hlt
    have hok := calloc_mmap63_pq_sym_ok_at (vg := vg) (P := P) (Q := Q) (γ := γ)
      hpl hplExt deps hctx hcode_calloc hcode_allzerop physAvail slotsAvail
      hmmap
      (fun st pe se hinv hcap hP => metaShiftGuardAt_mono (hmeta_guard st pe se hinv hcap hP) (by omega))
      hva_guard rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hok
    dsimp only [callocMmap63StepSpec, callocMmap63Spec]
    have hp : Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧
        Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail :=
      ⟨hge, hmax, hpcost, hscost⟩
    sep_frame

/-- Closed full-range (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`, `callocStepSpec`) zeroed `calloc`
    at any `vg : VaGranularity` under `hP_slot` (`physAvail ≤ vg.slotBytes` when `vg ≠ .gib64`,
    mirroring `libc_malloc_impl_pq_fullrange_sym_ok_at`). -/
theorem calloc_pq_fullrange_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hP_slot : vg ≠ .gib64 → ∀ st pe se, Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se → physAvail ≤ vg.slotBytes := by
      intro hne; exact absurd rfl hne)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) Pure.MAX_MALLOC_REQ physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocStepSpec, callocNonOomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  have hle_slot : ∀ (hpa : vg ≠ .gib64 → physAvail ≤ vg.slotBytes), total ≤ maxMmapSlotReqAt vg := by
    intro hpa
    cases vg with
    | gib64 => exact hmax
    | gib2 | gib1 | mib512 | mib256 | mib64 =>
      have hsb := hpa (by decide)
      by_cases hlt : total < Pure.MMAP_THRESHOLD
      · unfold Pure.MMAP_THRESHOLD at hlt
        simp only [maxMmapSlotReqAt_gib2, maxMmapSlotReqAt_gib1, maxMmapSlotReqAt_mib512,
          maxMmapSlotReqAt_mib256, maxMmapSlotReqAt_mib64] <;> omega
      · have hpc_ge : total + 16384 ≤ Pure.mallocPhysCost total := by
          unfold Pure.mallocPhysCost
          simp only [hlt, ↓reduceIte]
          have := AtomSep.Pure.le_pageAlignUp (total + 20)
          omega
        simp only [VaGranularity.slotBytes, maxMmapSlotReqAt_gib2, maxMmapSlotReqAt_gib1,
          maxMmapSlotReqAt_mib512, maxMmapSlotReqAt_mib256, maxMmapSlotReqAt_mib64] at hsb ⊢ <;>
          omega
  by_cases hgib64 : vg = .gib64
  · subst hgib64
    have hok := calloc_full_pq_sym_ok_at (vg := .gib64) (P := P) (Q := Q) (γ := γ)
      hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
      hslot (fun st st' newG pe se req pr sr hge hle => hmmap st st' newG pe se req pr sr hge hle)
      hmeta_guard
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hok
    dsimp only [callocStepSpec, callocNonOomSpec, maxMmapSlotReqAt]
    have hp : 1 ≤ total ∧ total ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail :=
      ⟨h1, hmax, hpcost, hscost⟩
    sep_frame
  · have hex_pa : MallocngHeapPAt vg P γ pl physAvail slotsAvail ⊢
        (⌜physAvail ≤ vg.slotBytes⌝ ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail) := by
      unfold MallocngHeapPAt
      refine sepExists_elim fun st => sepExists_elim fun pe =>
        sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
      refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
      refine pure_sepConj_intro_left (hP_slot hgib64 st pe se hinv hcap hP) ?_
      refine Entails.trans ?_ (sepExists_intro _ st)
      refine Entails.trans ?_ (sepExists_intro _ pe)
      refine Entails.trans ?_ (sepExists_intro _ se)
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      exact pure_sepConj_intro_left ⟨hinv, hcap, hP⟩ Entails.rfl
    refine Reaches.assert_pure (φ := physAvail ≤ vg.slotBytes)
      (Entails.trans (Q := MallocngHeapPAt vg P γ pl physAvail slotsAvail) (by sep_frame)
        (Entails.trans hex_pa (by sep_frame))) fun hpa => ?_
    have hmax_vg : total ≤ maxMmapSlotReqAt vg := hle_slot (fun _ => hpa)
    have hok := calloc_full_pq_sym_ok_at (vg := vg) (P := P) (Q := Q) (γ := γ)
      hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
      hslot
      (fun st st' newG pe se req pr sr hge hle =>
        hmmap st st' newG pe se req pr sr hge
          (Nat.le_trans hle (by
            cases vg <;> simp [maxMmapSlotReqAt, Pure.MAX_MALLOC_REQ] at hgib64 ⊢ <;> omega)))
      hmeta_guard
      (fun tot st pe se hge _ hpc hsc hinv hcap hP => by
        have hpa' := hP_slot hgib64 st pe se hinv hcap hP
        have hpg_le : Arm64.pageAlignUp (tot + 20) ≤ vg.slotBytes := by
          have hcost : Pure.mallocPhysCost tot = Arm64.pageAlignUp (tot + 20) + 16384 := by
            unfold Pure.mallocPhysCost; simp [Nat.not_lt.mpr hge]; rfl
          omega
        have hsl_ge : 12 ≤ slotsAvail + se := by
          have hcs : Pure.mallocSlotsCost tot = 12 := by
            unfold Pure.mallocSlotsCost; simp [Nat.not_lt.mpr hge]
          omega
        cases vg <;>
          simp [largeVaReserveGuardAt, VaGranularity.slotBytes, VaGranularity.maxVmaBytes] at hgib64 hpg_le ⊢ <;>
          omega)
      rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hok
    dsimp only [callocStepSpec, callocNonOomSpec]
    have hp : 1 ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧
        Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail :=
      ⟨h1, hmax_vg, hpcost, hscost⟩
    sep_frame

/-- Granularity-generic (`vg : VaGranularity`, covering `.gib2` and `.gib64`) full-range zeroed
    `calloc` contract over `MallocngHeapAt vg γ pl` (`1 ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`,
    strong `malloc_allzeropAtom`). -/
theorem calloc_full_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (total : Nat),
      Pure.MMAP_THRESHOLD ≤ total → total ≤ maxMmapSlotReqAt vg →
      Pure.mallocPhysCost total ≤ physAvail → Pure.mallocSlotsCost total ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (total + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        (maxMmapSlotReqAt vg) physAvail slotsAvail 4928) := by
  have h0 := calloc_full_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
    (fun total _ _ _ hge hhi hpc hsc _ _ _ =>
      largeVaReserveGuardAt_mono (hva_guard total hge hhi hpc hsc) (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocStepSpec_self] at h0
  exact h0

/-- Alias for `calloc_full_sym_ok_at` (`vg : VaGranularity`, covering `.gib2` and `.gib64`). -/
abbrev calloc_full_ok_at := @calloc_full_sym_ok_at

/-- `.gib64` full-range zeroed `calloc` contract over `MallocngHeap γ pl`
    (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`, `stackNeed := 4928`, strong `malloc_allzeropAtom`). -/
theorem calloc_full_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ)
        Pure.MAX_MALLOC_REQ physAvail slotsAvail 4928) := by
  simpa only [MallocngHeapAt_gib64, maxMmapSlotReqAt] using
    calloc_full_sym_ok_at (vg := .gib64) hpl hplExt deps.toAtGib64 hctx
      hcode_calloc hcode_allzerop hmemset physAvail slotsAvail

/-- Alias for `calloc_full_sym_ok` (`.gib64`). -/
abbrev calloc_full_ok := @calloc_full_sym_ok

end VerifiedLibraries.Mallocng

end
