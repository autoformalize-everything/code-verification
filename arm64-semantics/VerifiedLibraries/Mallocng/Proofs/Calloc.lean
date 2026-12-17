/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Allzerop
import VerifiedLibraries.Mallocng.Proofs.CallocClear
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers

/-!
# Verification of `calloc` (`VerifiedLibraries.Mallocng.Proofs.Calloc`)

Verifies `callocAtom` (`⟨"mallocng_calloc", 4⟩`, exporting `"calloc"`) end-to-end via ProofLib V4
(`CallocClear.calloc_v4_driver`) across:
1. Overflow-checked 64-bit multiplication (`cbz x1`, `umulh x2, x0, x1`, `cbnz x2`, `mul x19, x1, x0`),
2. Delegation to `malloc(nmemb * sz)` (`0x20: bl malloc`) and non-null check (`0x28: cbz x0`),
3. Verification that `__malloc_replaced == 0` (`0x2c .. 0x34`),
4. Call to `__malloc_allzerop(ptr)` (`0xac: bl __malloc_allzerop`) returning `0#64` (either via
   strong `malloc_allzeropAtom` for non-trimmed slotted groups or via weak
   `mallocng_calloc_malloc_allzeropAtom` up to `Pure.MAX_MALLOC_REQ`) or `1#64` (freshly `mmap`-ed
   trimmed single-slot groups),
5. Zero-fill (`0x38 .. 0xdc`, proved in `CallocClear.lean`) across both the `1 .. 4095` tail-call
   fast path and the `≥ 4096` multi-page `mal0_clear` backward scan loop.

Exports `callocNonOomSpec`, `callocStepSpec`, open-state `calloc_open_sym_ok_at`, predicate-stepping
`calloc_pq_sym_ok_at`, granularity-generic `calloc_ok_at` (`vg : VaGranularity`, covering `.gib2`
and `.gib64`), `.gib64` `@[fn_spec "calloc"] calloc_sym_ok` / `calloc_ok`, and weak-stub full-range
`calloc_weak_stub_pq_sym_ok_at` / `calloc_weak_stub_ok_at` / `calloc_weak_stub_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. AAPCS64 `calloc` Specifications -/

/-- Exact stack budget (`48` frame bytes + `4880` `malloc` budget) required by `callocAtom`. -/
abbrev CALLOC_STACK_NEED : Nat := 4928

/-- Non-OOM AAPCS64 `calloc(nmemb, sz)` contract returning a 16-byte-aligned zero-filled buffer
    of `total := nmemb * sz` bytes (`1 ≤ total ≤ maxReq`). -/
@[expose] def callocNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧
      total ≤ maxReq ∧
      Pure.mallocPhysCost total ≤ physAvail ∧
      Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + total ≤ USER_VA_LIMIT ∧
      ptr.toNat + total ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate total 0#8) ∗
    block ptr total ∗
    heap (physAvail - Pure.mallocPhysCost total)
      (slotsAvail - Pure.mallocSlotsCost total)

#derive_abi_frames callocNonOomSpec

/-- State-predicate-stepping `calloc(nmemb, sz)` contract (`heapIn → heapOut`). -/
@[expose] def callocStepSpec (heapIn heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocNonOomSpec heapIn block maxReq physAvail slotsAvail stackNeed).pre
  post := (callocNonOomSpec heapOut block maxReq physAvail slotsAvail stackNeed).post

@[simp] theorem callocStepSpec_self (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    callocStepSpec heap heap block maxReq physAvail slotsAvail stackNeed =
      callocNonOomSpec heap block maxReq physAvail slotsAvail stackNeed :=
  rfl

#derive_abi_frames callocStepSpec

/-- ID-exposing open-state `AbiSpec` for `calloc(nmemb, sz)` (`1 ≤ total ≤ CALLOC_ALLZEROP_ZERO_MAX`)
    at granularity `vg`. -/
@[expose] def callocOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧
      total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧
      Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧
      metaShiftGuardAt vg st 25⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧
        ptr.toNat + total ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg false total physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlockWithId γ allocId ptr total ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

/-- Open-state `AbiSpec` for `calloc(nmemb, sz)` (`1 ≤ total ≤ CALLOC_ALLZEROP_ZERO_MAX`) at `vg`. -/
@[expose] def callocOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).pre
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧
        ptr.toNat + total ≤ 2 ^ 64 ∧
        SlottedOpenStepAt vg false total physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlock γ ptr total ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames callocOpenIdSpecAt

#derive_abi_frames callocOpenSpecAt

/-- ID-exposing open-state `AbiSpec` for `calloc(nmemb, sz)` across the full slotted range
    `1 ≤ total < Pure.MMAP_THRESHOLD` (`1 .. 131,051`, covering both `mal0_clear` when
    `__malloc_allzerop = 0` and freshly `mmap`-ed trimmed single-slot groups when
    `__malloc_allzerop = 1`) at granularity `vg`. -/
@[expose] def callocSlottedOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧
      total < Pure.MMAP_THRESHOLD ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧
      Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧
      metaShiftGuardAt vg st 25⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).post

/-- Open-state `AbiSpec` for `calloc(nmemb, sz)` across the full slotted range
    `1 ≤ total < Pure.MMAP_THRESHOLD` at `vg`. -/
@[expose] def callocSlottedOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).pre
  post := (callocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).post

#derive_abi_frames callocSlottedOpenIdSpecAt

#derive_abi_frames callocSlottedOpenSpecAt

/-! ## 2. Open-State & Closed `MallocngHeapPAt` / `MallocngHeapAt` Contracts (Strong `__malloc_allzerop`) -/

private theorem cal_mmapOpenHeapSepAt_dup_tpidr {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat} {physBudget slotsBudget : Nat} :
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget := by
  unfold mmapOpenHeapSepAt allocMetaStateSepAt
  refine Entails.trans (Q := ErrnoOwn ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun tp => by sep_perm

private theorem cal_mallocngHeapPAt_dup_tpidr {vg : VaGranularity} {P : HeapStatePred}
    {γ : GName} {pl : LinkPlacement} {physAvail slotsAvail : Nat} :
    MallocngHeapPAt vg P γ pl physAvail slotsAvail ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗
        MallocngHeapPAt vg P γ pl physAvail slotsAvail := by
  unfold MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (Q := ErrnoOwn ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun tp => ?_
  rw [sepConj_assoc]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left hp (by sep_perm)

/-- Atom-level ID-exposing open-state `AbiCallOk` for `callocAtom` across the full slotted range
    `1 ≤ nmemb * sz < Pure.MMAP_THRESHOLD` (`1 .. 131,051`). -/
theorem calloc_slotted_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr callocAtom.id) ctx
      (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  let mAbi := mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget 4880 false
  let mSpec := abi1ToV4Spec mAbi
  have hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx mAbi :=
    malloc_wrap_sym_ok hpl hcode_wrap
      (libc_malloc_impl_slotted_zero_id_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget 4880 false (by decide))
  have hm_fn := fnSpecAt_abi1ToV4Spec (stackNeed := 4880) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hm_ok
  let azCalls : ProofLib.V4.V4CallSpec SepProp → Prop := fun spec =>
    ∃ (st'' : Pure.MallocngState) (allocId : Nat) (ptr : BitVec 64) (total physRem slotsRem : Nat),
      spec = abi1ToV4Spec (mallocAllzeropOpenSpecAt vg γ pl st'' retiredIds allocId ptr total physRem slotsRem)
  refine calloc_v4_driver hcode_calloc hpl.sym_malloc_replaced hplExt.ndef_allzerop
    hplExt.ven_calloc_malloc hplExt.ven_calloc_memset1 hplExt.ven_calloc_allzerop hplExt.ven_calloc_memset2
    (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [callocSlottedOpenIdSpecAt]
      refine pure_sepConj_elim_left fun hp => ?_
      refine Entails.trans cal_mmapOpenHeapSepAt_dup_tpidr (sepExists_mono fun tp => ?_)
      exact sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    (fun rb rb1 rb2 hx => by
      dsimp only [callocSlottedOpenIdSpecAt, callocOpenIdSpecAt]; rw [hx]; exact Entails.rfl)
    mSpec hm_fn (fun t => abi1ToV4Spec_post_other mAbi [.int .w64 t])
    azCalls
    (fun spec ⟨st'', allocId, ptr, total, physRem, slotsRem, hspec⟩ => by
      subst hspec
      exact fnSpecAt_abi1ToV4Spec (stackNeed := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (malloc_allzerop_open_sym_ok_at hpl hplExt hcode_allzerop hsc_ro
          st'' retiredIds allocId ptr total physRem slotsRem))
    (fun spec => spec = memsetFlexV4Spec)
    (fun spec hspec => by subst hspec; exact memsetFlexV4Spec_fnSpecAt hmemset)
    (fun rb0 => by
      dsimp only [callocSlottedOpenIdSpecAt, mSpec, abi1ToV4Spec, mAbi,
        mallocImplSlottedOpenIdZeroSpecAt, mallocImplSlottedOpenIdSpecAt]
      refine pure_sepConj_elim_left fun ⟨h1, hlt_mmap, hinv, hpc, hsc, hcap, hmg⟩ => ?_
      have hlt64 : rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64 := by
        unfold Pure.MMAP_THRESHOLD at hlt_mmap; omega
      have htn : (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat = rb0.x0.toNat * rb0.x1.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      change _ ⊢ ⌜1 ≤ rb0.x0.toNat * rb0.x1.toNat ∧ rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64⌝ ∗
        (⌜1 ≤ (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat ∧ _⌝ ∗ _)
      rw [htn]
      exact pure_sepConj_intro_left ⟨h1, hlt64⟩
        (pure_sepConj_intro_left ⟨h1, hlt_mmap, hinv, hpc, hsc, hcap, hmg⟩ Entails.rfl))
    fun tp rb0 ab ptr h1 hlt64 => ?_
  let total := rb0.x0.toNat * rb0.x1.toNat
  have htn : (BitVec.ofNat 64 total).toNat = total := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  dsimp only [mSpec, abi1ToV4Spec, mAbi, mallocImplSlottedOpenIdZeroSpecAt]
  change (∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat) (isZero : Bool), _) ⊢ _
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem =>
      sepExists_elim fun isZero => ?_
  rw [htn]
  refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep_id, htrim_eq⟩ => ?_
  refine pure_sepConj_intro_left hptr_nz ?_
  have hinv'' : Pure.MallocngStateInv st'' := hstep_id.1
  let azAbi := mallocAllzeropOpenSpecAt vg γ pl st'' retiredIds allocId ptr total physRem slotsRem
  let azSpec := abi1ToV4Spec azAbi
  have hAzCall : azCalls azSpec := ⟨st'', allocId, ptr, total, physRem, slotsRem, rfl⟩
  let R_mid : SepProp :=
    MallocngBlockWithId γ allocId ptr total ∗
    ghostNatMapAuth γ st''.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st'' ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    brkOwn st''.brkStart st''.brkCur ∗ ErrnoOwn ∗
    protNoneRange st''.availMetaAreaBrk (4096 * st''.availMetaAreas) ∗
    sepList (metaAreaSep st''.secret) st''.metaAreas ∗
    sepList (freeMetaNodeSep st''.freeMetaRing) st''.freeMetaRing.zipIdx ∗
    physMem physRem ∗ vaSlotsAt vg slotsRem ∗
    sepList (groupSepAt vg) st''.groups
  let R_out : SepProp :=
    MallocngBlockWithId γ allocId ptr total ∗
    mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
  have hAzPre :
      (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
      (azSpec.pre [.int .w64 ptr] ∗ emp) := by
    rw [sepConj_emp]
    dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropOpenSpecAt, R_mid]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_az : ptr = ptr ∧ Pure.MallocngStateInv st'' := ⟨rfl, hinv''⟩
    sep_frame
  have hFoldPost :
      (ptsTo ptr .full (List.replicate total 0#8) ∗ R_out) ⊢
      |==> (emp ∗ (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928).post
        rb0 { ({} : MachineRegs) with x0 := ptr }) := by
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    dsimp only [callocSlottedOpenIdSpecAt, callocOpenIdSpecAt, R_out]
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ st'')
    refine Entails.trans ?_ (sepExists_intro _ physRem)
    refine Entails.trans ?_ (sepExists_intro _ slotsRem)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep_id⟩ Entails.rfl
  cases isZero
  · -- `isZero = false`: `__malloc_allzerop(ptr) = 0#64`, zero via `mal0_clear`.
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans
      (Q := ptsToUninit ptr total ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
      (by
        dsimp only [R_mid]; unfold mmapOpenHeapSepAt allocMetaStateSepAt; sep_frame)
      (calloc_after_malloc_zero_v4 (pl := pl) (azSpec := azSpec) (F_az := emp) (R_mid := R_mid) (R_out := R_out)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, hAzCall⟩)) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        h1 hlt64 hptr_nz hptr_64 hAzPre
        (fun rv => by
          dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropOpenSpecAt, R_out]
          rw [sepConj_emp]
          refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
            sepExists_elim fun idx => sepExists_elim fun hidx => sepExists_elim fun off => ?_
          refine pure_sepConj_elim_left fun ⟨hsl, hx0_az⟩ => ?_
          obtain ⟨hsc48, htr_f⟩ := htrim_eq hgPos hidx hsl
          have hz : allzeropGroupResult (st''.groups[gPos]'hgPos) = 0#64 := by
            rw [allzeropGroupResult_eq_of_sc_lt48 hsc48, htr_f]; rfl
          exact pure_sepConj_intro_left (hx0_az.trans hz) Entails.rfl)
        (abi1ToV4Spec_post_other azAbi [.int .w64 ptr])
        hFoldPost)
  · -- `isZero = true`: freshly `mmap`-ed trimmed single-slot group, `__malloc_allzerop(ptr) = 1#64`.
    simp only [↓reduceIte]
    refine Entails.trans
      (Q := ptsTo ptr .full (List.replicate total 0#8) ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
      (by
        dsimp only [R_mid]; unfold mmapOpenHeapSepAt allocMetaStateSepAt; sep_frame)
      (calloc_after_malloc_one_v4 (pl := pl) (azSpec := azSpec) (F_az := emp) (R_mid := R_mid) (R_out := R_out)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, hAzCall⟩)) hAzPre
        (fun rv => by
          dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropOpenSpecAt, R_out]
          rw [sepConj_emp]
          refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
            sepExists_elim fun idx => sepExists_elim fun hidx => sepExists_elim fun off => ?_
          refine pure_sepConj_elim_left fun ⟨hsl, hx0_az⟩ => ?_
          obtain ⟨hsc48, htr_t⟩ := htrim_eq hgPos hidx hsl
          have h1z : allzeropGroupResult (st''.groups[gPos]'hgPos) = 1#64 := by
            rw [allzeropGroupResult_eq_of_sc_lt48 hsc48, htr_t]; rfl
          exact pure_sepConj_intro_left (hx0_az.trans h1z) Entails.rfl)
        (abi1ToV4Spec_post_other azAbi [.int .w64 ptr])
        hFoldPost)

/-- Symbol-level ID-exposing open-state `AbiCallOk` for `calloc` across the full slotted range
    `1 ≤ nmemb * sz < Pure.MMAP_THRESHOLD` (`1 .. 131,051`). -/
theorem calloc_slotted_open_id_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  rw [hplExt.sym_calloc]
  exact calloc_slotted_open_id_atom_ok_at hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds physBudget slotsBudget

/-- Symbol-level open-state `AbiCallOk` for `calloc` across the full slotted range
    `1 ≤ nmemb * sz < Pure.MMAP_THRESHOLD` at `vg`. -/
theorem calloc_slotted_open_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  have hid := calloc_slotted_open_id_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds physBudget slotsBudget
  refine AbiCallOk.conseq
    (spec := callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (spec' := callocSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun rb rb' => ?_) hid
  dsimp only [callocSlottedOpenIdSpecAt, callocSlottedOpenSpecAt, callocOpenIdSpecAt, callocOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep_id⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨hnz, h16, hva, h64, hstep_id.to_step⟩
    (sepConj_mono_right _ (sepConj_mono_left _ (MallocngBlockWithId_to_block (allocId := allocId))))

/-- Closed `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` contract for `calloc` across the full
    slotted range `1 ≤ nmemb * sz ≤ Pure.MMAP_THRESHOLD - 1` (`1 .. 131,051`). -/
theorem calloc_slotted_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
        (MallocngBlock γ) (Pure.MMAP_THRESHOLD - 1) physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocStepSpec, callocNonOomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ Pure.MMAP_THRESHOLD - 1 ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  have hlt_mmap : total < Pure.MMAP_THRESHOLD := by
    unfold Pure.MMAP_THRESHOLD at hmax ⊢; omega
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := calloc_slotted_open_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds (physAvail + pe) (slotsAvail + se) rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [callocSlottedOpenSpecAt, callocSlottedOpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : 1 ≤ total ∧ total < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost total ≤ physAvail + pe ∧ Pure.mallocSlotsCost total ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 25 :=
      ⟨h1, hlt_mmap, hinv, by omega, by omega, by omega, hmeta_guard st pe se hinv hcap hP⟩
    sep_frame
  · intro retPc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [callocSlottedOpenSpecAt, callocOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost h1 hlt_mmap hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc total hlt_mmap
    dsimp only [total] at hpcost hscost hneed_p hneed_s
    let pa' := physAvail - Pure.mallocPhysCost (rb0.x0.toNat * rb0.x1.toNat)
    let sa' := slotsAvail - Pure.mallocSlotsCost (rb0.x0.toNat * rb0.x1.toNat)
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
    have hQ'' := hslot st st'' pe se total physRem slotsRem h1 hlt_mmap hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
        MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Granularity-generic (`vg : VaGranularity`) closed `calloc` contract over `MallocngHeapAt vg γ pl`
    covering the full slotted range `1 ≤ nmemb * sz ≤ Pure.MMAP_THRESHOLD - 1`. -/
theorem calloc_slotted_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        (Pure.MMAP_THRESHOLD - 1) physAvail slotsAvail 4928) := by
  have h0 := calloc_slotted_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocStepSpec_self] at h0
  exact h0

/-- Atom-level ID-exposing open-state `AbiCallOk` for `callocAtom` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`). -/
theorem calloc_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr callocAtom.id) ctx
      (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  refine AbiCallOk.conseq
    (spec := callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (spec' := callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (calloc_slotted_open_id_atom_ok_at hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
      st retiredIds physBudget slotsBudget)
  dsimp only [callocSlottedOpenIdSpecAt, callocOpenIdSpecAt]
  refine pure_sepConj_elim_left fun ⟨h1, hmax, hinv, hpc, hsc, hcap, hmg⟩ => ?_
  have hlt : rb.x0.toNat * rb.x1.toNat < Pure.MMAP_THRESHOLD := by
    unfold CALLOC_ALLZEROP_ZERO_MAX at hmax; unfold Pure.MMAP_THRESHOLD; omega
  exact pure_sepConj_intro_left ⟨h1, hlt, hinv, hpc, hsc, hcap, hmg⟩ Entails.rfl

/-- Symbol-level ID-exposing open-state `AbiCallOk` for `calloc` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`). -/
theorem calloc_open_id_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  rw [hplExt.sym_calloc]
  exact calloc_open_id_atom_ok_at hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds physBudget slotsBudget

/-- Symbol-level open-state `AbiCallOk` for `calloc` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`) at `vg`. -/
theorem calloc_open_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hid := calloc_open_id_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset st retiredIds physBudget slotsBudget
    rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_post ?_ hid
  intro retPc
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [callocOpenIdSpecAt, callocOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep_id⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨hnz, h16, hva, h64, hstep_id.to_step⟩
    (sepConj_mono_right _ (sepConj_mono_left _ (MallocngBlockWithId_to_block (allocId := allocId))))

/-- Closed `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` contract for `calloc`
    (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`, covering `.gib2` and `.gib64`). -/
theorem calloc_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
      1 ≤ req → req ≤ CALLOC_ALLZEROP_ZERO_MAX →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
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
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocStepSpec, callocNonOomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  have hlt_mmap : total < Pure.MMAP_THRESHOLD := by
    unfold CALLOC_ALLZEROP_ZERO_MAX at hmax; unfold Pure.MMAP_THRESHOLD; omega
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := calloc_open_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds (physAvail + pe) (slotsAvail + se) rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [callocOpenSpecAt, callocOpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : 1 ≤ total ∧ total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost total ≤ physAvail + pe ∧ Pure.mallocSlotsCost total ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 25 :=
      ⟨h1, hmax, hinv, by omega, by omega, by omega, hmeta_guard st pe se hinv hcap hP⟩
    sep_frame
  · intro retPc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [callocOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost h1 hlt_mmap hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc total hlt_mmap
    dsimp only [total] at hpcost hscost hneed_p hneed_s
    let pa' := physAvail - Pure.mallocPhysCost (rb0.x0.toNat * rb0.x1.toNat)
    let sa' := slotsAvail - Pure.mallocSlotsCost (rb0.x0.toNat * rb0.x1.toNat)
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
    have hQ'' := hslot st st'' pe se total physRem slotsRem h1 hmax hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
        MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Granularity-generic (`vg : VaGranularity`, covering `.gib2` and `.gib64`) closed `calloc`
    contract over `MallocngHeapAt vg γ pl` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`). -/
theorem calloc_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail 4928) := by
  have h0 := calloc_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocStepSpec_self] at h0
  exact h0

/-- Alias for `calloc_sym_ok_at` (`vg : VaGranularity`, covering `.gib2` and `.gib64`). -/
abbrev calloc_ok_at := @calloc_sym_ok_at

/-- `.gib64` symbol-level `@[fn_spec "calloc"]` contract (`callocNonOomSpec`, `stackNeed := 4928`). -/
@[fn_spec "calloc"]
theorem calloc_sym_ok {onExit : ProcessOutcome → Prop}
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
        CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail 4928) := by
  simpa only [MallocngHeapAt_gib64] using
    calloc_sym_ok_at (vg := .gib64) hpl hplExt deps.toAtGib64 hctx
      hcode_calloc hcode_allzerop hmemset physAvail slotsAvail

/-- Alias for `calloc_sym_ok` (`.gib64`). -/
abbrev calloc_ok := @calloc_sym_ok

/-! ## 4. Full-Range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`) Contracts with Weak `allzerop` Stub -/

/-- Full-range (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`) `MallocngHeapPAt vg P → Q` contract when
    `__malloc_allzerop` resolves to the weak stub `mallocng_calloc_malloc_allzeropAtom`. -/
theorem calloc_weak_stub_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hsym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id)
    (hsym_allzerop :
      pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_weak_az : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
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
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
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
    (hva_guard : ∀ (req : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) (maxMallocReqAt vg) physAvail slotsAvail 4928) := by
  rw [hsym_calloc]
  let mAbi := mallocStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
    (MallocngBlock γ) physAvail slotsAvail 4880
  let mSpec := abi1ToV4Spec mAbi
  have hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx mAbi :=
    malloc_pq_sym_ok_at hpl deps hctx physAvail slotsAvail hslot hmmap hmeta_guard hva_guard
  have hm_fn := fnSpecAt_abi1ToV4Spec (stackNeed := 4880) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hm_ok
  let azCalls : ProofLib.V4.V4CallSpec SepProp → Prop := fun spec =>
    ∃ (ptr : BitVec 64) (total pa' sa' : Nat),
      spec = abi1ToV4Spec (mallocAllzeropZeroSpec (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) ptr total pa' sa')
  refine calloc_v4_driver hcode_calloc hpl.sym_malloc_replaced hndef_allzerop
    hven_malloc hven_memset1 hven_allzerop hven_memset2
    (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
      (MallocngBlock γ) (maxMallocReqAt vg) physAvail slotsAvail 4928)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [callocStepSpec, callocNonOomSpec]
      refine pure_sepConj_elim_left fun hp => ?_
      refine Entails.trans cal_mallocngHeapPAt_dup_tpidr (sepExists_mono fun tp => ?_)
      exact sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    (fun rb rb1 rb2 hx => by
      dsimp only [callocStepSpec, callocNonOomSpec]; rw [hx]; exact Entails.rfl)
    mSpec hm_fn (fun t => abi1ToV4Spec_post_other mAbi [.int .w64 t])
    azCalls
    (fun spec ⟨ptr, total, pa', sa', hspec⟩ => by
      subst hspec
      exact fnSpecAt_abi1ToV4Spec (stackNeed := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (mallocng_calloc_malloc_allzerop_sym_ok (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ)
          ptr total pa' sa' hsym_allzerop hcode_weak_az))
    (fun spec => spec = memsetFlexV4Spec)
    (fun spec hspec => by subst hspec; exact memsetFlexV4Spec_fnSpecAt hmemset)
    (fun rb0 => by
      dsimp only [callocStepSpec, callocNonOomSpec, mSpec, abi1ToV4Spec, mAbi,
        mallocStepSpecAt, mallocNonOomSpecAt, mallocNonOomSpec]
      refine pure_sepConj_elim_left fun ⟨h1, hmax, hpc, hsc⟩ => ?_
      have hmax_top : rb0.x0.toNat * rb0.x1.toNat ≤ Pure.MAX_MALLOC_REQ :=
        Nat.le_trans hmax (maxMallocReqAt_le vg)
      have hlt64 : rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64 := by
        have : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
        omega
      have htn : (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat = rb0.x0.toNat * rb0.x1.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      change _ ⊢ ⌜1 ≤ rb0.x0.toNat * rb0.x1.toNat ∧ rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64⌝ ∗
        (⌜1 ≤ (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat ∧ _⌝ ∗ _)
      rw [htn]
      exact pure_sepConj_intro_left ⟨h1, hlt64⟩
        (pure_sepConj_intro_left ⟨h1, hmax, hpc, hsc⟩ Entails.rfl))
    fun tp rb0 ab ptr h1 hlt64 => ?_
  let total := rb0.x0.toNat * rb0.x1.toNat
  let pa' := physAvail - Pure.mallocPhysCost total
  let sa' := slotsAvail - Pure.mallocSlotsCost total
  have htn : (BitVec.ofNat 64 total).toNat = total := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  dsimp only [mSpec, abi1ToV4Spec, mAbi, mallocStepSpecAt, mallocNonOomSpecAt, mallocNonOomSpec]
  change (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
    ptr.toNat + (BitVec.ofNat 64 total).toNat ≤ USER_VA_LIMIT ∧
    ptr.toNat + (BitVec.ofNat 64 total).toNat ≤ 2 ^ 64⌝ ∗ _) ⊢ _
  rw [htn]
  refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ => ?_
  refine pure_sepConj_intro_left hptr_nz ?_
  unfold MallocngHeapPAt
  simp only [sepExists_sepConj_right]
  refine sepExists_elim fun stQ => sepExists_elim fun peQ =>
    sepExists_elim fun seQ => sepExists_elim fun retiredIdsQ => ?_
  refine Entails.trans
    (Q := ⌜Pure.MallocngStateInv stQ ∧
      4096 * stQ.metaAreas.length + (stQ.groups.map Pure.GroupDesc.physBytes).sum +
        pa' + peQ ≤ maxHeapPhysInit vg ∧
      Q stQ pa' peQ sa' seQ⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hinvQ, hcapQ, hQ⟩ => ?_)
  let azAbi := mallocAllzeropZeroSpec (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) ptr total pa' sa'
  let azSpec := abi1ToV4Spec azAbi
  have hAzCall : azCalls azSpec := ⟨ptr, total, pa', sa', rfl⟩
  let R_mid : SepProp :=
    MallocngBlock γ ptr total ∗
    ghostNatMapAuth γ stQ.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stQ ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
    protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
    sepList (metaAreaSep stQ.secret) stQ.metaAreas ∗
    sepList (freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
    sepList (groupSepAt vg) stQ.groups ∗
    physMem (pa' + peQ) ∗ vaSlotsAt vg (sa' + seQ)
  let R_out : SepProp :=
    MallocngBlock γ ptr total ∗ MallocngHeapPAt vg Q γ pl pa' sa'
  refine Entails.trans
    (Q := ptsToUninit ptr total ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
    (by dsimp only [R_mid]; sep_perm)
    (calloc_after_malloc_zero_v4 (pl := pl) (azSpec := azSpec) (F_az := emp) (R_mid := R_mid) (R_out := R_out)
      rfl (Or.inr (Or.inl ⟨rfl, rfl, hAzCall⟩)) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      h1 hlt64 hptr_nz hptr_64
      (by
        rw [sepConj_emp]
        dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropZeroSpec, R_mid]
        have hfoldQ :
            (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
              ghostNatMapAuth γ stQ.allocTable ∗
              sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
              mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stQ ∗
              ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
              brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
              protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
              sepList (metaAreaSep stQ.secret) stQ.metaAreas ∗
              sepList (freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
              sepList (groupSepAt vg) stQ.groups ∗
              physMem (pa' + peQ) ∗ vaSlotsAt vg (sa' + seQ)) ⊢
            MallocngHeapPAt vg Q γ pl pa' sa' := by
          refine Entails.trans ?_ (mmapOpenHeapSepAt_to_heapPAt (retiredIds := retiredIdsQ) hinvQ hcapQ hQ)
          unfold mmapOpenHeapSepAt allocMetaStateSepAt
          sep_frame
        refine Entails.trans (Q := MallocngBlock γ ptr total ∗ _) (by sep_perm) ?_
        exact pure_sepConj_intro_left rfl (sepConj_mono_right _ hfoldQ))
      (fun rv => by
        dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropZeroSpec, R_out]
        rw [sepConj_emp]
        exact Entails.rfl)
      (abi1ToV4Spec_post_other azAbi [.int .w64 ptr])
      (by
        refine Entails.trans ?_ (bupd_intro _)
        rw [emp_sepConj]
        dsimp only [callocStepSpec, callocNonOomSpec, R_out]
        exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ Entails.rfl))

/-- Granularity-generic (`vg : VaGranularity`) full-range (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`)
    `calloc` contract when linked with weak `mallocng_calloc_malloc_allzeropAtom`. -/
theorem calloc_weak_stub_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hsym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id)
    (hsym_allzerop :
      pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_weak_az : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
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
    (hva_guard : ∀ (req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        (maxMallocReqAt vg) physAvail slotsAvail 4928) := by
  have h0 := calloc_weak_stub_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hsym_calloc hsym_allzerop hndef_allzerop hven_malloc hven_memset1 hven_allzerop hven_memset2
    deps hctx hcode_calloc hcode_weak_az hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
    (fun req _ _ _ hge hhi hpc hsc _ _ _ =>
      largeVaReserveGuardAt_mono (hva_guard req hge hhi hpc hsc) (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocStepSpec_self] at h0
  exact h0

/-- `.gib64` full-range (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`) `calloc` contract when linked
    with weak `mallocng_calloc_malloc_allzeropAtom`. -/
theorem calloc_weak_stub_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hsym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id)
    (hsym_allzerop :
      pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_weak_az : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ)
        Pure.MAX_MALLOC_REQ physAvail slotsAvail 4928) := by
  simpa only [MallocngHeapAt_gib64, maxMallocReqAt_gib64] using
    calloc_weak_stub_ok_at (vg := .gib64) hpl hsym_calloc hsym_allzerop hndef_allzerop
      hven_malloc hven_memset1 hven_allzerop hven_memset2
      deps.toAtGib64 hctx hcode_calloc hcode_weak_az hmemset physAvail slotsAvail

end VerifiedLibraries.Mallocng

end
