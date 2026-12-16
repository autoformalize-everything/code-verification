/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64ErasedSteps

/-!
# `__libc_realloc` Out-of-Place Fallback (`blk 34 -> blk 35 -> blk 36`) (`ReallocFallback`)

Verifies the allocate-copy-free fallback path of `libc_realloc_l2` using ProofLib V4:
1. `reassemble_heap_and_block_p_at`: folds an exposed active `.userAlloc` slot, group, and heap
   ownership back into `MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail`.
2. `mallocStepSpec`, `mallocStepSpecAt`, `mallocReqStepSpec`, and `freeBlockStepSpec`: shared
   predicate-stepping `AbiSpec` bundles for `malloc` and `free`.
3. `freeBlockVecPrefixSpec` / `freeBlockVecPrefix_ok`: demotes a `Vec`-shaped buffer via
   `Reaches.bupd_left` before invoking `__libc_free`.
4. `wp_realloc_fallback_34_core_pqr_at` & `wp_realloc_fallback_34_pqr_at`: V4 `wpBlockTerm`
   proof of `blk 34 -> blk 35 -> blk 36` (`__libc_malloc_impl` + `memcpy` + `__libc_free`).
-/

set_option autoImplicit false

public section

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
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Mallocng.ReallocV4

private theorem transR_fb {P Q R : SepProp} (h2 : Q ⊢ R) (h1 : P ⊢ Q) : P ⊢ R :=
  Entails.trans h1 h2

private theorem bupd_left_fb {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

/-! ## 1. Heap & Block Reassembly -/

/-- Reassembles an exposed `.userAlloc` slot, group, and heap state into
    `MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail`. -/
theorem reassemble_heap_and_block_p_at {vg : VaGranularity} {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail) := by
  intro g remSlack offset16
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + oldReq) = ptr + BitVec.ofNat 64 oldReq := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep
    dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + oldReq)) (idx * (g.stride / 16)) off
    dsimp only at hexp
    rw [← hptr] at hexp
    rw [hexp, hpEnd, sepConj_assoc]
  have hgrp_eq : groupSepAt vg g =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
       groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
       sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g) := by
    rw [groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]
    ac_rfl
  have hgrps_eq : sepList (groupSepAt vg) st.groups =
      (groupSepAt vg g ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) :=
    sepList_extract (groupSepAt vg) st.groups gPos hgPos
  have hblk : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ⊢
      MallocngBlock γ ptr oldReq := by
    unfold MallocngBlock
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ info)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ Entails.rfl
  have hheap :
      (ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList (groupSepAt vg) st.groups ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
      MallocngHeapPAt vg P γ pl physAvail slotsAvail := by
    unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ physExtra)
    refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    exact pure_sepConj_intro_left ⟨hinv, hcap, hP⟩ (by sep_frame)
  have hboth := sepConj_mono hblk hheap
  rw [hgrps_eq, hgrp_eq] at hboth
  exact transR_fb hboth (by sep_frame)

theorem reassemble_heap_and_block_at {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeapAt vg γ pl physAvail slotsAvail) := by
  intro g remSlack offset16; rw [← MallocngHeapPAt_true_eq]
  exact reassemble_heap_and_block_p_at hinv hcap trivial hgPos hidx hsl hptr hptr_nz hptr_al
    hptr_64 hinfo_ptr hinfo_req

theorem reassemble_heap_and_block_p {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
      sepList groupSep (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeapP P γ pl physAvail slotsAvail) := by
  intro g remSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, MallocngHeapPAt_gib64] using
    reassemble_heap_and_block_p_at (vg := .gib64) hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al
      hptr_64 hinfo_ptr hinfo_req

theorem reassemble_heap_and_block {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
      sepList groupSep (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeap γ pl physAvail slotsAvail) := by
  intro g remSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, MallocngHeapAt_gib64] using
    reassemble_heap_and_block_at (vg := .gib64) hinv hcap hgPos hidx hsl hptr hptr_nz hptr_al
      hptr_64 hinfo_ptr hinfo_req

/-! ## 2. Predicate-Stepping `malloc` / `free` Contracts -/

/-- Non-OOM `malloc(req)` contract stepping heap predicate `heapIn → heapOut`
    (definitionally equal to `mallocNonOomSpec heap` when `heapIn = heapOut = heap`). -/
@[expose] def mallocStepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocNonOomSpec heapIn block physAvail slotsAvail stackNeed).pre
  post := (mallocNonOomSpec heapOut block physAvail slotsAvail stackNeed).post

#derive_abi_frames mallocStepSpec

/-- Granularity-parameterized `malloc(req)` contract stepping `heapIn → heapOut`. -/
@[expose] def mallocStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocNonOomSpecAt vg heapIn block physAvail slotsAvail stackNeed).pre
  post := (mallocNonOomSpecAt vg heapOut block physAvail slotsAvail stackNeed).post

@[simp] theorem mallocStepSpecAt_gib64 (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    mallocStepSpecAt .gib64 heapIn heapOut block physAvail slotsAvail stackNeed =
      mallocStepSpec heapIn heapOut block physAvail slotsAvail stackNeed := rfl

#derive_abi_frames mallocStepSpecAt

/-- Fixed-`req` `malloc(req)` contract stepping `heapIn → heapOut`. -/
@[expose] def mallocReqStepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heapIn physAvail slotsAvail
  post := (mallocNonOomSpec heapOut block physAvail slotsAvail stackNeed).post

#derive_abi_frames mallocReqStepSpec

/-- `free(ptr)` contract for a non-null block `(ptr, req)` stepping `heapIn → heapOut`
    (definitionally equal to `freeBlockBudgetSpec heap` when `heapIn = heapOut = heap`). -/
@[expose] def freeBlockStepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (freeBlockBudgetSpec heapIn block ptr req physAvail slotsAvail stackNeed).pre
  post := (freeBlockBudgetSpec heapOut block ptr req physAvail slotsAvail stackNeed).post

#derive_abi_frames freeBlockStepSpec

/-- `free(ptr)` contract taking a `Vec`-shaped initialized prefix `bs` plus uninit tail,
    demoting it to `ptsToUninit ptr req` via `Reaches.bupd_left`. -/
@[expose] def freeBlockVecPrefixSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (req physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ req ∧ req ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
    block ptr req ∗
    heapIn physAvail slotsAvail
  post := (freeBlockStepSpec heapIn heapOut block ptr req physAvail slotsAvail stackNeed).post

theorem freeBlockVecPrefix_ok {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heapIn heapOut : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {req physAvail slotsAvail stackNeed : Nat}
    (h_free : AbiCallOk onExit entry ctx
      (freeBlockStepSpec heapIn heapOut block ptr req physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx
      (freeBlockVecPrefixSpec heapIn heapOut block ptr bs req physAvail slotsAvail stackNeed) := by
  intro rb0 cap hsp0 hcap
  dsimp only [freeBlockVecPrefixSpec]
  apply Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ req ∧ req ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hnz, hlen, h64⟩
  have hdemote :
      (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length)) ⊢
      |==> ptsToUninit ptr req := by
    refine Entails.trans (bupd_left_fb (ptsTo_uninit_of_full ptr bs)) (bupd_mono ?_)
    rw [← ptsToUninit_add (by omega : bs.length + (req - bs.length) ≤ 2 ^ 64),
      show bs.length + (req - bs.length) = req by omega]
    exact Entails.rfl
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
      (freeBlockStepSpec heapIn heapOut block ptr req physAvail slotsAvail stackNeed).pre rb0) ?_ ?_
  · have hreord :
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
          (⌜rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ req ∧ req ≤ 2 ^ 64⌝ ∗
            ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
            block ptr req ∗ heapIn physAvail slotsAvail)) ⊢
        ((ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length)) ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ block ptr req ∗ heapIn physAvail slotsAvail)) := by
      sep_frame
    refine Entails.trans hreord (Entails.trans (bupd_left_fb hdemote) (bupd_mono ?_))
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    have hp : rb0.x0 = ptr ∧ ptr ≠ 0#64 := ⟨hx0, hnz⟩
    sep_frame
  · exact h_free rb0 cap hsp0 hcap

/-! ## 3. V4 Fallback WP (`blk 34 -> blk 35 -> blk 36`) -/

/-- V4 `wpBlockTerm` proof of the out-of-place fallback path `blk 34 -> blk 35 -> blk 36`
    (`__libc_malloc_impl` + `memcpy` + `__libc_free`), stepping `P → Q → R`. -/
theorem wp_realloc_fallback_34_core_pqr_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {physAvail slotsAvail oldReq newReq : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hR_mono : R.ShiftMono)
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs oldReq)))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hptr_nz : ptr ≠ 0#64) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail) :
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      MallocngBlock γ ptr oldReq ∗
      MallocngHeapPAt vg P γ pl physAvail slotsAvail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets))
      tailPost onExit 34
      [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  have hmax_lt64 : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have ⟨hm_phys, hm_slots, hfb_phys, hfb_slots⟩ :=
    Pure.realloc_fallback_budget_bounds (oldReq := oldReq) hphys_avail hslots_avail
  have hnew_toNat : (BitVec.ofNat 64 newReq).toNat = newReq := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_toNat : (BitVec.ofNat 64 oldReq).toNat = oldReq := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- Step `blk 34`: call `__libc_malloc_impl(newReq)` and branch on `newPtr == 0`
  wp_erased_enter_l2
  wp_erased_pure
  let malSpec := v4SpecOfAbiSpec1 ccMallocImpl cc1_1
    (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
      (MallocngBlock γ) newReq physAvail slotsAvail 4880)
  refine Entails.trans (Q := malSpec.pre _ ∗
      (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq)) ?_
    (wpOps_cons_call_1_erased (spec := malSpec)
      (QPost := fun newPtr =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
        MallocngHeapPAt vg Q γ pl (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq))
      hCallMalloc ?_ ?_ ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    have hPreEq : malSpec.pre [.int .w64 (BitVec.ofNat 64 newReq)] =
        (⌜(BitVec.ofNat 64 newReq).toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mallocPhysCost newReq ≤ physAvail ∧ Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
          MallocngHeapPAt vg P γ pl physAvail slotsAvail) := rfl
    rw [hPreEq, hnew_toNat]
    have hp : newReq = newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost newReq ≤ physAvail ∧ Pure.mallocSlotsCost newReq ≤ slotsAvail :=
      ⟨rfl, hnew_pos, hnew_max, hm_phys, hm_slots⟩
    sep_frame
  · intro newPtr
    simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    dsimp only [malSpec, v4SpecOfAbiSpec1]
    refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
    have hrv : newPtr = rv := by injection hEq with h1; injection h1
    subst hrv
    have hPostEq :
        (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880).post
          (writeCallConvLocs {} cc1_1.argLocs [.int .w64 (BitVec.ofNat 64 newReq)])
          (writeCallConvLocs {} [.x 0] [.int .w64 newPtr]) =
        (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + (BitVec.ofNat 64 newReq).toNat ≤ USER_VA_LIMIT ∧
          newPtr.toNat + (BitVec.ofNat 64 newReq).toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr (BitVec.ofNat 64 newReq).toNat ∗
          MallocngBlock γ newPtr (BitVec.ofNat 64 newReq).toNat ∗
          MallocngHeapPAt vg Q γ pl (physAvail - Pure.mallocPhysCost (BitVec.ofNat 64 newReq).toNat)
            (slotsAvail - Pure.mallocSlotsCost (BitVec.ofNat 64 newReq).toNat)) := rfl
    rw [hPostEq, hnew_toNat]; exact Entails.rfl
  · intro rets hne
    dsimp only [malSpec, v4SpecOfAbiSpec1]
    exact sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => False.elim (hne rv hEq)
  intro newPtr
  refine Entails.trans (show _ ⊢
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      (ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
        MallocngHeapPAt vg Q γ pl (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq) ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq) by sep_frame) ?_
  refine pure_sepConj_elim_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_64⟩ => ?_
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or, beq_iff_eq, hnp_nz, ↓reduceIte]
  -- Step `blk 35`: `memcpy(newPtr, ptr, oldReq)` then `__libc_free(ptr)`
  wp_erased_enter_l2
  wp_erased_pure
  have hsub_old : (ptr + BitVec.ofNat 64 oldReq) - ptr = BitVec.ofNat 64 oldReq := by bv_omega
  have hule_old : (BitVec.ofNat 64 oldReq).ule (BitVec.ofNat 64 newReq) = true := by
    simp only [BitVec.ule, hold_toNat, hnew_toNat, decide_eq_true_iff]; exact hle_grow
  have hsplit_np : ptsToUninit newPtr newReq =
      (ptsToUninit newPtr oldReq ∗ ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) := by
    conv => lhs; rw [show newReq = oldReq + (newReq - oldReq) by omega]
    exact ptsToUninit_add (by omega : oldReq + (newReq - oldReq) ≤ 2 ^ 64)
  let cpSpec := v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs oldReq)
  refine Entails.trans (Q := cpSpec.pre _ ∗
      (ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
        MallocngBlock γ newPtr newReq ∗ MallocngBlock γ ptr oldReq ∗
        MallocngHeapPAt vg Q γ pl (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq))) ?_
    (wpOps_cons_call_1_erased (spec := cpSpec)
      (QPost := fun _ =>
        ptsTo newPtr .full bs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length))
      hCallMemcpy ?_ ?_ ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
      BitVec.zero_or, hsub_old, hule_old, ↓reduceIte]
    have hPreEq : cpSpec.pre [.int .w64 newPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 oldReq)] =
        (⌜bs.length ≤ oldReq ∧ (BitVec.ofNat 64 oldReq).toNat = oldReq ∧
          newPtr.toNat + oldReq ≤ 2 ^ 64 ∧ ptr.toNat + oldReq ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr oldReq ∗ ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) := rfl
    rw [hPreEq, hold_toNat, hsplit_np]
    have hp : bs.length ≤ oldReq ∧ oldReq = oldReq ∧
        newPtr.toNat + oldReq ≤ 2 ^ 64 ∧ ptr.toNat + oldReq ≤ 2 ^ 64 :=
      ⟨hlen_bs, rfl, by omega, hptr_64⟩
    sep_frame
  · intro rv
    simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
      BitVec.zero_or, hsub_old, hule_old, ↓reduceIte]
    dsimp only [cpSpec, v4SpecOfAbiSpec1]
    refine sepExists_elim fun rv' => pure_sepConj_elim_left fun _ => ?_
    have hPostEq :
        (memcpyVecPrefixSpec bs oldReq).post
          (writeCallConvLocs {} cc3_1.argLocs [.int .w64 newPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 oldReq)])
          (writeCallConvLocs {} [.x 0] [.int .w64 rv']) =
        (⌜rv' = newPtr⌝ ∗ ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) := rfl
    rw [hPostEq]; sep_frame
  · intro rets hne
    dsimp only [cpSpec, v4SpecOfAbiSpec1]
    exact sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => False.elim (hne rv hEq)
  intro _
  wp_erased_pure
  let frSpec := v4SpecOfAbiSpec0 ccLibcFree cc1_0
    (freeBlockVecPrefixSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl)
      (MallocngBlock γ) ptr bs oldReq
      (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)
  have hmerge_np :
      (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) =
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) := by
    have ha : (newPtr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (oldReq - bs.length) =
        newPtr + BitVec.ofNat 64 oldReq := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (oldReq - bs.length) = oldReq by omega]
    rw [← ha, ← ptsToUninit_add (by omega : (oldReq - bs.length) + (newReq - oldReq) ≤ 2 ^ 64),
      show (oldReq - bs.length) + (newReq - oldReq) = newReq - bs.length by omega]
  refine Entails.trans (Q := frSpec.pre _ ∗
      (ptsTo newPtr .full bs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq)) ?_
    (wpOps_cons_call_0_erased (spec := frSpec)
      (QPost := MallocngHeapPAt vg R γ pl
        (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.mallocSlotsCost newReq))
      hCallFree ?_ ?_ ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    have hPreEq : frSpec.pre [.int .w64 ptr] =
        (⌜ptr = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          MallocngBlock γ ptr oldReq ∗
          MallocngHeapPAt vg Q γ pl (physAvail - Pure.mallocPhysCost newReq)
            (slotsAvail - Pure.mallocSlotsCost newReq)) := rfl
    rw [hPreEq, ← hmerge_np]
    have hp : ptr = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ 2 ^ 64 :=
      ⟨rfl, hptr_nz, hlen_bs, by omega⟩
    sep_frame
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    dsimp only [frSpec, v4SpecOfAbiSpec0]
    refine pure_sepConj_elim_left fun _ => ?_
    exact Entails.rfl
  · intro r hne
    dsimp only [frSpec, v4SpecOfAbiSpec0]
    exact pure_sepConj_elim_left fun h => False.elim (hne h)
  wp_erased_term
  have hheap_mono :
      MallocngHeapPAt vg R γ pl
        (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.mallocSlotsCost newReq) ⊢
      MallocngHeapPAt vg R γ pl
        (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.reallocSlotsCost newReq) :=
    MallocngHeapPAt_mono hR_mono (by omega) (by omega)
  refine Entails.trans ?_ (wp_realloc_epilogue_36 hnp_nz hnp_al hnp_va hnp_64)
  refine Entails.trans (sepConj_mono_left _ hheap_mono) (by sep_frame)

/-- Exposed-slot wrapper around `wp_realloc_fallback_34_core_pqr_at` reassembling the heap/block. -/
theorem wp_realloc_fallback_34_pqr_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hR_mono : R.ShiftMono)
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs oldReq)))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets))
      tailPost onExit 34
      [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro g remSlack offset16
  have hreas := reassemble_heap_and_block_p_at (vg := vg) (P := P) (γ := γ) (pl := pl)
    (retiredIds := retiredIds) hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64
    hinfo_ptr hinfo_req
  refine Entails.trans ?_
    (wp_realloc_fallback_34_core_pqr_at hR_mono hCallMalloc hCallMemcpy hCallFree
      hptr_nz hptr_64 hnew_pos hnew_max hlen_bs hle_grow hphys_avail hslots_avail)
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hreas)) (by sep_frame)

end VerifiedLibraries.Mallocng
