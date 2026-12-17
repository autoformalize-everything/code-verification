/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import GeneratedLean.RuntimeAtoms

/-!
# Shared Potential-Theory & `.gib2` Pool Allocator Core (`LibsignalBinary.Proofs.Common.PoolPotentialCore`)

Centralizes the shared pure and spatial machinery reused across all five `.gib2` pooled-allocator
models (`CodecClonePred`/`SmallClonePool`, `CodecPoolPred`, `RatchetPoolPred`/`SmallDeserPool`,
`PoolAlloc4.DeserPoolPred`, and `PoolAlloc5.DeserPoolPred`):
1. Slot/group accounting primitives, `Nodup` bijection/injection lemmas, `sumBelow`, `SlotChildSound`,
   and `GroupsSlotRel` / `AllocSlotStepTrace` structural transport;
2. Finite `mallocng` size-class and slab table lemmas;
3. Unified `FreeBlockOpenPost` survivor-matching & unmapped-root accounting;
4. `Gib2IfacePred` conservation, `MallocngHeapPAt .gib2` re-budgeting, `realloc` bridges,
   parametric `mkGib2PoolIface` / `mkPoolAllocIface`, and generic `__rust_alloc` shim lifting.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Common.PoolPotentialCore

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails GName VaGranularity AbiSpec AbiCallOk Reaches
  StackBelow regsOwn ptsTo ptsToUninit
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt LibcPostInitCtx)
open VerifiedLibraries.Mallocng (HeapStatePred Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt
  MallocngIface MallocngBlock MallocngHeapPAt MallocngHeapCorePAt MallocngHeapPAt_eq_errno_sep
  MallocngHeapPAt_mono MallocngHeapCorePAt_mono MallocngCodeRodataCtx MallocngLibcAuxvCtx
  need_locks_zero_of_libcCtx maxHeapPhysInit maxMallocReqAt maxMmapSlotReqAt metaShiftGuardAt_gib2
  SlottedSizeClassChoice SlottedOpenStepAt Mmap63OpenStepAt FreeBlockOpenPost vacatedHdr3
  ReallocInplaceStepAt ReallocMremapStepAt mallocngStateInv_group_props inv_groupId_nodup
  nodup_groupId_filter mallocNonOomSpec reallocNullNonOomSpec reallocGrowSpec
  reallocGrowSlotStepSpecAt freeBlockBudgetSpec mallocOpenPoolStepSpecAt
  malloc_pq_fullrange_sym_ok_at libc_malloc_impl_pq_fullrange_sym_ok_at
  libc_free_block_pq_sym_ok_at free_p_sym_ok_at libc_free_p_sym_ok_at
  libc_realloc_null_atom_ok realloc_wrap_sym_ok libc_realloc_grow_slot_pqr_sym_ok_at
  mallocngHeapPAt_with_slot_bound reallocAtom libc_reallocAtom freeAtom libc_freeAtom
  nontrivial_freeAtom malloc_size_classesAtom debruijn32_5048Atom)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState MallocngStateInv
  MMAP_THRESHOLD MMAP_SC MAX_MALLOC_REQ sizeClassUnits sizeClassStride sizeToClass
  exactAllocSlotCnt exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 exactSmallCntIdx
  exactSmallCntIdx_lt_3 smallCntTabBytes medCntTabBytes medHalve2Pure iterEvenHalve
  medHalve1Pure_exists_iter allocSlotCnt allocSlotBaseCnt isGuardedCntOverride
  mallocPhysCost mallocSlotsCost reallocPhysCost freePhysRefund
  freePhysRefund_le_mallocPhysCost allocSlotPhysNeed_le_mallocPhysCost
  mmapAllocPageBytes mmapAllocPageBytes_ge heapPhysUsed
  inPlaceResizeState mremapResizeGroup mremapResizeState reallocSlotFacts_of_userAlloc
  GroupsSlotRel AllocSlotStepTrace vacateSlotState commitUserAllocState)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSym rdlAllocSpec rdlReallocGrowSpec
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)

/-! ## 1. Slot, Group, List, `Nodup`, `sumBelow`, & `GroupsSlotRel` Primitives -/

@[expose] def freeMetaSupply (st : MallocngState) : Nat :=
  st.freeMetaRing.length + st.availMetaCount

@[expose] def isFreeSlot : SlotStatus → Bool
  | .free _ => true
  | _ => false

@[expose] def isUserSlot : SlotStatus → Bool
  | .userAlloc _ _ _ => true
  | _ => false

@[expose] def isNestedSlot : SlotStatus → Bool
  | .nestedGroup _ _ _ => true
  | _ => false

@[expose] def groupFreeSlots (g : GroupDesc) : Nat :=
  (g.slots.filter isFreeSlot).length

@[expose] def groupUserSlots (g : GroupDesc) : Nat :=
  (g.slots.filter isUserSlot).length

@[expose] def groupNestedSlots (g : GroupDesc) : Nat :=
  (g.slots.filter isNestedSlot).length

@[expose] def groupNonFreeSlots (g : GroupDesc) : Nat :=
  g.slots.length - groupFreeSlots g

@[expose] def classFreeSlots (st : MallocngState) (c : Nat) : Nat :=
  ((st.groups.filter (·.sc == c)).map groupFreeSlots).sum

@[expose] def isClonePoolSc (c : Nat) : Bool :=
  decide (c ≤ 5) || c == 15 || c == 19 || c == 23

@[expose] def isMedSc (c : Nat) : Bool :=
  c == 15 || c == 19 || c == 23

theorem isMedSc_iff (c : Nat) : isMedSc c = true ↔ c = 15 ∨ c = 19 ∨ c = 23 := by
  unfold isMedSc; simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

@[expose] def medSlotWeight (c : Nat) : Nat :=
  if c = 15 then 512 else if c = 19 then 1024 else if c = 23 then 2048 else 0

@[expose] def maxMedSlab (c : Nat) : Nat :=
  if c = 15 then 16384 else if c = 19 then 32768 else if c = 23 then 65536 else 0

@[expose] def isNewRootAt (gid0 c : Nat) (g : GroupDesc) : Bool :=
  decide (0 < g.mapPages) && decide (gid0 ≤ g.groupId) && (g.sc == c)

@[expose] def isNewMedRoot (gid0 : Nat) (g : GroupDesc) : Bool :=
  decide (0 < g.mapPages) && decide (gid0 ≤ g.groupId) && isMedSc g.sc

@[expose] def newRootPhysAt (gid0 c : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum

@[expose] def newRootNonFreeAt (gid0 c : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum

@[expose] def newMedPhysSum (gid0 : Nat) (st : MallocngState) : Nat :=
  newRootPhysAt gid0 15 st + newRootPhysAt gid0 19 st + newRootPhysAt gid0 23 st

@[expose] def newMedSlots32 (gid0 : Nat) (st : MallocngState) : Nat :=
  64 * (st.groups.filter (isNewMedRoot gid0)).length

@[expose] def OldParentClosed (gid0 : Nat) (st : MallocngState) : Prop :=
  ∀ g ∈ st.groups, g.groupId < gid0 → ∀ pid pidx, g.parentSlot = some (pid, pidx) → pid < gid0

@[expose] def ZeroMaskNoFree (st : MallocngState) : Prop :=
  ∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
    classFreeSlots st c = 0

theorem zeroMaskNoFree_of_inv {st : MallocngState} (hinv : MallocngStateInv st) :
    ZeroMaskNoFree st := by
  intro c _ hzero
  have hgw := (mallocngStateInv_group_props hinv).1
  unfold classFreeSlots
  suffices ∀ gs : List GroupDesc, (∀ g ∈ gs, g ∈ st.groups ∧ g.sc = c) →
      (gs.map groupFreeSlots).sum = 0 from
    this (st.groups.filter (·.sc == c)) fun g hg => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hg; exact ⟨h1, beq_iff_eq.mp h2⟩
  intro gs hgs; induction gs with
  | nil => rfl
  | cons g tl ih =>
    obtain ⟨hg_in, hsc⟩ := hgs g List.mem_cons_self
    obtain ⟨ha0, hf0⟩ := hzero g hg_in hsc
    have hwf := hgw g hg_in
    have hgt_act := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsl_wf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnil : g.slots.filter isFreeSlot = [] := by
      rw [List.filter_eq_nil_iff]
      intro sl hsl
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsl
      have hlen : g.slots.length = g.lastIdx + 1 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hnact : ¬ (g.activeIdx < k) := fun hlt => by
        have hb := hgt_act k hlt (by omega); rw [hf0] at hb; simp at hb
      have hbit : (((g.availMask ||| g.freedMask).getLsbD k) || decide (g.activeIdx < k)) = false := by
        rw [ha0, hf0]; simp [hnact]
      have hslot := hsl_wf k hk; dsimp only at hslot; rw [hbit] at hslot
      cases h_eq : g.slots[k]'hk <;> simp [h_eq, isFreeSlot] at hslot ⊢
    have h0 : groupFreeSlots g = 0 := by unfold groupFreeSlots; rw [hnil]; rfl
    rw [List.map_cons, List.sum_cons, h0, Nat.zero_add]
    exact ih fun x hx => hgs x (List.mem_cons_of_mem _ hx)

theorem slot_len_partition :
    ∀ sls : List SlotStatus,
      sls.length = (sls.filter isFreeSlot).length + (sls.filter isUserSlot).length +
        (sls.filter isNestedSlot).length
  | [] => rfl
  | s :: tl => by
    have ih := slot_len_partition tl
    dsimp only [List.length, List.filter]
    cases s <;> simp [isFreeSlot, isUserSlot, isNestedSlot] <;> omega

theorem userSlot_len_eq_reqs_len :
    ∀ sls : List SlotStatus,
      (sls.filter isUserSlot).length =
        (sls.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none).length
  | [] => rfl
  | s :: tl => by
    have ih := userSlot_len_eq_reqs_len tl
    dsimp only [List.filter, List.filterMap]; cases s <;> simp [isUserSlot, ih]

theorem groupFreeSlots_replicate_free (n : Nat) :
    ((List.replicate n (SlotStatus.free none)).filter isFreeSlot).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [List.replicate_succ, List.filter_cons_of_pos rfl, List.length_cons, ih]

theorem replicate_free_user_nested_zero (n : Nat) :
    ((List.replicate n (SlotStatus.free none)).filter isUserSlot).length = 0 ∧
    ((List.replicate n (SlotStatus.free none)).filter isNestedSlot).length = 0 :=
  ⟨by simp [isUserSlot], by simp [isNestedSlot]⟩

theorem groupFreeSlots_zero_of_classFreeSlots_zero {st : MallocngState} {c : Nat}
    (hz : classFreeSlots st c = 0) {g : GroupDesc} (hg : g ∈ st.groups) (hsc : g.sc = c) :
    groupFreeSlots g = 0 := by
  unfold classFreeSlots at hz
  have hmem : g ∈ st.groups.filter (·.sc == c) := List.mem_filter.mpr ⟨hg, by simp [hsc]⟩
  generalize st.groups.filter (·.sc == c) = gs at hz hmem
  induction gs with
  | nil => nomatch hmem
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hmem with rfl | htl
    · omega
    · exact ih (by omega) htl

theorem no_nested_zero {g : GroupDesc}
    (h : ∀ sl ∈ g.slots, isNestedSlot sl = true → False) : groupNestedSlots g = 0 := by
  unfold groupNestedSlots
  suffices hnil : g.slots.filter isNestedSlot = [] by rw [hnil]; rfl
  rw [List.filter_eq_nil_iff]; intro sl hsl ht; exact h sl hsl ht

theorem filter_singleton {α : Type} (p : α → Bool) (x : α) :
    [x].filter p = if p x then [x] else [] := by simp only [List.filter_cons, List.filter_nil]

theorem filter_false_nil {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  rw [List.filter_eq_nil_iff]; intro x hx hp; rw [h x hx] at hp; cases hp

theorem map_set_eq_of_eq {α β : Type} :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (x' : α) (f : α → β),
      f x' = f (xs[i]'hi) → (xs.set i x').map f = xs.map f
  | [], _, hi, _, _, _ => nomatch hi
  | _ :: _, 0, _, _, _, hf => by simp only [List.set, List.map_cons, List.getElem_cons_zero] at hf ⊢; rw [hf]
  | _ :: tl, k + 1, hi, x', f, hf => by
    simp only [List.getElem_cons_succ] at hf
    simp only [List.set, List.map_cons, map_set_eq_of_eq tl (Nat.lt_of_succ_lt_succ hi) x' f hf]

theorem filter_map_set_eq_cond {α β : Type} :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (x' : α) (p : α → Bool) (f : α → β),
      p x' = p (xs[i]'hi) → (p (xs[i]'hi) = true → f x' = f (xs[i]'hi)) →
      ((xs.set i x').filter p).map f = (xs.filter p).map f
  | [], _, hi, _, _, _, _, _ => nomatch hi
  | x :: _, 0, _, x', p, f, hp, hf => by
    simp only [List.getElem_cons_zero] at hp hf
    dsimp only [List.set, List.filter]; rw [hp]
    cases hpx : p x
    · rfl
    · simp only [List.map_cons, hf hpx]
  | x :: tl, k + 1, hi, x', p, f, hp, hf => by
    have hk := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ] at hp hf
    have ih := filter_map_set_eq_cond tl hk x' p f hp hf
    dsimp only [List.set, List.filter]; cases p x <;> simp [ih]

theorem set_filter_sum_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (x' : α) (p : α → Bool) (f : α → Nat)
    (hp : p x' = p (xs[i]'hi)) (hf : f x' = f (xs[i]'hi)) :
    (((xs.set i x').filter p).map f).sum = ((xs.filter p).map f).sum :=
  congrArg List.sum (filter_map_set_eq_cond xs hi x' p f hp (fun _ => hf))

theorem set_filter_len_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (x' : α) (p : α → Bool) (hp : p x' = p (xs[i]'hi)) :
    ((xs.set i x').filter p).length = (xs.filter p).length := by
  have h := congrArg List.length (filter_map_set_eq_cond xs hi x' p (fun _ => ()) hp (fun _ => rfl))
  simpa only [List.length_map] using h

theorem map_sum_set_eq {α : Type} :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (x' : α) (f : α → Nat),
      ((xs.set i x').map f).sum + f (xs[i]'hi) = (xs.map f).sum + f x'
  | [], _, hi, _, _ => nomatch hi
  | _ :: _, 0, _, _, _ => by simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
  | _ :: tl, k + 1, hi, x', f => by
    have ih := map_sum_set_eq tl (Nat.lt_of_succ_lt_succ hi) x' f
    simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_succ] at ih ⊢; omega

theorem filter_map_set_bump1 {α : Type} :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (x' : α) (p : α → Bool) (f : α → Nat),
      p x' = p (xs[i]'hi) → f x' = f (xs[i]'hi) + 1 →
      (((xs.set i x').filter p).map f).sum = ((xs.filter p).map f).sum + (if p (xs[i]'hi) then 1 else 0)
  | [], _, hi, _, _, _, _, _ => nomatch hi
  | x :: _, 0, _, x', p, f, hp, hf => by
    simp only [List.getElem_cons_zero] at hp hf ⊢
    dsimp only [List.set, List.filter]; rw [hp]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, List.map_cons, List.sum_cons, hf]; omega
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  | x :: tl, k + 1, hi, x', p, f, hp, hf => by
    have ih := filter_map_set_bump1 tl (Nat.lt_of_succ_lt_succ hi) x' p f hp hf
    dsimp only [List.set, List.filter]
    cases p x <;> simp [ih] <;> omega

theorem filter_set_false_eq {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {idx : Nat} (hidx : idx < xs.length) {v : α},
      p (xs[idx]'hidx) = false → p v = false → (xs.set idx v).filter p = xs.filter p
  | [], _, hidx, _, _, _ => nomatch hidx
  | _ :: _, 0, _, _, hs, hv => by simp only [List.getElem_cons_zero] at hs; dsimp only [List.set, List.filter]; rw [hs, hv]
  | s :: tl, _ + 1, hidx, _, hs, hv => by
    simp only [List.getElem_cons_succ] at hs; dsimp only [List.set, List.filter]
    cases p s <;> simp [filter_set_false_eq p tl (Nat.lt_of_succ_lt_succ hidx) hs hv]

theorem filter_set_false_to_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {idx : Nat} (hidx : idx < xs.length) {v : α},
      p (xs[idx]'hidx) = false → p v = true → ((xs.set idx v).filter p).length = (xs.filter p).length + 1
  | [], _, hidx, _, _, _ => nomatch hidx
  | _ :: _, 0, _, _, hs, hv => by simp only [List.getElem_cons_zero] at hs; dsimp only [List.set, List.filter]; rw [hs, hv]; simp
  | s :: tl, _ + 1, hidx, _, hs, hv => by
    simp only [List.getElem_cons_succ] at hs
    have ih := filter_set_false_to_true p tl (Nat.lt_of_succ_lt_succ hidx) hs hv
    dsimp only [List.set, List.filter]; cases p s <;> simp <;> omega

theorem filter_len_set_free_to_nonfree :
    ∀ (sls : List SlotStatus) {idx : Nat} (hidx : idx < sls.length) {hdr} {v : SlotStatus},
      sls[idx]'hidx = .free hdr → isFreeSlot v = false →
      ((sls.set idx v).filter isFreeSlot).length + 1 = (sls.filter isFreeSlot).length
  | [], _, hidx, _, _, _, _ => nomatch hidx
  | _ :: _, 0, _, hdr, v, hs, hv => by
    simp only [List.getElem_cons_zero] at hs; subst hs
    have hf : isFreeSlot (.free hdr) = true := rfl
    simp [List.set, List.filter, hf, hv]
  | s :: tl, _ + 1, hidx, _, _, hs, hv => by
    simp only [List.getElem_cons_succ] at hs
    have ih := filter_len_set_free_to_nonfree tl (Nat.lt_of_succ_lt_succ hidx) hs hv
    dsimp only [List.set, List.filter]; cases isFreeSlot s <;> simp only [List.length_cons] <;> omega

theorem filter_len_set_free_to_user {sls : List SlotStatus} {idx : Nat} (hidx : idx < sls.length)
    {hdr} {v : SlotStatus} (hs : sls[idx]'hidx = .free hdr) (hu : isUserSlot v = true)
    (hn : isNestedSlot v = false) :
    ((sls.set idx v).filter isUserSlot).length = (sls.filter isUserSlot).length + 1 ∧
    ((sls.set idx v).filter isNestedSlot).length = (sls.filter isNestedSlot).length :=
  ⟨filter_set_false_to_true isUserSlot sls hidx (by rw [hs]; rfl) hu,
   congrArg List.length (filter_set_false_eq isNestedSlot sls hidx (by rw [hs]; rfl) hn)⟩

theorem filter_len_set_free_to_nested {sls : List SlotStatus} {idx : Nat} (hidx : idx < sls.length)
    {hdr} {v : SlotStatus} (hs : sls[idx]'hidx = .free hdr) (hn : isNestedSlot v = true)
    (hu : isUserSlot v = false) :
    ((sls.set idx v).filter isUserSlot).length = (sls.filter isUserSlot).length ∧
    ((sls.set idx v).filter isNestedSlot).length = (sls.filter isNestedSlot).length + 1 :=
  ⟨congrArg List.length (filter_set_false_eq isUserSlot sls hidx (by rw [hs]; rfl) hu),
   filter_set_false_to_true isNestedSlot sls hidx (by rw [hs]; rfl) hn⟩

theorem filter_set_nonfree_eq {sls : List SlotStatus} {idx : Nat} (hidx : idx < sls.length)
    {v : SlotStatus} (hs : isFreeSlot (sls[idx]'hidx) = false) (hv : isFreeSlot v = false) :
    (sls.set idx v).filter isFreeSlot = sls.filter isFreeSlot :=
  filter_set_false_eq isFreeSlot sls hidx hs hv

theorem filter_len_le_of_pointwise {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α) (hlen : xs.length = ys.length),
      (∀ k (hk : k < xs.length), p (xs[k]'hk) = true → p (ys[k]'(hlen ▸ hk)) = true) →
      (xs.filter p).length ≤ (ys.filter p).length
  | [], [], _, _ => Nat.le_refl 0
  | _ :: _, [], h, _ => nomatch h
  | [], _ :: _, h, _ => nomatch h
  | x :: xs, y :: ys, hlen, himp => by
    have ih := filter_len_le_of_pointwise p xs ys (Nat.succ.inj hlen) fun k hk hx =>
      himp (k + 1) (Nat.succ_lt_succ hk) hx
    have h0 := himp 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0; dsimp only [List.filter]
    cases hpx : p x
    · cases p y <;> simp <;> omega
    · rw [h0 hpx]; simp; omega

theorem filter_imp_or_len {α : Type} (xs : List α) (p q1 q2 : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q1 x = true ∨ q2 x = true) :
    (xs.filter p).length ≤ (xs.filter q1).length + (xs.filter q2).length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons]
    cases hp : p x
    · cases q1 x <;> cases q2 x <;> simp <;> omega
    · rcases h x List.mem_cons_self hp with h1 | h2
      · rw [h1]; cases q2 x <;> simp <;> omega
      · rw [h2]; cases q1 x <;> simp <;> omega

theorem sum_le_of_pt {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self; have := ih fun y hy => h y (List.mem_cons_of_mem _ hy); omega

theorem sum_bound_of_pointwise {α : Type} {xs : List α} {f w : α → Nat}
    (c : Nat) (h : ∀ x ∈ xs, f x ≤ c * w x) : (xs.map f).sum ≤ c * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have := h x List.mem_cons_self; have := ih fun y hy => h y (List.mem_cons_of_mem _ hy); omega

theorem len_mul_le_sum {α : Type} {xs : List α} {w : α → Nat}
    (k : Nat) (h : ∀ x ∈ xs, k ≤ w x) : k * xs.length ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    have := h x List.mem_cons_self; have := ih fun y hy => h y (List.mem_cons_of_mem _ hy); omega

theorem div_of_mul_le {k c u : Nat} (hk : 0 < k) (h : k * c ≤ u) : c ≤ u / k :=
  (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact h)

theorem sum_eq_zero_of_all_zero :
    ∀ {xs : List Nat}, (∀ n ∈ xs, n = 0) → xs.sum = 0
  | [], _ => rfl
  | n :: tl, h => by rw [List.sum_cons, h n List.mem_cons_self, sum_eq_zero_of_all_zero fun m hm => h m (List.mem_cons_of_mem _ hm)]

theorem all_zero_of_sum_zero :
    ∀ {xs : List Nat}, xs.sum = 0 → ∀ n ∈ xs, n = 0
  | [], _, _, h => nomatch h
  | a :: tl, hsum, n, hm => by
    simp only [List.sum_cons] at hsum
    rcases List.mem_cons.mp hm with rfl | htl
    · omega
    · exact all_zero_of_sum_zero (by omega) n htl

theorem range_sum_inc_at (f g : Nat → Nat) :
    ∀ {n sc : Nat}, sc < n → g sc = f sc + 1 → (∀ d, d ≠ sc → g d = f d) →
      ((List.range n).map g).sum = ((List.range n).map f).sum + 1
  | 0, _, hlt, _, _ => nomatch hlt
  | m + 1, sc, hlt, hsc, hne => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases hm : m = sc
    · subst hm
      have heq : (List.range m).map g = (List.range m).map f :=
        List.map_congr_left fun d hd => hne d (by have := List.mem_range.mp hd; omega)
      rw [heq, hsc]; omega
    · rw [range_sum_inc_at f g (by omega) hsc hne, hne m hm]; omega

/-! ### `Nodup` Group-ID Bijection & Injection Lemmas -/

theorem mem_eq_of_gid {gs : List GroupDesc} (hnd : (gs.map GroupDesc.groupId).Nodup)
    {g1 g2 : GroupDesc} (h1 : g1 ∈ gs) (h2 : g2 ∈ gs) (heid : g1.groupId = g2.groupId) :
    g1 = g2 := by
  induction gs with
  | nil => nomatch h1
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | ht1
    · rcases List.mem_cons.mp h2 with rfl | ht2
      · rfl
      · exact False.elim (hnd.1 (heid ▸ List.mem_map_of_mem ht2))
    · rcases List.mem_cons.mp h2 with rfl | ht2
      · exact False.elim (hnd.1 (heid.symm ▸ List.mem_map_of_mem ht1))
      · exact ih hnd.2 ht1 ht2

theorem nodup_remove_nat (l1 : List Nat) (x : Nat) (l2 : List Nat)
    (hnd : (l1 ++ x :: l2).Nodup) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact (List.nodup_cons.mp hnd).2
  | cons a tl ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
    rw [List.mem_append] at hm ⊢
    rcases hm with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem nodup_nat_len_le :
    ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnx, hny, hsub => by
    rw [List.nodup_cons] at hnx
    obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem (hsub x List.mem_cons_self)
    have hny' := nodup_remove_nat ys1 x ys2 hny
    have ih := nodup_nat_len_le xs (ys1 ++ ys2) hnx.2 hny' fun z hz => by
      have hzy := hsub z (List.mem_cons_of_mem _ hz)
      rw [List.mem_append] at hzy ⊢
      rcases hzy with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | htl
        · exact False.elim (hnx.1 hz)
        · exact Or.inr htl
    simp only [List.length_cons, List.length_append] at ih ⊢; omega

theorem nodup_remove_mid_gid (l1 : List GroupDesc) (g : GroupDesc) (l2 : List GroupDesc)
    (hnd : ((l1 ++ g :: l2).map GroupDesc.groupId).Nodup) :
    ((l1 ++ l2).map GroupDesc.groupId).Nodup ∧ ∀ x ∈ l1 ++ l2, x.groupId ≠ g.groupId := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnd ⊢
    exact ⟨hnd.2, fun x hx heq => hnd.1 (heq ▸ List.mem_map_of_mem hx)⟩
  | cons a tl ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd ⊢
    obtain ⟨ih_nd, ih_ne⟩ := ih hnd.2
    refine ⟨⟨fun hm => hnd.1 ?_, ih_nd⟩, fun x hx => ?_⟩
    · rw [List.map_append] at hm ⊢
      rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact fun heq => hnd.1 (by rw [List.map_append]; exact List.mem_append_right _ (heq ▸ List.mem_cons_self))
      · exact ih_ne x htl

theorem nodup_length_le_of_gid_sub :
    ∀ (xs ys : List GroupDesc),
      (xs.map GroupDesc.groupId).Nodup → (ys.map GroupDesc.groupId).Nodup →
      (∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId) → xs.length ≤ ys.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd_x, hnd_y, hsub => by
    rw [List.map_cons, List.nodup_cons] at hnd_x
    obtain ⟨y, hy, hxy⟩ := hsub x List.mem_cons_self
    obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem hy
    obtain ⟨hnd_y', _⟩ := nodup_remove_mid_gid ys1 y ys2 hnd_y
    have ih := nodup_length_le_of_gid_sub xs (ys1 ++ ys2) hnd_x.2 hnd_y' fun x2 hx2 => by
      obtain ⟨y2, hy2, hxy2⟩ := hsub x2 (List.mem_cons_of_mem _ hx2)
      rw [List.mem_append] at hy2
      rcases hy2 with h1 | h2
      · exact ⟨y2, List.mem_append_left _ h1, hxy2⟩
      · rcases List.mem_cons.mp h2 with rfl | htl
        · exact False.elim (hnd_x.1 (by rw [hxy, ← hxy2]; exact List.mem_map_of_mem hx2))
        · exact ⟨y2, List.mem_append_right _ htl, hxy2⟩
    simp only [List.length_cons, List.length_append] at ih ⊢; omega

theorem nodup_sub_sum_le (f : GroupDesc → Nat) :
    ∀ (xs ys : List GroupDesc),
      (xs.map GroupDesc.groupId).Nodup → (ys.map GroupDesc.groupId).Nodup →
      (∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId ∧ f x ≤ f y) →
      (xs.map f).sum ≤ (ys.map f).sum
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd_x, hnd_y, hmatch => by
    rw [List.map_cons, List.nodup_cons] at hnd_x
    obtain ⟨y, hy, hxy, hfy⟩ := hmatch x List.mem_cons_self
    obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem hy
    obtain ⟨hnd_y', _⟩ := nodup_remove_mid_gid ys1 y ys2 hnd_y
    have ih := nodup_sub_sum_le f xs (ys1 ++ ys2) hnd_x.2 hnd_y' fun x2 hx2 => by
      obtain ⟨y2, hy2, hxy2, hfy2⟩ := hmatch x2 (List.mem_cons_of_mem _ hx2)
      rw [List.mem_append] at hy2
      rcases hy2 with h1 | h2
      · exact ⟨y2, List.mem_append_left _ h1, hxy2, hfy2⟩
      · rcases List.mem_cons.mp h2 with rfl | htl
        · exact False.elim (hnd_x.1 (by rw [hxy, ← hxy2]; exact List.mem_map_of_mem hx2))
        · exact ⟨y2, List.mem_append_right _ htl, hxy2, hfy2⟩
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢; omega

theorem nodup_eq_len_surj {xs ys : List GroupDesc}
    (hnd_x : (xs.map GroupDesc.groupId).Nodup) (hnd_y : (ys.map GroupDesc.groupId).Nodup)
    (hlen : xs.length = ys.length)
    (hsub : ∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId) :
    ∀ y ∈ ys, ∃ x ∈ xs, y.groupId = x.groupId := by
  intro y hy
  refine Classical.byContradiction fun hnone => ?_
  obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem hy
  obtain ⟨hnd_y', _⟩ := nodup_remove_mid_gid ys1 y ys2 hnd_y
  have hle := nodup_length_le_of_gid_sub xs (ys1 ++ ys2) hnd_x hnd_y' fun x hx => by
    obtain ⟨y2, hy2, hxy2⟩ := hsub x hx
    rw [List.mem_append] at hy2
    rcases hy2 with h1 | h2
    · exact ⟨y2, List.mem_append_left _ h1, hxy2⟩
    · rcases List.mem_cons.mp h2 with rfl | htl
      · exact False.elim (hnone ⟨x, hx, hxy2.symm⟩)
      · exact ⟨y2, List.mem_append_right _ htl, hxy2⟩
  simp only [List.length_append, List.length_cons] at hlen hle; omega

theorem nodup_eq_len_sum_le (f : GroupDesc → Nat) :
    ∀ (xs ys : List GroupDesc),
      (xs.map GroupDesc.groupId).Nodup → (ys.map GroupDesc.groupId).Nodup →
      xs.length = ys.length →
      (∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId ∧ f y ≤ f x) →
      (ys.map f).sum ≤ (xs.map f).sum
  | [], ys, _, _, hlen, _ => by cases ys <;> simp at hlen ⊢
  | x :: xs, ys, hnd_x, hnd_y, hlen, hmatch => by
    rw [List.map_cons, List.nodup_cons] at hnd_x
    obtain ⟨y, hy, hxy, hfy⟩ := hmatch x List.mem_cons_self
    obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem hy
    obtain ⟨hnd_y', _⟩ := nodup_remove_mid_gid ys1 y ys2 hnd_y
    have hlen' : xs.length = (ys1 ++ ys2).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢; omega
    have ih := nodup_eq_len_sum_le f xs (ys1 ++ ys2) hnd_x.2 hnd_y' hlen' fun x2 hx2 => by
      obtain ⟨y2, hy2, hxy2, hfy2⟩ := hmatch x2 (List.mem_cons_of_mem _ hx2)
      rw [List.mem_append] at hy2
      rcases hy2 with h1 | h2
      · exact ⟨y2, List.mem_append_left _ h1, hxy2, hfy2⟩
      · rcases List.mem_cons.mp h2 with rfl | htl
        · exact False.elim (hnd_x.1 (by rw [hxy, ← hxy2]; exact List.mem_map_of_mem hx2))
        · exact ⟨y2, List.mem_append_right _ htl, hxy2, hfy2⟩
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢; omega

theorem nodup_eq_len_sum_eq (f : GroupDesc → Nat) (xs ys : List GroupDesc)
    (hnd_x : (xs.map GroupDesc.groupId).Nodup) (hnd_y : (ys.map GroupDesc.groupId).Nodup)
    (hlen : xs.length = ys.length)
    (hmatch : ∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId ∧ f x = f y) :
    (ys.map f).sum = (xs.map f).sum := by
  have h1 := nodup_sub_sum_le f xs ys hnd_x hnd_y fun x hx =>
    let ⟨y, hy, h1, h2⟩ := hmatch x hx; ⟨y, hy, h1, h2 ▸ Nat.le_refl _⟩
  have h2 := nodup_eq_len_sum_le f xs ys hnd_x hnd_y hlen fun x hx =>
    let ⟨y, hy, h1, h2⟩ := hmatch x hx; ⟨y, hy, h1, h2 ▸ Nat.le_refl _⟩
  omega

/-! ### `sumBelow` Helpers -/

@[expose] def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_mono {f g : Nat → Nat} :
    ∀ n, (∀ i < n, f i ≤ g i) → sumBelow f n ≤ sumBelow g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    unfold sumBelow
    have h1 := sumBelow_mono n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := h n (Nat.lt_succ_self n); omega

theorem sumBelow_congr {f g : Nat → Nat} :
    ∀ n, (∀ i < n, f i = g i) → sumBelow f n = sumBelow g n
  | 0, _ => rfl
  | n + 1, h => by
    unfold sumBelow
    rw [sumBelow_congr n fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sumBelow_bump (f : Nat → Nat) {n k d : Nat} (hk : k < n) :
    sumBelow (fun i => if i = k then f i + d else f i) n = sumBelow f n + d := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold sumBelow
    by_cases hm : m = k
    · subst hm
      have hcongr : sumBelow (fun i => if i = m then f i + d else f i) m = sumBelow f m :=
        sumBelow_congr m fun i hi => by simp [Nat.ne_of_lt hi]
      rw [hcongr]; simp; omega
    · rw [ih (by omega)]; simp [hm]; omega

theorem filter_sumBelow_len (gs : List GroupDesc) (P : GroupDesc → Bool) (f : GroupDesc → Nat)
    (N : Nat) (h : ∀ g ∈ gs, P g = true → f g < N) :
    (gs.filter P).length ≤ sumBelow (fun i => (gs.filter (fun g => P g && (f g == i))).length) N := by
  induction N generalizing P with
  | zero =>
    rw [filter_false_nil P gs fun g hg => Bool.eq_false_iff.mpr fun hp => absurd (h g hg hp) (Nat.not_lt_zero _)]
    exact Nat.zero_le _
  | succ n ih =>
    unfold sumBelow
    have hsplit := filter_imp_or_len gs P (fun g => P g && decide (f g < n)) (fun g => P g && (f g == n))
      fun g hg hp => by
        have hlt := h g hg hp
        by_cases heq : f g = n
        · exact Or.inr (by simp [hp, heq])
        · exact Or.inl (by simp [hp, show f g < n by omega])
    have ih' := ih (fun g => P g && decide (f g < n)) fun g hg hp => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2
    have hmono := sumBelow_mono n (f := fun i => (gs.filter (fun g => (P g && decide (f g < n)) && (f g == i))).length)
      (g := fun i => (gs.filter (fun g => P g && (f g == i))).length) fun i hi => by
        have heq : gs.filter (fun g => (P g && decide (f g < n)) && (f g == i)) =
            gs.filter (fun g => P g && (f g == i)) :=
          List.filter_congr fun g _ => by
            by_cases hfi : f g = i
            · simp [hfi, hi]
            · simp [beq_false_of_ne hfi]
        rw [heq]; exact Nat.le_refl _
    omega

/-! ### `SlotChildSound`, Child-Injection, & `GroupsSlotRel` / `AllocSlotStepTrace` Transport -/

@[expose] def SlotChildSound (st : MallocngState) : Prop :=
  (st.groups.map GroupDesc.groupId).Nodup ∧
  (∀ pg ∈ st.groups, ∀ k (hk : k < pg.slots.length) cgid preq off,
    pg.slots[k]'hk = .nestedGroup cgid preq off →
    ∃ cg ∈ st.groups, cg.groupId = cgid ∧ cg.sc < pg.sc ∧ cg.mapPages = 0) ∧
  (∀ p1 ∈ st.groups, ∀ p2 ∈ st.groups,
    ∀ k1 (hk1 : k1 < p1.slots.length) k2 (hk2 : k2 < p2.slots.length) cgid r1 o1 r2 o2,
    p1.slots[k1]'hk1 = .nestedGroup cgid r1 o1 →
    p2.slots[k2]'hk2 = .nestedGroup cgid r2 o2 →
    p1.groupId = p2.groupId ∧ k1 = k2)

@[expose] def InitMap0HasParent (st : MallocngState) : Prop :=
  ∀ g0 ∈ st.groups, g0.mapPages = 0 →
    ∃ q0 ∈ st.groups, ∃ (k0 : Nat) (hk0 : k0 < q0.slots.length) (r0 o0 : Nat),
      q0.slots[k0]'hk0 = .nestedGroup g0.groupId r0 o0

@[expose] def NewSlotNewChild (gid0 : Nat) (st : MallocngState) : Prop :=
  ∀ pg ∈ st.groups, gid0 ≤ pg.groupId →
    ∀ k (hk : k < pg.slots.length) cgid r o, pg.slots[k]'hk = .nestedGroup cgid r o → gid0 ≤ cgid

theorem inv_to_slotChildSound {gid0 : Nat} {st : MallocngState}
    (hinv : MallocngStateInv st) (hop : OldParentClosed gid0 st) :
    SlotChildSound st ∧ InitMap0HasParent st ∧ NewSlotNewChild gid0 st := by
  have hnd := inv_groupId_nodup hinv
  have hgw := (mallocngStateInv_group_props hinv).1
  have hpar := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl_child : ∀ pg ∈ st.groups, ∀ k (hk : k < pg.slots.length) cgid preq off,
      pg.slots[k]'hk = .nestedGroup cgid preq off →
      ∃ cg ∈ st.groups, cg.groupId = cgid ∧ cg.sc < pg.sc ∧
        cg.mapPages = 0 ∧ cg.parentSlot = some (pg.groupId, k) := by
    intro pg hpg k hk cgid preq off heq
    have hsl := (hgw pg hpg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
    dsimp only at hsl; rw [heq] at hsl
    obtain ⟨cg, hcg, hid, hsc, hmp, hps, _⟩ := hsl.2.2.2.2
    exact ⟨cg, hcg, hid, hsc, hmp, hps⟩
  refine ⟨⟨hnd, fun pg hpg k hk cgid r o heq => ?_, fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => ?_⟩,
    fun g0 hg0 hmp0 => ?_, fun pg hpg hge k hk cgid r o heq => ?_⟩
  · obtain ⟨cg, hcg, hid, hsc, hmp, _⟩ := hsl_child pg hpg k hk cgid r o heq
    exact ⟨cg, hcg, hid, hsc, hmp⟩
  · obtain ⟨c1, hc1, id1, _, _, ps1⟩ := hsl_child p1 hp1 k1 hk1 cgid r1 o1 e1
    obtain ⟨c2, hc2, id2, _, _, ps2⟩ := hsl_child p2 hp2 k2 hk2 cgid r2 o2 e2
    have heq_c : c1 = c2 := mem_eq_of_gid hnd hc1 hc2 (id1.trans id2.symm)
    subst heq_c; rw [ps1] at ps2; injection ps2 with hpair; injection hpair with hp_eq hk_eq
    exact ⟨hp_eq, hk_eq⟩
  · cases hps : g0.parentSlot with
    | none =>
      have hpos := ((hgw g0 hg0).2.2.2.2.2.2.2.2.2.2.1).mp hps
      exact absurd hmp0 (Nat.ne_of_gt hpos)
    | some pk =>
      obtain ⟨q0, hq0, _, hk0, r0, o0, hq_sl⟩ := hpar g0 hg0 pk.1 pk.2 hps
      exact ⟨q0, hq0, pk.2, hk0, r0, o0, hq_sl⟩
  · obtain ⟨cg, hcg, hid, _, _, hps⟩ := hsl_child pg hpg k hk cgid r o heq
    refine Classical.byContradiction fun hlt => ?_
    have hlt' : cg.groupId < gid0 := Nat.lt_of_not_ge (hid ▸ hlt)
    exact Nat.not_le_of_gt (hop cg hcg hlt' pg.groupId k hps) hge

theorem oldParentClosed_of_newSlotNewChild {gid0 : Nat} {st : MallocngState}
    (hinv : MallocngStateInv st) (hnc : NewSlotNewChild gid0 st) :
    OldParentClosed gid0 st := by
  have hpar := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro g hg hlt pid pidx hps
  obtain ⟨pg, hpg, rfl, hk, r0, o0, hsl⟩ := hpar g hg pid pidx hps
  refine Classical.byContradiction fun hge => ?_
  exact Nat.not_le_of_gt hlt (hnc pg hpg (Nat.le_of_not_lt hge) pidx hk g.groupId r0 o0 hsl)

theorem slotChildSound_pullback_commit {st : MallocngState} {gPos idx req off : Nat} {g' : GroupDesc}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hnot_nest : ∀ cgid r o, (st.groups[gPos]'hgPos).slots[idx]'hidx ≠ .nestedGroup cgid r o)
    (hgid : g'.groupId = (st.groups[gPos]'hgPos).groupId)
    (hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc)
    (hmp_eq : g'.mapPages = (st.groups[gPos]'hgPos).mapPages)
    (hslots : g'.slots = (st.groups[gPos]'hgPos).slots.set idx (.userAlloc st.nextAllocId req off))
    (hsnd : SlotChildSound (commitUserAllocState st gPos g')) :
    SlotChildSound st := by
  have hgs_eq : (commitUserAllocState st gPos g').groups = st.groups.set gPos g' := rfl
  have hnd : (st.groups.map GroupDesc.groupId).Nodup := by
    have hmap := map_set_eq_of_eq st.groups hgPos g' GroupDesc.groupId hgid
    have hsnd1 := hsnd.1; rw [hgs_eq, hmap] at hsnd1; exact hsnd1
  have fwd : ∀ pg ∈ st.groups, ∀ k (hk : k < pg.slots.length) cgid r o,
      pg.slots[k]'hk = .nestedGroup cgid r o →
      ∃ pg' ∈ (commitUserAllocState st gPos g').groups,
        pg'.groupId = pg.groupId ∧ pg'.sc = pg.sc ∧
        ∃ (hk' : k < pg'.slots.length), pg'.slots[k]'hk' = .nestedGroup cgid r o := by
    intro pg hpg k hk cgid r o heq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpg
    by_cases hjeq : j = gPos
    · subst hjeq
      have hkne : k ≠ idx := fun he => by subst he; exact hnot_nest cgid r o heq
      have hj' : j < (st.groups.set j g').length := by simp [hgPos]
      refine ⟨g', by rw [hgs_eq]; simpa using List.getElem_mem hj', hgid, hsc_eq,
        by rw [hslots, List.length_set]; exact hk, ?_⟩
      simp only [hslots, List.getElem_set_ne (Ne.symm hkne)]; exact heq
    · have hj' : j < (st.groups.set gPos g').length := by simp [hj]
      have hset : (st.groups.set gPos g')[j]'hj' = st.groups[j]'hj := List.getElem_set_ne (Ne.symm hjeq) hj'
      exact ⟨st.groups[j]'hj, by rw [hgs_eq]; exact hset ▸ List.getElem_mem hj', rfl, rfl, hk, heq⟩
  refine ⟨hnd, fun pg hpg k hk cgid r o heq => ?_,
    fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => ?_⟩
  · obtain ⟨pg', hpg', _, ep_sc, hk', heq'⟩ := fwd pg hpg k hk cgid r o heq
    obtain ⟨cg', hcg', ec_id, ec_sc, ec_mp⟩ := hsnd.2.1 pg' hpg' k hk' cgid r o heq'
    rw [hgs_eq] at hcg'
    rcases List.mem_or_eq_of_mem_set hcg' with hin | rfl
    · exact ⟨cg', hin, ec_id, ep_sc ▸ ec_sc, ec_mp⟩
    · exact ⟨st.groups[gPos]'hgPos, List.getElem_mem hgPos, hgid ▸ ec_id,
        ep_sc ▸ hsc_eq ▸ ec_sc, hmp_eq ▸ ec_mp⟩
  · obtain ⟨p1', hp1', e1_id, _, hk1', eq1'⟩ := fwd p1 hp1 k1 hk1 cgid r1 o1 e1
    obtain ⟨p2', hp2', e2_id, _, hk2', eq2'⟩ := fwd p2 hp2 k2 hk2 cgid r2 o2 e2
    obtain ⟨hid', hk_eq⟩ := hsnd.2.2 p1' hp1' p2' hp2' k1 hk1' k2 hk2' cgid r1 o1 r2 o2 eq1' eq2'
    exact ⟨e1_id.symm.trans (hid'.trans e2_id), hk_eq⟩

private def slotChildId? : SlotStatus → Option Nat
  | .nestedGroup cgid _ _ => some cgid
  | _ => none

private theorem filterMap_slotChildId_len :
    ∀ sls : List SlotStatus, (sls.filterMap slotChildId?).length = (sls.filter isNestedSlot).length
  | [] => rfl
  | s :: tl => by
    have ih := filterMap_slotChildId_len tl
    cases s <;> simp [List.filterMap_cons, List.filter_cons, slotChildId?, isNestedSlot, ih]

private theorem getElem_of_mem_filterMap_childId {cgid : Nat} :
    ∀ (sls : List SlotStatus), cgid ∈ sls.filterMap slotChildId? →
      ∃ (k : Nat) (hk : k < sls.length) (r o : Nat), sls[k]'hk = .nestedGroup cgid r o
  | [], h => by simp at h
  | s :: tl, h => by
    rw [List.filterMap_cons] at h
    cases s with
    | free _ | userAlloc _ _ _ =>
      dsimp only [slotChildId?] at h
      obtain ⟨k, hk, r, o, heq⟩ := getElem_of_mem_filterMap_childId tl h
      exact ⟨k + 1, Nat.succ_lt_succ hk, r, o, heq⟩
    | nestedGroup id1 r1 o1 =>
      dsimp only [slotChildId?] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact ⟨0, Nat.zero_lt_succ _, r1, o1, rfl⟩
      · obtain ⟨k, hk, r, o, heq⟩ := getElem_of_mem_filterMap_childId tl htl
        exact ⟨k + 1, Nat.succ_lt_succ hk, r, o, heq⟩

private theorem nodup_filterMap_childId_aux :
    ∀ (sls : List SlotStatus),
      (∀ k1 (hk1 : k1 < sls.length) k2 (hk2 : k2 < sls.length) cgid r1 o1 r2 o2,
        sls[k1]'hk1 = .nestedGroup cgid r1 o1 → sls[k2]'hk2 = .nestedGroup cgid r2 o2 → k1 = k2) →
      (sls.filterMap slotChildId?).Nodup
  | [], _ => List.nodup_nil
  | s :: tl, hinj => by
    have ih := nodup_filterMap_childId_aux tl fun k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 =>
      Nat.succ.inj (hinj (k1 + 1) (Nat.succ_lt_succ hk1) (k2 + 1) (Nat.succ_lt_succ hk2) cgid r1 o1 r2 o2 e1 e2)
    rw [List.filterMap_cons]
    cases s with
    | free _ | userAlloc _ _ _ => dsimp only [slotChildId?]; exact ih
    | nestedGroup cgid r1 o1 =>
      dsimp only [slotChildId?]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      obtain ⟨k, hk, r2, o2, heq⟩ := getElem_of_mem_filterMap_childId tl hm
      have h0 := hinj 0 (Nat.zero_lt_succ _) (k + 1) (Nat.succ_lt_succ hk) cgid r1 o1 r2 o2 rfl heq
      omega

theorem nestedSlots_le_children {st : MallocngState} (hsc : SlotChildSound st)
    (P Q : GroupDesc → Bool)
    (hmap : ∀ pg ∈ st.groups, P pg = true →
      ∀ cg ∈ st.groups, cg.mapPages = 0 → cg.sc < pg.sc →
        (∃ (k : Nat) (hk : k < pg.slots.length) (r o : Nat), pg.slots[k]'hk = .nestedGroup cg.groupId r o) →
        Q cg = true) :
    ((st.groups.filter P).map groupNestedSlots).sum ≤ (st.groups.filter Q).length := by
  let ps := st.groups.filter P
  have hps_nd : (ps.map GroupDesc.groupId).Nodup := nodup_groupId_filter P hsc.1
  have hps_sub : ∀ pg ∈ ps, pg ∈ st.groups ∧ P pg = true := fun pg h => List.mem_filter.mp h
  have hflat : ∀ l : List GroupDesc, (l.map GroupDesc.groupId).Nodup → (∀ pg ∈ l, pg ∈ st.groups) →
      (l.flatMap fun pg => pg.slots.filterMap slotChildId?).Nodup ∧
      (l.flatMap fun pg => pg.slots.filterMap slotChildId?).length = (l.map groupNestedSlots).sum := by
    intro l; induction l with
    | nil => intro _ _; exact ⟨List.nodup_nil, rfl⟩
    | cons pg tl ih =>
      intro hnd_l hsub_l
      rw [List.map_cons, List.nodup_cons] at hnd_l
      obtain ⟨ih_nd, ih_len⟩ := ih hnd_l.2 (fun x hx => hsub_l x (List.mem_cons_of_mem _ hx))
      have hpg_in := hsub_l pg List.mem_cons_self
      have hnd_pg : (pg.slots.filterMap slotChildId?).Nodup :=
        nodup_filterMap_childId_aux pg.slots fun k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 =>
          (hsc.2.2 pg hpg_in pg hpg_in k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2).2
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_append]
      refine ⟨List.nodup_append.mpr ⟨hnd_pg, ih_nd, fun cgid h1 cgid2 h2 heq => ?_⟩, ?_⟩
      · subst heq
        obtain ⟨k1, hk1, r1, o1, e1⟩ := getElem_of_mem_filterMap_childId pg.slots h1
        obtain ⟨pg2, hpg2_tl, h2'⟩ := List.mem_flatMap.mp h2
        obtain ⟨k2, hk2, r2, o2, e2⟩ := getElem_of_mem_filterMap_childId pg2.slots h2'
        have hid_eq := (hsc.2.2 pg hpg_in pg2 (hsub_l pg2 (List.mem_cons_of_mem _ hpg2_tl))
          k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2).1
        exact hnd_l.1 (hid_eq ▸ List.mem_map_of_mem hpg2_tl)
      · rw [ih_len]; unfold groupNestedSlots; rw [filterMap_slotChildId_len]
  obtain ⟨hnd_ids, hlen_ids⟩ := hflat ps hps_nd (fun pg h => (hps_sub pg h).1)
  have hnd_q : ((st.groups.filter Q).map GroupDesc.groupId).Nodup := nodup_groupId_filter Q hsc.1
  have hle := nodup_nat_len_le (ps.flatMap fun pg => pg.slots.filterMap slotChildId?)
    ((st.groups.filter Q).map GroupDesc.groupId) hnd_ids hnd_q fun cgid hm => by
      obtain ⟨pg, hpg_ps, hcid⟩ := List.mem_flatMap.mp hm
      obtain ⟨hpg_in, hP_pg⟩ := hps_sub pg hpg_ps
      obtain ⟨k, hk, r, o, heq⟩ := getElem_of_mem_filterMap_childId pg.slots hcid
      obtain ⟨cg, hcg_in, hid, hsc_lt, hmp0⟩ := hsc.2.1 pg hpg_in k hk cgid r o heq
      have hQ_cg := hmap pg hpg_in hP_pg cg hcg_in hmp0 hsc_lt ⟨k, hk, r, o, hid ▸ heq⟩
      exact hid ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨hcg_in, hQ_cg⟩)
  rw [hlen_ids, List.length_map] at hle; exact hle

theorem groupsSlotRel_filter_eq {gs0 gs1 : List GroupDesc} (hrel : GroupsSlotRel gs0 gs1)
    (p : GroupDesc → Bool) (w : GroupDesc → Nat)
    (hcong : ∀ g1 g2 : GroupDesc, g1.groupId = g2.groupId → g1.sc = g2.sc →
      g1.mapPages = g2.mapPages → g1.slots = g2.slots → p g1 = p g2 ∧ w g1 = w g2) :
    ((gs1.filter p).map w).sum = ((gs0.filter p).map w).sum ∧
    (gs1.filter p).length = (gs0.filter p).length := by
  obtain ⟨hlen, hpt⟩ := hrel
  induction gs0 generalizing gs1 with
  | nil => cases gs1 with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at hlen
  | cons g0 tl0 ih =>
    cases gs1 with
    | nil => simp at hlen
    | cons g1 tl1 =>
      have h0 := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      obtain ⟨e_id, e_sc, _, e_mp, _, e_sl⟩ := h0
      obtain ⟨hp_eq, hw_eq⟩ := hcong g1 g0 e_id e_sc e_mp e_sl
      obtain ⟨ih_s, ih_l⟩ := ih (Nat.succ.inj hlen) fun i hi1 hi0 => by
        simpa using hpt (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi0)
      simp only [List.filter_cons, hp_eq]; cases p g0 <;> simp [ih_s, ih_l, hw_eq]

theorem groupsSlotRel_map_gid_eq {gs0 gs1 : List GroupDesc} (hrel : GroupsSlotRel gs0 gs1) :
    gs1.map GroupDesc.groupId = gs0.map GroupDesc.groupId := by
  obtain ⟨hlen, hpt⟩ := hrel
  induction gs0 generalizing gs1 with
  | nil => cases gs1 <;> simp at hlen ⊢
  | cons g0 tl0 ih =>
    cases gs1 with
    | nil => simp at hlen
    | cons g1 tl1 =>
      have h0 := (hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).1
      simp only [List.getElem_cons_zero] at h0
      simp only [List.map_cons, h0]
      exact congrArg _ (ih (Nat.succ.inj hlen) fun i hi1 hi0 => by
        simpa using hpt (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi0))

theorem groupsSlotRel_preserves_free {st0 st1 : MallocngState}
    (h : GroupsSlotRel st0.groups st1.groups) :
    (st1.groups.map GroupDesc.physBytes).sum = (st0.groups.map GroupDesc.physBytes).sum ∧
    (st1.groups.filter (fun g => decide (0 < g.mapPages))).length =
      (st0.groups.filter (fun g => decide (0 < g.mapPages))).length ∧
    ∀ c, classFreeSlots st1 c = classFreeSlots st0 c := by
  have hf_id : ∀ gs : List GroupDesc, gs.filter (fun _ => true) = gs := fun gs => by
    induction gs with | nil => rfl | cons _ _ ih => simp [ih]
  have h1 := (groupsSlotRel_filter_eq h (fun _ => true) GroupDesc.physBytes fun _ _ _ _ e3 _ =>
    ⟨rfl, by unfold GroupDesc.physBytes; rw [e3]⟩).1
  rw [hf_id, hf_id] at h1
  have h2 := (groupsSlotRel_filter_eq h (fun g => decide (0 < g.mapPages)) (fun _ => 0)
    fun _ _ _ _ e3 _ => ⟨by simp [e3], rfl⟩).2
  exact ⟨h1, h2, fun c => (groupsSlotRel_filter_eq h (·.sc == c) groupFreeSlots
    fun _ _ _ e2 _ e4 => ⟨by rw [e2], by unfold groupFreeSlots; rw [e4]⟩).1⟩

theorem zeroMaskNoFree_of_groupsSlotRel {st0 st1 : MallocngState}
    (hrel : GroupsSlotRel st0.groups st1.groups)
    (hmasks : ∀ (i : Nat) (hi1 : i < st1.groups.length) (hi0 : i < st0.groups.length),
      (st1.groups[i]'hi1).availMask = (st0.groups[i]'hi0).availMask ∧
      (st1.groups[i]'hi1).freedMask = (st0.groups[i]'hi0).freedMask)
    (hz0 : ZeroMaskNoFree st0) : ZeroMaskNoFree st1 := fun c hc48 hf1 => by
  rw [(groupsSlotRel_preserves_free hrel).2.2 c]
  refine hz0 c hc48 fun g0 hg0 hgc => ?_
  obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
  have hi1 : i < st1.groups.length := hrel.1.symm ▸ hi0
  obtain ⟨ha1, hf1'⟩ := hf1 _ (List.getElem_mem hi1) ((hrel.2 i hi1 hi0).2.1.trans hgc)
  obtain ⟨ema, emf⟩ := hmasks i hi1 hi0; exact ⟨ema ▸ ha1, emf ▸ hf1'⟩

theorem allocSlotStepTrace_gid_sub {sc req : Nat} {st0 st1 : MallocngState}
    (htr : AllocSlotStepTrace sc req st0 st1) :
    ∀ g0 ∈ st0.groups, ∃ g1 ∈ st1.groups, g1.groupId = g0.groupId := by
  induction htr with
  | @reuse _ _ _ st' hgrps _ _ =>
    intro g0 hg0; obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    exact ⟨st'.groups[i]'(hgrps.1.symm ▸ hi0), List.getElem_mem _, (hgrps.2 i _ hi0).1⟩
  | @rootMmap _ _ _ _ _ _ prevGroups _ _ _ _ _ _ hprev hgrps' _ _ _ _ =>
    intro g0 hg0; obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    exact ⟨prevGroups[i]'(hprev.1.symm ▸ hi0),
      by rw [hgrps']; exact List.mem_append_left _ (List.getElem_mem _), (hprev.2 i _ hi0).1⟩
  | @nested _ _ _ _ _ pPos _ _ _ st3 _ _ pg' _ _ _ _ _ _ _ hrel2 _ _ _ hcommit ih =>
    obtain ⟨hpPos, _, _, _, hpg_gid, _, _, _, _, _, _, _, _, _, hgrps', _, _⟩ := hcommit
    intro g0 hg0; obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    obtain ⟨g3, hg3, hgid3⟩ := ih _ (List.getElem_mem (hrel2.1.1.symm ▸ hi0))
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg3
    by_cases hjp : j = pPos
    · subst hjp
      have hj' : j < (st3.groups.set j pg').length := by simp [hj]
      have hm := List.getElem_mem hj'; rw [List.getElem_set_self hj'] at hm
      exact ⟨pg', by rw [hgrps']; exact List.mem_append_left _ hm,
        hpg_gid.trans (hgid3.trans (hrel2.1.2 i _ hi0).1)⟩
    · have hj' : j < (st3.groups.set pPos pg').length := by simp [hj]
      have hm := List.getElem_mem hj'; rw [List.getElem_set_ne (Ne.symm hjp) hj'] at hm
      exact ⟨st3.groups[j]'hj, by rw [hgrps']; exact List.mem_append_left _ hm,
        hgid3.trans (hrel2.1.2 i _ hi0).1⟩

theorem trace_new_map0_sc_ge {sc req : Nat} {s0 s1 : MallocngState}
    (htr : AllocSlotStepTrace sc req s0 s1) :
    (∀ g1 ∈ s1.groups, g1.mapPages = 0 →
      (∃ g0 ∈ s0.groups, g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g0.mapPages = 0) ∨ sc ≤ g1.sc) ∧
    (∀ q0 ∈ s0.groups, ∀ k (hk0 : k < q0.slots.length) cgid r o,
      q0.slots[k]'hk0 = .nestedGroup cgid r o →
      ∃ q1 ∈ s1.groups, q1.groupId = q0.groupId ∧
        ∃ (hk1 : k < q1.slots.length), q1.slots[k]'hk1 = .nestedGroup cgid r o) := by
  induction htr with
  | reuse hgrps _ _ =>
    refine ⟨fun g1 hg1 hmp0 => Or.inl ?_, fun q0 hq0 k hk0 cgid r o heq => ?_⟩
    · obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
      have hi0 := hgrps.1 ▸ hi1; obtain ⟨e1, e2, _, e4, _⟩ := hgrps.2 i hi1 hi0
      exact ⟨_, List.getElem_mem hi0, e1, e2, e4 ▸ hmp0⟩
    · obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hq0
      have hi1 := hgrps.1.symm ▸ hi0; obtain ⟨e1, _, _, _, _, e6⟩ := hgrps.2 i hi1 hi0
      exact ⟨_, List.getElem_mem hi1, e1, e6.symm ▸ hk0, by simpa [e6] using heq⟩
  | @rootMmap _ _ _ _ _ _ prevGroups newG _ _ _ hmp _ hprev hgrps' _ _ _ _ =>
    refine ⟨fun g1 hg1 hmp0 => ?_, fun q0 hq0 k hk0 cgid r o heq => ?_⟩
    · rw [hgrps', List.mem_append] at hg1
      rcases hg1 with hp | hn
      · obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hp
        have hi0 := hprev.1 ▸ hi1; obtain ⟨e1, e2, _, e4, _⟩ := hprev.2 i hi1 hi0
        exact Or.inl ⟨_, List.getElem_mem hi0, e1, e2, e4 ▸ hmp0⟩
      · simp only [List.mem_singleton] at hn; subst g1; have := hmp.1; omega
    · obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hq0
      have hi1 := hprev.1.symm ▸ hi0; obtain ⟨e1, _, _, _, _, e6⟩ := hprev.2 i hi1 hi0
      refine ⟨prevGroups[i]'hi1, by rw [hgrps']; exact List.mem_append_left _ (List.getElem_mem hi1),
        e1, e6.symm ▸ hk0, by simpa [e6] using heq⟩
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds _ _ _ _ _ hrel2 _ _ _ hcommit ih =>
    obtain ⟨hg2, _⟩ := hrel2
    obtain ⟨hpPos, _, hpIdx_lt, hpSlot, hpg_gid, hpg_sc', _, hpg_mp, _,
      hpg_slots, hch_sc, _, _, _, hgrps', _, _⟩ := hcommit
    refine ⟨fun g1 hg1 hmp0 => ?_, fun q0 hq0 k hk0 cgid r o heq => ?_⟩
    · rw [hgrps', List.mem_append] at hg1
      rcases hg1 with hs3 | hc
      · have hg3 : ∃ x ∈ st3.groups, g1.groupId = x.groupId ∧ g1.sc = x.sc ∧ x.mapPages = 0 := by
          rcases List.mem_or_eq_of_mem_set hs3 with hin | rfl
          · exact ⟨g1, hin, rfl, rfl, hmp0⟩
          · exact ⟨st3.groups[pPos]'hpPos, List.getElem_mem hpPos, hpg_gid, hpg_sc', hpg_mp ▸ hmp0⟩
        obtain ⟨x, hx3, eid, esc, xmp0⟩ := hg3
        rcases ih.1 x hx3 xmp0 with ⟨g2, hg2_in, e1, e2, g2mp0⟩ | hpSc_le
        · obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg2_in
          have hi0 := hg2.1 ▸ hi2; obtain ⟨e1', e2', _, e4', _⟩ := hg2.2 i hi2 hi0
          exact Or.inl ⟨_, List.getElem_mem hi0, eid.trans (e1.trans e1'), esc.trans (e2.trans e2'), e4' ▸ g2mp0⟩
        · have := hsc_bounds.2.2.2.1; exact Or.inr (by omega)
      · simp only [List.mem_singleton] at hc; subst g1; rw [hch_sc]; exact Or.inr (Nat.le_refl _)
    · obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hq0
      have hi2 := hg2.1.symm ▸ hi0; obtain ⟨e1, _, _, _, _, e6⟩ := hg2.2 i hi2 hi0
      obtain ⟨q3, hq3, eq3_id, hk3, hq3_sl⟩ :=
        ih.2 (st2.groups[i]'hi2) (List.getElem_mem hi2) k (e6.symm ▸ hk0) cgid r o (by simpa [e6] using heq)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq3
      by_cases hjp : j = pPos
      · subst hjp
        have hkne : k ≠ pIdx := fun he => by
          subst he; rw [List.getElem?_eq_getElem hpIdx_lt] at hpSlot; injection hpSlot with hfr
          rw [hfr] at hq3_sl; nomatch hq3_sl
        have hp' : j < (st3.groups.set j pg').length := by simp [hpPos]
        refine ⟨pg', by rw [hgrps']; exact List.mem_append_left _ (by simpa using List.getElem_mem hp'),
          hpg_gid.trans (eq3_id.trans e1), by rw [hpg_slots, List.length_set]; exact hk3, ?_⟩
        simp only [hpg_slots, List.getElem_set_ne (Ne.symm hkne)]; exact hq3_sl
      · have hj' : j < (st3.groups.set pPos pg').length := by simp [hj]
        have hset_j : (st3.groups.set pPos pg')[j]'hj' = st3.groups[j]'hj := List.getElem_set_ne (Ne.symm hjp) hj'
        exact ⟨st3.groups[j]'hj, by rw [hgrps']; exact List.mem_append_left _ (hset_j ▸ List.getElem_mem hj'),
          eq3_id.trans e1, hk3, hq3_sl⟩

/-! ## 2. Finite `mallocng` Size-Class & Slab Table Facts -/

@[expose] def medIterCnt (sc k : Nat) : Nat :=
  let base := medHalve2Pure (sizeClassStride sc) 5
    (iterEvenHalve k (medCntTabBytes.getD (sc % 4) 0#8).toNat)
  if base == 1 && decide (sizeClassStride sc + 16 ≤ 2048) then 2 else base

theorem exactAllocSlotCnt_eq_medIterCnt {sc inUse : Nat} (hsc9 : 9 ≤ sc) :
    ∃ k ≤ 5, exactAllocSlotCnt sc inUse = medIterCnt sc k := by
  obtain ⟨k, hk5, hk_eq⟩ := medHalve1Pure_exists_iter inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat
  refine ⟨k, hk5, ?_⟩
  rw [exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 hsc9]
  unfold allocSlotCnt allocSlotBaseCnt medIterCnt
  simp only [show ¬ sc ≤ 8 by omega, ↓reduceIte, hk_eq]

private theorem req_le_64_sc_le_4_fin (r : Fin 65) : 1 ≤ r.val → sizeToClass r.val ≤ 4 := by
  revert r; decide

theorem slottedChoice_le_5_of_le_64 {req sc : Nat} (h1 : 1 ≤ req) (h64 : req ≤ 64)
    (hch : SlottedSizeClassChoice req sc) : sc ≤ 5 := by
  have hs0 : sizeToClass req ≤ 4 := req_le_64_sc_le_4_fin ⟨req, by omega⟩ h1
  rcases hch.to_or with rfl | rfl <;> omega

theorem large_root_pgLen_fin (sc : Fin 48) (k : Fin 6) :
    25 ≤ sc.val → ∀ cnt' ∈ [medIterCnt sc.val k.val, 2, 3, 5],
      isGuardedCntOverride sc.val (medIterCnt sc.val k.val) cnt' = true →
      Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc.val + 16) ≤ 1048576 ∧
      Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc.val + 16) ≤
        Arm64.Process.pageAlignUp (32 * sizeClassStride sc.val + 16) := by
  revert sc k; decide

theorem proc_pageAlignUp_eq (x : Nat) :
    Arm64.Process.pageAlignUp x = (x + 4095) / 4096 * 4096 := rfl

theorem stride_le_2032_of_med {c : Nat} (hm : isMedSc c = true) : sizeClassStride c ≤ 2032 := by
  rcases (isMedSc_iff c).mp hm with rfl | rfl | rfl <;> decide

theorem stride_lt48_fin (s : Fin 48) : sizeClassStride s.val ≤ 163824 := by revert s; decide

theorem units_le_stride_fin (sc : Fin 48) :
    16 * sizeClassUnits sc.val ≤ sizeClassStride sc.val := by revert sc; decide

theorem med_root_exact_fin (k : Fin 6) :
    ∀ sc ∈ ([15, 19, 23] : List Nat),
      let cnt := medIterCnt sc k.val
      2048 < cnt * sizeClassStride sc + 16 →
      let pg := Arm64.Process.pageAlignUp (cnt * sizeClassStride sc + 16)
      pg = medSlotWeight sc * cnt ∧ pg ≤ maxMedSlab sc ∧ 4096 ≤ pg := by
  revert k; decide

theorem mallocPhys_le_of_le_64_fin (r : Fin 65) :
    1 ≤ r.val → mallocPhysCost r.val ≤ 135168 ∧ mallocSlotsCost r.val = 32 := by
  revert r; decide

theorem req_le_maxMmapSlotReqAt_gib2 {req pa : Nat}
    (hge : MMAP_THRESHOLD ≤ req) (hpc : mallocPhysCost req ≤ pa)
    (hcap : pa ≤ VaGranularity.slotBytes .gib2) :
    req ≤ maxMmapSlotReqAt .gib2 := by
  have h1 : Arm64.Process.pageAlignUp (req + 20) + 16384 ≤ VaGranularity.slotBytes .gib2 := by
    unfold mallocPhysCost at hpc; simp only [Nat.not_lt.mpr hge, ↓reduceIte] at hpc; omega
  have h2 : req + 20 ≤ Arm64.Process.pageAlignUp (req + 20) := by
    rw [proc_pageAlignUp_eq]; omega
  have h3 : maxMmapSlotReqAt .gib2 = VaGranularity.slotBytes .gib2 - 4096 := rfl
  omega

/-! ## 3. Master `FreeBlockOpenPost` Survivor-Matching & Unmap-Split Theorems -/

theorem filter_mapped_sum_eq (p : GroupDesc → Bool) (fn : GroupDesc → Nat) (gs : List GroupDesc) :
    ((gs.filter (fun g => decide (0 < g.mapPages) && p g)).map fn).sum =
      ((gs.filter (fun g => decide (0 < g.mapPages))).map (fun g => if p g then fn g else 0)).sum := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    cases h1 : decide (0 < g.mapPages) <;> cases h2 : p g <;>
      simp [h1, h2, ih]

theorem filter_mapped_len_eq (p : GroupDesc → Bool) (gs : List GroupDesc) :
    (gs.filter (fun g => decide (0 < g.mapPages) && p g)).length =
      ((gs.filter (fun g => decide (0 < g.mapPages))).map (fun g => if p g then 1 else 0)).sum := by
  have h := filter_mapped_sum_eq p (fun _ => 1) gs
  have h1 : ∀ l : List GroupDesc, (l.map (fun _ => 1)).sum = l.length := fun l => by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
  rwa [h1] at h

/-- Unified survivor-matching extraction for any `FreeBlockOpenPost`: matches every surviving
`g' ∈ st2.groups` to its predecessor `g ∈ st.groups` preserving `(groupId, sc, mapPages,
parentSlot, slots.length)` with monotone user/nested/non-free slot counts and nested-slot pullback. -/
theorem freeBlockOpenPost_group_match
    {st st2 : MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    (∀ g' ∈ st2.groups, ∃ g ∈ st.groups,
      g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.mapPages = g.mapPages ∧ g'.parentSlot = g.parentSlot ∧
      ∃ (hlen : g'.slots.length = g.slots.length),
        groupUserSlots g' ≤ groupUserSlots g ∧
        groupNestedSlots g' ≤ groupNestedSlots g ∧
        groupNonFreeSlots g' ≤ groupNonFreeSlots g ∧
        groupFreeSlots g ≤ groupFreeSlots g' ∧
        (g'.groupId = (st.groups[gPos]'hgPos).groupId →
          (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
          groupUserSlots g' + 1 ≤ groupUserSlots g) ∧
        (∀ k (hk : k < g'.slots.length) cgid' preq' off',
          g'.slots[k]'hk = .nestedGroup cgid' preq' off' →
          ∃ preq0 off0, g.slots[k]'(hlen ▸ hk) = .nestedGroup cgid' preq0 off0)) := by
  let g0 := st.groups[gPos]'hgPos
  let stVac := vacateSlotState st gPos idx (vacatedHdr3 off)
  let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) }
  have hstVac_grps : stVac.groups = st.groups.set gPos g1 := by
    dsimp only [stVac]; unfold vacateSlotState; rw [List.getElem?_eq_getElem hgPos]
  obtain ⟨_, hsub⟩ := hpost.vac_counts_sub
  have hnd_st : (st.groups.map GroupDesc.groupId).Nodup := inv_groupId_nodup hinv
  have hgw_st := (mallocngStateInv_group_props hinv).1
  have hgw_st2 := (mallocngStateInv_group_props hpost.inv).1
  have hparent_st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvac_orig : ∀ gv ∈ stVac.groups, ∃ g ∈ st.groups,
      gv.groupId = g.groupId ∧ gv.sc = g.sc ∧ gv.lastIdx = g.lastIdx ∧
      gv.mapPages = g.mapPages ∧ gv.parentSlot = g.parentSlot ∧
      ∃ (hlen_vg : gv.slots.length = g.slots.length),
        groupUserSlots gv ≤ groupUserSlots g ∧
        (gv.groupId = g0.groupId → g0.slots[idx]'hidx = .userAlloc allocId req off →
          groupUserSlots gv + 1 ≤ groupUserSlots g) := by
    intro gv hgv; rw [hstVac_grps] at hgv
    obtain ⟨j, hj, hgv_eq⟩ := List.getElem_of_mem hgv
    have hj' : j < st.groups.length := by simpa only [List.length_set] using hj
    by_cases hjp : j = gPos
    · subst hjp
      have hgv1 : gv = g1 := by rw [← hgv_eq, List.getElem_set_self]
      subst hgv1
      refine ⟨g0, List.getElem_mem hgPos, rfl, rfl, rfl, rfl, rfl, by simp [g1], ?_, fun _ hsl => ?_⟩
      · unfold groupUserSlots
        refine filter_len_le_of_pointwise isUserSlot g1.slots g0.slots (by simp [g1]) fun k hk hu => ?_
        dsimp only [g1] at hu
        by_cases hki : k = idx
        · subst hki; rw [List.getElem_set_self] at hu; simp [isUserSlot] at hu
        · rwa [List.getElem_set_ne (Ne.symm hki)] at hu
      · unfold groupUserSlots
        have hrev : g0.slots = g1.slots.set idx (.userAlloc allocId req off) := by
          dsimp only [g1]; rw [List.set_set]; exact (List.set_getElem_self hidx).symm |> fun h => by rwa [hsl] at h
        have hidx1 : idx < g1.slots.length := by dsimp only [g1]; rw [List.length_set]; exact hidx
        have hf_g1 : isUserSlot (g1.slots[idx]'hidx1) = false := by simp [g1, isUserSlot]
        have hinc := filter_set_false_to_true isUserSlot g1.slots hidx1 (v := .userAlloc allocId req off) hf_g1 rfl
        rw [← hrev] at hinc; omega
    · have hgv_j : gv = st.groups[j]'hj' := by rw [← hgv_eq, List.getElem_set_ne (Ne.symm hjp)]
      subst hgv_j
      refine ⟨st.groups[j]'hj', List.getElem_mem hj', rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun hgid _ => ?_⟩
      exfalso
      have hpw : ∀ (xs : List Nat) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
          xs.Nodup → xs[a]'ha = xs[b]'hb → a = b := by
        intro xs; induction xs with
        | nil => intro a _ ha; nomatch ha
        | cons x tl ih =>
          intro a b ha hb hnd heq
          obtain ⟨hni, hnd'⟩ := List.nodup_cons.mp hnd
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hb)) hni
          | succ a' =>
            cases b with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ ha)) hni
            | succ b' =>
              simp only [List.getElem_cons_succ] at heq
              exact congrArg Nat.succ (ih a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) hnd' heq)
      have heq_j := hpw (st.groups.map GroupDesc.groupId) j gPos (by simp [hj']) (by simp [hgPos]) hnd_st
        (by simpa [g0] using hgid)
      exact hjp heq_j
  intro g' hg'
  obtain ⟨gv, hgv, hgid, hsc, hli, hmp, _, hreqs, hps, _⟩ := hsub g' hg'
  obtain ⟨g, hg, hgid0', hsc0', hli0', hmp0', hps0', hlen_v, hu_gv, hu_strict⟩ := hvac_orig gv hgv
  have hlen' : g'.slots.length = gv.slots.length := by
    have l1 := (hgw_st2 g' hg').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have l2 := (hgw_st g hg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hlen : g'.slots.length = g.slots.length := hlen'.trans hlen_v
  have hu_eq : groupUserSlots g' = groupUserSlots gv := by
    unfold groupUserSlots
    rw [userSlot_len_eq_reqs_len, userSlot_len_eq_reqs_len]; exact congrArg List.length hreqs
  have hnest_pull : ∀ k (hk : k < g'.slots.length) cgid' preq' off',
      g'.slots[k]'hk = .nestedGroup cgid' preq' off' →
      ∃ preq0 off0, g.slots[k]'(hlen ▸ hk) = .nestedGroup cgid' preq0 off0 := by
    intro k hk cgid' preq' off' h_eq
    have hsl_wf' := (hgw_st2 g' hg').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
    dsimp only at hsl_wf'; rw [h_eq] at hsl_wf'
    obtain ⟨cg', hcg', hcg'_id, _, _, hps', _⟩ := hsl_wf'.2.2.2.2
    obtain ⟨cgv, hcgv, hcgv_id, _, _, _, _, _, hps_v, _⟩ := hsub cg' hcg'
    obtain ⟨cg, hcg, hcg_id, _, _, _, hps_0, _⟩ := hvac_orig cgv hcgv
    have hcg_ps : cg.parentSlot = some (g.groupId, k) := by
      rw [← hps_0, ← hps_v, hps', hgid, hgid0']
    obtain ⟨pg, hpg, hpg_id, hk_pg, preq0, off0, hpg_sl⟩ := hparent_st cg hcg g.groupId k hcg_ps
    have hpg_eq : pg = g := mem_eq_of_gid hnd_st hpg hg hpg_id
    subst hpg_eq
    have hcid_eq : cg.groupId = cgid' := hcg_id.symm.trans (hcgv_id.symm.trans hcg'_id)
    exact ⟨preq0, off0, hcid_eq ▸ hpg_sl⟩
  have hn_le : groupNestedSlots g' ≤ groupNestedSlots g := by
    unfold groupNestedSlots
    refine filter_len_le_of_pointwise isNestedSlot g'.slots g.slots hlen fun k hk hn => ?_
    cases heq : g'.slots[k]'hk with
    | free _ | userAlloc _ _ _ => rw [heq] at hn; cases hn
    | nestedGroup cgid' preq' off' =>
      obtain ⟨_, _, h0⟩ := hnest_pull k hk cgid' preq' off' heq
      rw [h0]; rfl
  have hp1 := slot_len_partition g'.slots
  have hp0 := slot_len_partition g.slots
  have hnf_le : groupNonFreeSlots g' ≤ groupNonFreeSlots g := by
    unfold groupNonFreeSlots groupFreeSlots groupUserSlots groupNestedSlots at *; omega
  have hfr_le : groupFreeSlots g ≤ groupFreeSlots g' := by
    unfold groupFreeSlots groupUserSlots groupNestedSlots at *; omega
  exact ⟨g, hg, hgid.trans hgid0', hsc.trans hsc0', hmp.trans hmp0', hps.trans hps0',
    hlen, hu_eq ▸ hu_gv, hn_le, hnf_le, hfr_le,
    fun hgid0 hsl => hu_eq ▸ hu_strict (hgid.symm.trans hgid0) hsl, hnest_pull⟩

/-- Unified mapped-group accounting across `FreeBlockOpenPost`:
- when `0 < unmapPages`, yields the exact unmapped root `g_u ∈ st.groups` (`g_u.physBytes =
  unmapPages * 4096`, equal to `st.groups[gPos]` whenever `sc = MMAP_SC`) and proves exact
  difference for EVERY `(groupId, sc, mapPages)`-congruent weight `f`;
- when `unmapPages = 0`, proves exact equality for EVERY such `f`. -/
theorem freeBlockOpenPost_mapped_diff
    {st st2 : MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    (0 < unmapPages →
      ∃ g_u ∈ st.groups, 0 < g_u.mapPages ∧ g_u.physBytes = unmapPages * 4096 ∧
        ((st.groups[gPos]'hgPos).sc = MMAP_SC → g_u = st.groups[gPos]'hgPos) ∧
        (∀ (f : GroupDesc → Nat),
          (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → f x = f y) →
          ((st.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum =
            ((st2.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum + f g_u) ∧
        (∀ (f : GroupDesc → Nat),
          (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages →
            x.slots.length = y.slots.length → groupFreeSlots y ≤ groupFreeSlots x → f y ≤ f x) →
          ((st.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum ≤
            ((st2.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum + f g_u) ∧
        (∀ (f : GroupDesc → Nat),
          (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages →
            x.slots.length = y.slots.length → groupFreeSlots y ≤ groupFreeSlots x → f x ≤ f y) →
          ((st2.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum + f g_u ≤
            ((st.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum)) ∧
    (unmapPages = 0 →
      (∀ (f : GroupDesc → Nat),
        (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → f x = f y) →
        ((st.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum =
          ((st2.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum) ∧
      (∀ (f : GroupDesc → Nat),
        (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages →
          x.slots.length = y.slots.length → groupFreeSlots y ≤ groupFreeSlots x → f y ≤ f x) →
        ((st.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum ≤
          ((st2.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum) ∧
      (∀ (f : GroupDesc → Nat),
        (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages →
          x.slots.length = y.slots.length → groupFreeSlots y ≤ groupFreeSlots x → f x ≤ f y) →
        ((st2.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum ≤
          ((st.groups.filter (fun g => decide (0 < g.mapPages))).map f).sum)) := by
  have hmatch := freeBlockOpenPost_group_match hgPos hidx hinv hpost
  have hnd_st := inv_groupId_nodup hinv
  have hnd_st2 := inv_groupId_nodup hpost.inv
  let xs := st2.groups.filter (fun g => decide (0 < g.mapPages))
  let ys := st.groups.filter (fun g => decide (0 < g.mapPages))
  have hnd_xs : (xs.map GroupDesc.groupId).Nodup := nodup_groupId_filter _ hnd_st2
  have hnd_ys : (ys.map GroupDesc.groupId).Nodup := nodup_groupId_filter _ hnd_st
  have hxs_match : ∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId ∧ x.sc = y.sc ∧ x.mapPages = y.mapPages ∧
      x.slots.length = y.slots.length ∧ groupFreeSlots y ≤ groupFreeSlots x :=
    fun x hx => by
      obtain ⟨hx_in, hx_mp⟩ := List.mem_filter.mp hx
      obtain ⟨y, hy_in, hid, hsc, hmp, _, hlen, _, _, _, hfr, _⟩ := hmatch x hx_in
      exact ⟨y, List.mem_filter.mpr ⟨hy_in, hmp ▸ hx_mp⟩, hid, hsc, hmp, hlen, hfr⟩
  refine ⟨fun hunmap => ?_, fun hzero => ?_⟩
  · let g0 := st.groups[gPos]'hgPos
    let stVac := vacateSlotState st gPos idx (vacatedHdr3 off)
    let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) }
    have hstVac_grps : stVac.groups = st.groups.set gPos g1 := by
      dsimp only [stVac]; unfold vacateSlotState; rw [List.getElem?_eq_getElem hgPos]
    obtain ⟨gv_u, hgv_u, hmp_vu, hunm_eq, hnot_in2⟩ := hpost.unmapped_erased hunmap
    have hgu_ex : ∃ g_u ∈ st.groups, gv_u.groupId = g_u.groupId ∧ gv_u.mapPages = g_u.mapPages := by
      rw [hstVac_grps] at hgv_u
      rcases List.mem_or_eq_of_mem_set hgv_u with hm | rfl
      · exact ⟨gv_u, hm, rfl, rfl⟩
      · exact ⟨g0, List.getElem_mem hgPos, rfl, rfl⟩
    obtain ⟨g_u, hg_u, hgid_u, hmp_u⟩ := hgu_ex
    have hg_u_mp : 0 < g_u.mapPages := hmp_u ▸ hmp_vu
    have hg_u_ys : g_u ∈ ys := List.mem_filter.mpr ⟨hg_u, decide_eq_true hg_u_mp⟩
    obtain ⟨ys1, ys2, hys_split⟩ := List.append_of_mem hg_u_ys
    obtain ⟨hnd_ys', _⟩ := nodup_remove_mid_gid ys1 g_u ys2 (hys_split ▸ hnd_ys)
    have hmc_eq := hpost.mapped_count_eq; simp only [hunmap, ↓reduceIte] at hmc_eq
    have hlen_rem : xs.length = (ys1 ++ ys2).length := by
      have hl : ys.length = (ys1 ++ g_u :: ys2).length := congrArg List.length hys_split
      simp only [List.length_append, List.length_cons] at hl ⊢; dsimp only [xs, ys] at *; omega
    have hxs_rem : ∀ x ∈ xs, ∃ y ∈ ys1 ++ ys2, x.groupId = y.groupId ∧ x.sc = y.sc ∧
        x.mapPages = y.mapPages ∧ x.slots.length = y.slots.length ∧ groupFreeSlots y ≤ groupFreeSlots x :=
      fun x hx => by
        obtain ⟨y, hy, hid, hsc, hmp, hlen, hfr⟩ := hxs_match x hx
        have hne_u : y.groupId ≠ g_u.groupId := by
          rw [← hid, ← hgid_u]; exact hnot_in2 x (List.mem_filter.mp hx).1
        rw [hys_split, List.mem_append] at hy
        rcases hy with h1 | h2
        · exact ⟨y, List.mem_append_left _ h1, hid, hsc, hmp, hlen, hfr⟩
        · rcases List.mem_cons.mp h2 with rfl | htl
          · exact absurd rfl hne_u
          · exact ⟨y, List.mem_append_right _ htl, hid, hsc, hmp, hlen, hfr⟩
    have hunm_pb : g_u.physBytes = unmapPages * 4096 := by
      unfold GroupDesc.physBytes; rw [← hmp_u, ← hunm_eq]
    refine ⟨g_u, hg_u, hg_u_mp, hunm_pb, fun hg0_63 => ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · have hgw_st := (mallocngStateInv_group_props hinv).1
      obtain ⟨_, hg0_not_in2⟩ := hpost.mmap_and_refund.1 hg0_63
      have hg0_mp : 0 < g0.mapPages := ((hgw_st g0 (List.getElem_mem hgPos)).2.2.2.2.2.2.2.2.2.1 hg0_63).2.1
      have hg0_ys : g0 ∈ ys := List.mem_filter.mpr ⟨List.getElem_mem hgPos, decide_eq_true hg0_mp⟩
      symm; refine Classical.byContradiction fun hne_g => ?_
      have hg0_in_rem : g0 ∈ ys1 ++ ys2 := by
        rw [hys_split, List.mem_append] at hg0_ys
        rcases hg0_ys with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | htl
          · exact absurd rfl hne_g
          · exact List.mem_append_right _ htl
      let ind : GroupDesc → Nat := fun g => if g.groupId == g0.groupId then 1 else 0
      have hsum_ind := nodup_sub_sum_le ind (ys1 ++ ys2) xs hnd_ys' hnd_xs fun y hy => by
        obtain ⟨x, hx, hid_yx⟩ := (nodup_eq_len_surj hnd_xs hnd_ys' hlen_rem fun x hx =>
          let ⟨y', hy', hid', _⟩ := hxs_rem x hx; ⟨y', hy', hid'⟩) y hy
        exact ⟨x, hx, hid_yx, by dsimp only [ind]; rw [hid_yx]; exact Nat.le_refl _⟩
      have hxs_zero : (xs.map ind).sum = 0 := sum_eq_zero_of_all_zero fun n hn => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
        have hne_x : x.groupId ≠ g0.groupId := hg0_not_in2 x (List.mem_filter.mp hx).1
        dsimp only [ind]; simp [beq_false_of_ne hne_x]
      obtain ⟨r1, r2, hr_eq⟩ := List.append_of_mem hg0_in_rem
      have hrem_pos : 1 ≤ ((ys1 ++ ys2).map ind).sum := by
        rw [hr_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        dsimp only [ind]; simp; omega
      omega
    · have heq_rem := nodup_eq_len_sum_eq f xs (ys1 ++ ys2) hnd_xs hnd_ys' hlen_rem fun x hx =>
        let ⟨y, hy, hid, hsc, hmp, _⟩ := hxs_rem x hx; ⟨y, hy, hid, hf x y hid hsc hmp⟩
      have hsplit_sum : (ys.map f).sum = (ys1.map f).sum + f g_u + (ys2.map f).sum := by
        rw [hys_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
      have hrem_sum : (ys1.map f).sum + (ys2.map f).sum = (xs.map f).sum := by
        simpa only [List.map_append, List.sum_append] using heq_rem
      change (ys.map f).sum = (xs.map f).sum + f g_u; omega
    · have hle_rem := nodup_eq_len_sum_le f xs (ys1 ++ ys2) hnd_xs hnd_ys' hlen_rem fun x hx =>
        let ⟨y, hy, hid, hsc, hmp, hlen, hfr⟩ := hxs_rem x hx
        ⟨y, hy, hid, hf x y hid hsc hmp hlen hfr⟩
      have hsplit_sum : (ys.map f).sum = (ys1.map f).sum + f g_u + (ys2.map f).sum := by
        rw [hys_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
      have hrem_sum : (ys1.map f).sum + (ys2.map f).sum ≤ (xs.map f).sum := by
        simpa only [List.map_append, List.sum_append] using hle_rem
      change (ys.map f).sum ≤ (xs.map f).sum + f g_u; omega
    · have hle_rem := nodup_sub_sum_le f xs (ys1 ++ ys2) hnd_xs hnd_ys' fun x hx =>
        let ⟨y, hy, hid, hsc, hmp, hlen, hfr⟩ := hxs_rem x hx
        ⟨y, hy, hid, hf x y hid hsc hmp hlen hfr⟩
      have hsplit_sum : (ys.map f).sum = (ys1.map f).sum + f g_u + (ys2.map f).sum := by
        rw [hys_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
      have hrem_sum : (xs.map f).sum ≤ (ys1.map f).sum + (ys2.map f).sum := by
        simpa only [List.map_append, List.sum_append] using hle_rem
      change (xs.map f).sum + f g_u ≤ (ys.map f).sum; omega
  · have hmc_eq := hpost.mapped_count_eq
    have hnot_pos : ¬ (0 < unmapPages) := by omega
    simp only [hnot_pos, ↓reduceIte] at hmc_eq
    have hlen_xy : xs.length = ys.length := by dsimp only [xs, ys]; omega
    refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · exact nodup_eq_len_sum_eq f xs ys hnd_xs hnd_ys hlen_xy fun x hx =>
        let ⟨y, hy, hid, hsc, hmp, _⟩ := hxs_match x hx; ⟨y, hy, hid, hf x y hid hsc hmp⟩
    · exact nodup_eq_len_sum_le f xs ys hnd_xs hnd_ys hlen_xy fun x hx =>
        let ⟨y, hy, hid, hsc, hmp, hlen, hfr⟩ := hxs_match x hx
        ⟨y, hy, hid, hf x y hid hsc hmp hlen hfr⟩
    · exact nodup_sub_sum_le f xs ys hnd_xs hnd_ys fun x hx =>
        let ⟨y, hy, hid, hsc, hmp, hlen, hfr⟩ := hxs_match x hx
        ⟨y, hy, hid, hf x y hid hsc hmp hlen hfr⟩

theorem freeBlockOpenPost_freeMetaSupply_le {st st2 : MallocngState}
    {gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    freeMetaSupply st ≤ freeMetaSupply st2 := by
  have hmatch := freeBlockOpenPost_group_match hgPos hidx hinv hpost
  have hlen : st2.groups.length ≤ st.groups.length :=
    nodup_length_le_of_gid_sub st2.groups st.groups (inv_groupId_nodup hpost.inv) (inv_groupId_nodup hinv)
      fun g' hg' => let ⟨g, hg, hid, _⟩ := hmatch g' hg'; ⟨g, hg, hid⟩
  have hmb := hpost.meta_budget_eq; unfold freeMetaSupply; omega

/-! ## 4. `Gib2IfacePred` Conservation, Re-Budgeting, `realloc` Bridges, & `mkGib2PoolIface` -/

private theorem map_set_physBytes_eq (gs : List GroupDesc) {i : Nat} (hi : i < gs.length)
    (g' : GroupDesc) (hmp : g'.mapPages = (gs[i]'hi).mapPages) :
    (gs.set i g').map GroupDesc.physBytes = gs.map GroupDesc.physBytes :=
  map_set_eq_of_eq gs hi g' GroupDesc.physBytes (by unfold GroupDesc.physBytes; rw [hmp])

theorem gib2IfacePred_shiftMono : Gib2IfacePred.ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hp _ h => by dsimp only [Gib2IfacePred] at h ⊢; omega

theorem gib2IfacePred_slot_bound {st : MallocngState} {pa pe sa se : Nat}
    (h : Gib2IfacePred st pa pe sa se) : pa ≤ VaGranularity.slotBytes .gib2 := by
  dsimp only [Gib2IfacePred] at h; omega

theorem gib2IfacePred_slotted {st st'' : MallocngState} {pa pe sa se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD) (hpc : mallocPhysCost req ≤ pa)
    (h : Gib2IfacePred st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    Gib2IfacePred st'' (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, _, hextra, _, _, hst''⟩ := hstep
  have ⟨hpb_rem, _, _, htr⟩ := hextra.2.2.2.2.2.2
  have hneed_p := allocSlotPhysNeed_le_mallocPhysCost h1 hlt hsc48 hchoice.to_or
  have hcons := htr.1; unfold heapPhysUsed at hcons
  have hma'' : st''.metaAreas = st'.metaAreas := by rw [hst'']; rfl
  have hpb'' : st''.groups.map GroupDesc.physBytes = st'.groups.map GroupDesc.physBytes := by
    rw [hst'']; dsimp only [commitUserAllocState]; exact map_set_physBytes_eq st'.groups hgPos _ rfl
  dsimp only [Gib2IfacePred] at h ⊢; rw [hma'', hpb'']; omega

private theorem gib2_mmap_arith_fast {m gsum pa pe pg cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap) (hpc : pg + 16384 ≤ pa) :
    4096 * m + (gsum + pg) + (pa - (pg + 16384)) + ((pa + pe - pg) - (pa - (pg + 16384))) ≤ cap := by
  omega

private theorem gib2_mmap_arith_slow {m gsum pa pe pg physRem cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap) (hpc : pg + 16384 ≤ pa)
    (hhi : physRem ≤ pa + pe - pg - 4096) :
    4096 * (m + 1) + (gsum + pg) + (pa - (pg + 16384)) + (physRem - (pa - (pg + 16384))) ≤ cap := by
  omega

private theorem process_pageAlignUp_eq (x : Nat) :
    Arm64.Process.pageAlignUp x = Arm64.pageAlignUp x := rfl

set_option maxRecDepth 10000 in
theorem gib2IfacePred_mmap {st st' : MallocngState} {newG : GroupDesc}
    {pa pe sa se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req) (hpc : mallocPhysCost req ≤ pa)
    (h : Gib2IfacePred st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    Gib2IfacePred st' (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  have hpb_g := hstep.2.2.2.2.2.2.2.2.2.1
  have hgrps := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  have hout := hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlt : ¬ req < MMAP_THRESHOLD := Nat.not_lt.mpr hge
  have hcost_p : mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    rw [show mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 by
      unfold mallocPhysCost; simp only [hlt, ↓reduceIte]]
    rw [process_pageAlignUp_eq]
  have hsum' : (st'.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) := by
    rw [hgrps, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hpb_g]
  dsimp only [Gib2IfacePred] at h ⊢
  rw [hsum', hcost_p]; rw [hcost_p] at hpc
  rcases hout with hfast | hslow
  · rw [hfast.2.1, hfast.2.2.2.1]; exact gib2_mmap_arith_fast h hpc
  · rw [hslow.2.2.2.1]; exact gib2_mmap_arith_slow h hpc hslow.2.2.2.2.2.2.2.1

theorem gib2IfacePred_slotted_zero {st st'' : MallocngState} {pe se req physRem slotsRem : Nat}
    (_h1 : 1 ≤ req) (_hlt : req < MMAP_THRESHOLD)
    (h : Gib2IfacePred st 0 pe 0 se)
    (hstep : SlottedOpenStepAt .gib2 false req pe se st st'' physRem slotsRem) :
    Gib2IfacePred st'' 0 physRem 0 slotsRem := by
  obtain ⟨_, _, _, _, _, gPos, st', hgPos, _, _, _, _, hextra, _, _, hst''⟩ := hstep
  have hcons := hextra.2.2.2.2.2.2.2.2.2.1; unfold heapPhysUsed at hcons
  have hma'' : st''.metaAreas = st'.metaAreas := by rw [hst'']; rfl
  have hpb'' : st''.groups.map GroupDesc.physBytes = st'.groups.map GroupDesc.physBytes := by
    rw [hst'']; dsimp only [commitUserAllocState]; exact map_set_physBytes_eq st'.groups hgPos _ rfl
  dsimp only [Gib2IfacePred] at h ⊢; rw [hma'', hpb'']; omega

set_option maxRecDepth 10000 in
theorem gib2IfacePred_mmap_zero {st st' : MallocngState} {newG : GroupDesc}
    {pe se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req) (hpe : mallocPhysCost req ≤ pe)
    (h : Gib2IfacePred st 0 pe 0 se)
    (hstep : Mmap63OpenStepAt .gib2 false req pe se st st' newG physRem slotsRem) :
    Gib2IfacePred st' 0 physRem 0 slotsRem := by
  have hpb_g := hstep.2.2.2.2.2.2.2.2.2.1
  have hgrps := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  have hout := hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcost_p : mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    rw [show mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 by
      unfold mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]]
    rw [process_pageAlignUp_eq]
  have hsum' : (st'.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) := by
    rw [hgrps, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hpb_g]
  dsimp only [Gib2IfacePred] at h ⊢; rw [hsum']; rw [hcost_p] at hpe
  rcases hout with hfast | hslow
  · rw [hfast.2.1, hfast.2.2.2.1]; omega
  · have hhi : physRem ≤ pe - Arm64.pageAlignUp (req + 20) - 4096 := hslow.2.2.2.2.2.2.2.1
    rw [hslow.2.2.2.1]; omega

theorem gib2IfacePred_free {st st2 : MallocngState}
    {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hP : Gib2IfacePred st pa pe sa se)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    Gib2IfacePred st2 (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  have := hpost.meta_next.1; have := hpost.phys_sum; have := hpost.mmap_and_refund.2
  dsimp only [Gib2IfacePred] at hP ⊢; omega

theorem gib2IfacePred_inplace (oldReq pa sa : Nat) :
    ReallocInplaceStepAt .gib2 Gib2IfacePred Gib2IfacePred oldReq pa sa := by
  intro st pe se allocId newReq gPos idx off hgPos _ _ _ hP _ _ hle _ _ hpc _
  dsimp only [Gib2IfacePred] at hP ⊢
  have href_le : freePhysRefund oldReq ≤ reallocPhysCost newReq := freePhysRefund_le_mallocPhysCost hle
  let g' : GroupDesc :=
    { (st.groups[gPos]'hgPos) with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) }
  have hst' : inPlaceResizeState st gPos idx allocId newReq off =
      { st with groups := st.groups.set gPos g' } := by
    unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']; have hpb := map_set_physBytes_eq st.groups hgPos g' rfl
  dsimp only; rw [hpb]; omega

theorem gib2IfacePred_mremap (oldReq pa sa : Nat) :
    ReallocMremapStepAt .gib2 Gib2IfacePred Gib2IfacePred oldReq pa sa := by
  intro st pe se allocId newReq gPos off hgPos hidx0 newBase newPages hinv _ hP hsl0 hsc hmp hnp _ hthr _ hpc _ _ _ _
  dsimp only [Gib2IfacePred] at hP ⊢
  have hgw := (mallocngStateInv_group_props hinv).1 (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx0 hsl0
  have hmono : mmapAllocPageBytes newReq (16 * off) ≤ mmapAllocPageBytes newReq 4080 := by
    have hoff := hsf.off_ok.1 hsc
    unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
  have hub4080 : mmapAllocPageBytes newReq 4080 ≤ newReq + 20 + 4080 + 4096 - 1 :=
    Nat.div_mul_le_self (newReq + 20 + 4080 + 4096 - 1) 4096
  have hlb0 : newReq + 20 ≤ Arm64.Process.pageAlignUp (newReq + 20) := by
    have h0 := mmapAllocPageBytes_ge newReq 0
    unfold mmapAllocPageBytes at h0; simpa only [Nat.add_zero] using h0
  have hlt : ¬ newReq < MMAP_THRESHOLD := Nat.not_lt.mpr hthr
  have hpc' : Arm64.Process.pageAlignUp (newReq + 20) + 16384 ≤ pa := by
    unfold reallocPhysCost mallocPhysCost at hpc; simpa only [hlt, ↓reduceIte] using hpc
  have hnp_le_pa : newPages * 4096 ≤ pa := by omega
  let g' : GroupDesc :=
    mremapResizeGroup (st.groups[gPos]'hgPos) newBase newPages allocId newReq off
  have hst' : mremapResizeState st gPos newBase newPages allocId newReq off =
      { st with groups := st.groups.set gPos g' } := by
    unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']; have hsum_set := map_sum_set_eq st.groups hgPos g' GroupDesc.physBytes
  have hpb_old : (st.groups[gPos]'hgPos).physBytes = (st.groups[gPos]'hgPos).mapPages * 4096 := rfl
  have hpb_new : g'.physBytes = newPages * 4096 := rfl
  rw [hpb_old, hpb_new] at hsum_set; dsimp only; omega

theorem mallocngHeapCoreP_rebudget {vg : VaGranularity} {P Q : HeapStatePred}
    {γ : GName} {pl : LinkPlacement} {pa1 pa2 sa1 sa2 : Nat}
    (h : ∀ st pe1 se1, MallocngStateInv st → P st pa1 pe1 sa1 se1 →
      ∃ pe2 se2, pa2 + pe2 = pa1 + pe1 ∧ sa2 + se2 = sa1 + se1 ∧ Q st pa2 pe2 sa2 se2) :
    MallocngHeapCorePAt vg P γ pl pa1 sa1 ⊢ MallocngHeapCorePAt vg Q γ pl pa2 sa2 := by
  unfold MallocngHeapCorePAt
  refine sepExists_elim fun st => sepExists_elim fun pe1 =>
    sepExists_elim fun se1 => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  obtain ⟨pe2, se2, hp_eq, hs_eq, hQ⟩ := h st pe1 se1 hinv hP
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  rw [← hp_eq, ← hs_eq]
  exact pure_sepConj_intro_left ⟨hinv, by omega, hQ⟩ Entails.rfl

theorem mallocngHeapP_rebudget {vg : VaGranularity} {P Q : HeapStatePred}
    {γ : GName} {pl : LinkPlacement} {pa1 pa2 sa1 sa2 : Nat}
    (h : ∀ st pe1 se1, MallocngStateInv st → P st pa1 pe1 sa1 se1 →
      ∃ pe2 se2, pa2 + pe2 = pa1 + pe1 ∧ sa2 + se2 = sa1 + se1 ∧ Q st pa2 pe2 sa2 se2) :
    MallocngHeapPAt vg P γ pl pa1 sa1 ⊢ MallocngHeapPAt vg Q γ pl pa2 sa2 := by
  unfold MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe1 =>
    sepExists_elim fun se1 => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  obtain ⟨pe2, se2, hp_eq, hs_eq, hQ⟩ := h st pe1 se1 hinv hP
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  rw [← hp_eq, ← hs_eq]
  exact pure_sepConj_intro_left ⟨hinv, by omega, hQ⟩ Entails.rfl

theorem mallocngHeapPAt_gib2_with_bound (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (pa sa : Nat) :
    MallocngHeapPAt .gib2 P γ pl pa sa ⊢
      ⌜pa ≤ maxHeapPhysInit .gib2⌝ ∗ MallocngHeapPAt .gib2 P γ pl pa sa := by
  unfold MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  refine pure_sepConj_intro_left (by omega) ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap, hP⟩ Entails.rfl

theorem heapPAt_shift_up {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {pa0 sa0 : Nat}
    (hbound : ∀ st pe se, P st 0 pe 0 se → pa0 ≤ pe ∧ sa0 ≤ se)
    (hreb : ∀ st pe se, pa0 ≤ pe → sa0 ≤ se → P st 0 pe 0 se → P st pa0 (pe - pa0) sa0 (se - sa0)) :
    MallocngHeapPAt .gib2 P γ pl 0 0 ⊢ MallocngHeapPAt .gib2 P γ pl pa0 sa0 :=
  mallocngHeapP_rebudget fun st pe se _ hP =>
    let ⟨hpa, hsa⟩ := hbound st pe se hP
    ⟨pe - pa0, se - sa0, by omega, by omega, hreb st pe se hpa hsa hP⟩

private theorem elim_pure_4th {A B C D Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D ⊢ Q)) : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D))
    (pure_sepConj_elim_left h)

theorem libc_realloc_null_p_gib2_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) pa sa 4880))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ)
        physAvail slotsAvail 4960) := by
  rw [hpl.sym_libc_realloc]
  exact libc_realloc_null_atom_ok (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ)
    physAvail slotsAvail hpl hcode_lr
    (VerifiedLibraries.Mallocng.mallocngHeapPAt_dup_tpidr .gib2 P γ pl physAvail slotsAvail)
    (h_malloc physAvail slotsAvail)

theorem realloc_null_p_gib2_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) pa sa 4880))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ)
        physAvail slotsAvail 4960) :=
  realloc_wrap_sym_ok hpl hcode_wrap
    (libc_realloc_null_p_gib2_sym_ok hpl hcode_lr h_malloc physAvail slotsAvail)

theorem libc_realloc_grow_p_gib2_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    (hP_mono : P.ShiftMono) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt .gib2 P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt .gib2 P P oldReq physAvail slotsAvail)
    (hP_slot : ∀ st pe se, MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit .gib2 →
      P st physAvail pe slotsAvail se → physAvail ≤ VaGranularity.slotBytes .gib2) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ)
        ptr bs oldReq physAvail slotsAvail 4960) := by
  refine AbiCallOk.conseq
    (spec := reallocGrowSlotStepSpecAt .gib2 (MallocngHeapPAt .gib2 P γ pl)
      (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960)
    (spec' := reallocGrowSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ)
      ptr bs oldReq physAvail slotsAvail 4960)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (libc_realloc_grow_slot_pqr_sym_ok_at (vg := .gib2) (P := P) (Q := P) (R := P)
      hpl deps hP_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx h_malloc h_free
      ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap (hva_guard := by intros; trivial))
  dsimp only [reallocGrowSpec, reallocGrowSlotStepSpecAt]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (mallocngHeapPAt_with_slot_bound .gib2 P γ pl physAvail slotsAvail hP_slot)))) ?_
  exact elim_pure_4th fun hcap =>
    pure_sepConj_intro_left
      ⟨h1, h2, h3, h4, h5, h6,
        VerifiedLibraries.Mallocng.mmapAllocPageBytes_le_gib2_of_reallocPhysCost h7 hcap, h7, h8⟩
      Entails.rfl

theorem realloc_grow_p_gib2_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    (hP_mono : P.ShiftMono)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt .gib2 P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt .gib2 P P oldReq physAvail slotsAvail)
    (hP_slot : ∀ st pe se, MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit .gib2 →
      P st physAvail pe slotsAvail se → physAvail ≤ VaGranularity.slotBytes .gib2) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ)
        ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_sym_ok hpl hcode_wrap
    (libc_realloc_grow_p_gib2_sym_ok hpl deps hP_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
      h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap hP_slot)

/-! ### Generic `.gib2` Pool `MallocngIface` & `AllocIface` Constructors -/

abbrev gib2PoolCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) : SepProp :=
  MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx
    auxvPtr pairs randPtr rand16 secureByte

theorem gib2Pool_ctx_atoms {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    let ctx := gib2PoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte
    (ctx ⊢ CodeAtomLoaded reallocAtom pl) ∧ (ctx ⊢ CodeAtomLoaded libc_reallocAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded freeAtom pl) ∧ (ctx ⊢ CodeAtomLoaded libc_freeAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) ∧
    (ctx ⊢ (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx) ∧
    (ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold gib2PoolCtx MallocngCodeRodataCtx; sep_frame
  · exact Entails.trans (show gib2PoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte ⊢
        LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
      unfold gib2PoolCtx MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame) need_locks_zero_of_libcCtx

/-- Bundled step-conservation proof obligations turning any `.gib2` `HeapStatePred P` into a full
`MallocngIface onExit pl` (`4880`/`4960`/`1680` stack needs) and `AllocIface onExit pl ctx`. -/
structure Gib2PoolPredLaws (P : HeapStatePred) : Prop where
  shiftMono : P.ShiftMono
  slot_bound : ∀ {st pa pe sa se}, MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit .gib2 →
    P st pa pe sa se → pa ≤ VaGranularity.slotBytes .gib2
  slotted_step : ∀ {st st'' pa pe sa se req physRem slotsRem},
    1 ≤ req → req < MMAP_THRESHOLD → mallocPhysCost req ≤ pa → mallocSlotsCost req ≤ sa →
    MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit .gib2 →
    P st pa pe sa se →
    SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem →
    P st'' (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req))
  mmap_step : ∀ {st st' newG pa pe sa se req physRem slotsRem},
    MMAP_THRESHOLD ≤ req → req ≤ MAX_MALLOC_REQ →
    mallocPhysCost req ≤ pa → mallocSlotsCost req ≤ sa →
    MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit .gib2 →
    P st pa pe sa se →
    Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem →
    P st' (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req))
  free_step : ∀ {st st2 pa pe sa se gPos idx allocId req off unmapPages}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
    MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit .gib2 →
    P st pa pe sa se →
    (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
    FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
    P st2 (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0))
  inplace_step : ∀ oldReq pa sa, ReallocInplaceStepAt .gib2 P P oldReq pa sa
  mremap_step : ∀ oldReq pa sa, ReallocMremapStepAt .gib2 P P oldReq pa sa

theorem gib2Pool_libc_malloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    {P : HeapStatePred} (hlaws : Gib2PoolPredLaws P) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl")
      (gib2PoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (mallocNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) pa sa 4880) :=
  libc_malloc_impl_pq_fullrange_sym_ok_at (vg := .gib2) (P := P) (Q := P) hpl
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) Entails.rfl pa sa
    (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv hcap hP hstep =>
      hlaws.slotted_step h1 hlt hpc hsc hinv hcap hP hstep)
    (fun _ _ _ _ _ _ _ _ hge hmax hpc hsc hinv hcap hP hstep =>
      hlaws.mmap_step hge hmax hpc hsc hinv hcap hP hstep)
    (fun _ _ _ _ hinv hcap hP => hlaws.slot_bound hinv hcap hP)
    (fun _ _ _ _ _ _ => metaShiftGuardAt_gib2 _ _ ▸ trivial)

theorem gib2Pool_malloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    {P : HeapStatePred} (hlaws : Gib2PoolPredLaws P) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "malloc")
      (gib2PoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (mallocNonOomSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) pa sa 4880) :=
  malloc_pq_fullrange_sym_ok_at (vg := .gib2) (P := P) (Q := P) (γ := γ) hpl
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) Entails.rfl pa sa
    (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv hcap hP hstep =>
      hlaws.slotted_step h1 hlt hpc hsc hinv hcap hP hstep)
    (fun _ _ _ _ _ _ _ _ hge hmax hpc hsc hinv hcap hP hstep =>
      hlaws.mmap_step hge hmax hpc hsc hinv hcap hP hstep)
    (fun _ _ _ _ hinv hcap hP => hlaws.slot_bound hinv hcap hP)
    (fun _ _ _ _ _ _ => metaShiftGuardAt_gib2 _ _ ▸ trivial)

theorem gib2Pool_libc_free_blk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    {P : HeapStatePred} (hlaws : Gib2PoolPredLaws P) (p : BitVec 64) (r pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free")
      (gib2PoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (freeBlockBudgetSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngBlock γ) p r pa sa 1680) := by
  obtain ⟨_, _, _, hc_lf, hc_nf, hsc, _, hd, hnl0⟩ :=
    gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
  exact libc_free_block_pq_sym_ok_at (vg := .gib2) (P := P) (Q := P) hpl
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hc_lf hc_nf hsc hnl0 hd p r pa sa
    (fun _ _ _ _ _ _ _ _ _ hgPos hidx hinv hcap hP hsl _ hpost =>
      hlaws.free_step hgPos hidx hinv hcap hP hsl hpost)

/-- Unified `MallocngIface onExit pl` constructor for ANY `.gib2` `HeapStatePred P` satisfying
`Gib2PoolPredLaws P`. All structural fields (`Ctx`, `Heap`, `HeapCore`, `Block`, `*StackNeed`) are
definitionally (`rfl`) exposed. -/
@[expose] def mkGib2PoolIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (P : HeapStatePred) (hlaws : Gib2PoolPredLaws P) : MallocngIface onExit pl where
  Ctx := MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx
    auxvPtr pairs randPtr rand16 secureByte
  Heap := MallocngHeapPAt .gib2 P γ pl
  HeapCore := MallocngHeapCorePAt .gib2 P γ pl
  Block := MallocngBlock γ
  heap_eq_errno_sep := MallocngHeapPAt_eq_errno_sep .gib2 P γ pl
  Heap_mono := MallocngHeapPAt_mono hlaws.shiftMono
  HeapCore_mono := MallocngHeapCorePAt_mono hlaws.shiftMono
  mallocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  mallocStackNeed_le := by decide
  reallocStackNeed_le := by decide
  freeStackNeed_le := by decide
  malloc_ok := gib2Pool_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws
  libc_malloc_impl_ok := gib2Pool_libc_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws
  realloc_null_ok := fun pa sa => by
    obtain ⟨hc1, hc2, _⟩ := gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact realloc_null_p_gib2_sym_ok hpl hc1 hc2
      (gib2Pool_libc_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws) pa sa
  libc_realloc_null_ok := fun pa sa => by
    obtain ⟨_, hc2, _⟩ := gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact libc_realloc_null_p_gib2_sym_ok hpl hc2
      (gib2Pool_libc_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws) pa sa
  realloc_ok := fun ptr bs oldReq pa sa => by
    obtain ⟨hc1, hc2, _, _, _, hsc, hdeb, hd, _⟩ :=
      gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact realloc_grow_p_gib2_sym_ok hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      hlaws.shiftMono hc1 hc2 hsc hdeb hd
      (gib2Pool_libc_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws)
      (gib2Pool_libc_free_blk_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws)
      ptr bs oldReq pa sa (hlaws.inplace_step oldReq pa sa) (hlaws.mremap_step oldReq pa sa)
      (fun _ _ _ hinv hcap hP => hlaws.slot_bound hinv hcap hP)
  libc_realloc_ok := fun ptr bs oldReq pa sa => by
    obtain ⟨_, hc2, _, _, _, hsc, hdeb, hd, _⟩ :=
      gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact libc_realloc_grow_p_gib2_sym_ok hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      hlaws.shiftMono hc2 hsc hdeb hd
      (gib2Pool_libc_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws)
      (gib2Pool_libc_free_blk_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ hlaws)
      ptr bs oldReq pa sa (hlaws.inplace_step oldReq pa sa) (hlaws.mremap_step oldReq pa sa)
      (fun _ _ _ hinv hcap hP => hlaws.slot_bound hinv hcap hP)
  free_ok := fun rf pa sa => by
    obtain ⟨_, _, hc1, hc2, hc3, hsc, _, hd, hnl0⟩ :=
      gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact free_p_sym_ok_at (vg := .gib2) (γ := γ) hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      hc1 hc2 hc3 hsc hnl0 hd rf pa sa
      (fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv hcap hP hsl _ hpost =>
        hlaws.free_step hgPos hidx hinv hcap hP hsl hpost)
  libc_free_ok := fun rf pa sa => by
    obtain ⟨_, _, _, hc2, hc3, hsc, _, hd, hnl0⟩ :=
      gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact libc_free_p_sym_ok_at (vg := .gib2) (γ := γ) hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      hc2 hc3 hsc hnl0 hd rf pa sa
      (fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv hcap hP hsl _ hpost =>
        hlaws.free_step hgPos hidx hinv hcap hP hsl hpost)

theorem gib2Pool_rust_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hsn : m.mallocStackNeed = 4880)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa 4880) := by
  simpa [hsn] using rust_alloc_in_runtime_ctx m pa sa hplR hrt hm

theorem gib2Pool_rust_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hsn : m.reallocStackNeed = 4960)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq pa sa 4960) := by
  simpa [hsn] using rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hplR hrt hm

theorem gib2Pool_rust_dealloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hsn : m.freeStackNeed = 1680)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa 1680) := by
  simpa [hsn] using rust_dealloc_block_in_runtime_ctx m ptr req pa sa hplR hrt hm

/-- Canonical `AllocIface onExit pl ctx` produced from any `.gib2` `HeapStatePred P` satisfying
`Gib2PoolPredLaws P` under `RuntimePlacement` + `RuntimeLoadedCtx`. -/
@[expose] def mkPoolAllocIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (P : HeapStatePred) (hlaws : Gib2PoolPredLaws P)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ gib2PoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte) :
    AllocIface onExit pl ctx :=
  let m := mkGib2PoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ P hlaws
  AllocIface.ofMallocng m 4880 4960 1680
    (gib2Pool_rust_alloc_ok m rfl hplR hrt hm)
    (gib2Pool_rust_realloc_ok m rfl hplR hrt hm)
    (gib2Pool_rust_dealloc_ok m rfl hplR hrt hm)

/-- Generic `__rust_alloc` → `_rdl_alloc` → `malloc` shim lifting for ANY open pool-step `malloc`
contract (`align ≤ 16 ∧ align ≤ req` fast path, `req ≤ maxMallocReqAt .gib2`). -/
theorem rust_alloc_of_malloc_open_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (reqCond : Nat → Prop) (hreq_max : ∀ r, reqCond r → 1 ≤ r ∧ r ≤ maxMallocReqAt .gib2)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sn : Nat)
    (hmalloc : ∀ r, reqCond r →
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocOpenPoolStepSpecAt .gib2 (fun req => req = r ∧ reqCond req)
          heapIn (heapOut r) block sn)) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      { stackNeed := sn
        pre := fun rb =>
          ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧ reqCond rb.x0.toNat⌝ ∗ heapIn
        post := fun rb rb' =>
          let req := rb.x0.toNat
          let ptr := rb'.x0
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗ block ptr req ∗ heapOut req } := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]
  have hven := hplR.ven_rdl_alloc
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only
  refine Reaches.mono_pre (P' :=
      ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧ reqCond rb.x0.toNat⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn ∗ heapIn))
    (by sep_perm) (Reaches.pure_left fun ⟨ha16, ha_req, hcond⟩ => ?_)
  obtain ⟨hr1, hr_max⟩ := hreq_max rb.x0.toNat hcond
  sym_steps
  sym_branch hbr1
  · exfalso; simp [BitVec.lt_def] at hbr1; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      have hpre_m : (rb.x0.toNat = rb.x0.toNat ∧ reqCond rb.x0.toNat) ∧ rb.x0.toNat ≤ maxMallocReqAt .gib2 :=
        ⟨⟨rfl, hcond⟩, hr_max⟩
      sym_call (hmalloc rb.x0.toNat hcond)

end LibsignalBinary.Proofs.Common.PoolPotentialCore
