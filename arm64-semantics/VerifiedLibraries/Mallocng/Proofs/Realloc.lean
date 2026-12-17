/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.Mallocng.Proofs.ReallocFallback
import VerifiedLibraries.Mallocng.Proofs.ReallocEntry
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlace
import VerifiedLibraries.Mallocng.Proofs.ReallocMremapA
import VerifiedLibraries.Mallocng.Proofs.ReallocMremap
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64ErasedSteps

/-!
# Top-Level `__libc_realloc` and `realloc` Verification (`Realloc`)

Composes all ProofLib V4 `VerifiedLibraries/Mallocng` `realloc` proofs (`stackNeed := 4960`):
1. `realloc_wrap_v4_ok` / `realloc_wrap_v4_noTpidr_ok`: V4 tail-call wrapper lifting across `reallocAtom`.
2. `libc_realloc_null_sym_ok` & `realloc_null_sym_ok`: `realloc(NULL, req)` (`reallocNullNonOomSpec`).
3. `libc_realloc_grow_sym_ok` & `realloc_grow_sym_ok`: `realloc(ptr, newReq)` (`reallocGrowSpec`)
   across in-place slack resize, `MMAP_SC` same-page / `mremap(MREMAP_MAYMOVE)` resize, and
   `__libc_malloc_impl + memcpy + __libc_free` fallback.
4. `libc_realloc_full_sym_ok` & `realloc_full_sym_ok`: specialized fully-initialized buffer contract
   (`reallocFullSpec`, `oldReq = bs.length`).
-/

set_option autoImplicit false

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

/-! ## 1. Internal V4 Context & `tpidr` Helpers -/

private theorem mallocngHeapPAt_dup_tpidr (vg : VaGranularity) (P : HeapStatePred) (γ : GName)
    (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapPAt vg P γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeapPAt vg P γ pl pa sa := by
  rw [MallocngHeapPAt_eq_errno_sep]
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_frame

private theorem mallocngHeapAt_dup_tpidr (vg : VaGranularity) (γ : GName)
    (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapAt vg γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeapAt vg γ pl pa sa := by
  rw [← MallocngHeapPAt_true_fn_eq]
  exact mallocngHeapPAt_dup_tpidr vg (fun _ _ _ _ _ => True) γ pl pa sa

private theorem mallocngHeapP_dup_tpidr (P : HeapStatePred) (γ : GName)
    (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapP P γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeapP P γ pl pa sa := by
  rw [← MallocngHeapPAt_gib64]
  exact mallocngHeapPAt_dup_tpidr .gib64 P γ pl pa sa

private theorem mallocngHeap_dup_tpidr (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeap γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeap γ pl pa sa := by
  rw [← MallocngHeapAt_gib64]
  exact mallocngHeapAt_dup_tpidr .gib64 γ pl pa sa

private theorem sep_dup_tpidr_of_right {A B : SepProp}
    (hB : B ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ B) :
    (A ∗ B) ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ (A ∗ B) := by
  refine Entails.trans (sepConj_mono_right A hB) ?_
  rw [sepExists_sepConj_right]
  exact sepExists_mono fun _ => by sep_frame

private theorem abiCallOk_with_pers_pre {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx P : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => P ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre ?_ (hok rb spec.stackNeed hsp (Nat.le_refl _))
  dsimp only
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hP)) (by sep_frame)

private theorem elim_pure_4th {A B C D Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D ⊢ Q)) : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) ⊢ Q := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D)) := by sep_perm
  rw [heq]; exact pure_sepConj_elim_left h

/-! ## 2. Public Rebudgeting, Spec Contracts, & V4 `realloc` Tail-Call Wrapper -/

public section

theorem mmapAllocPageBytes_le_maxLargeVmaBytes_of_maxMallocReqAt {vg : VaGranularity} {req : Nat}
    (h : req ≤ maxMallocReqAt vg) :
    Pure.mmapAllocPageBytes req 4080 ≤ vg.maxLargeVmaBytes := by
  cases vg <;>
    (unfold maxMallocReqAt VaGranularity.maxLargeVmaBytes VaGranularity.maxVmaBytes
      VaGranularity.mib64LargeMaxVmaBytes Pure.MAX_MALLOC_REQ
      Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize at *;
     dsimp only at *; omega)

theorem mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt {vg : VaGranularity} {req : Nat}
    (hvg : vg ≠ .mib64) (h : req ≤ maxMallocReqAt vg) :
    Pure.mmapAllocPageBytes req 4080 ≤ vg.maxVmaBytes := by
  cases vg with
  | mib64 => exact absurd rfl hvg
  | gib64 | gib2 | gib1 | mib512 | mib256 =>
    exact mmapAllocPageBytes_le_maxLargeVmaBytes_of_maxMallocReqAt h

/-- Rebudgets `(pa1, sa1)` into `(pa2, sa2)` across `(physExtra, slotsExtra)` inside `MallocngHeapCorePAt`. -/
theorem MallocngHeapCorePAt_rebudget {vg : VaGranularity} {P Q : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {pa1 sa1 pa2 sa2 : Nat}
    (himp : ∀ st pe1 se1, Pure.MallocngStateInv st → P st pa1 pe1 sa1 se1 →
      ∃ pe2 se2, pa2 + pe2 = pa1 + pe1 ∧ sa2 + se2 = sa1 + se1 ∧ Q st pa2 pe2 sa2 se2) :
    MallocngHeapCorePAt vg P γ pl pa1 sa1 ⊢ MallocngHeapCorePAt vg Q γ pl pa2 sa2 := by
  unfold MallocngHeapCorePAt
  refine sepExists_elim fun st => sepExists_elim fun pe1 =>
    sepExists_elim fun se1 => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  obtain ⟨pe2, se2, hp_eq, hs_eq, hQ⟩ := himp st pe1 se1 hinv hP
  refine Entails.trans ?_ (sepExists_intro _ st); refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2); refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv, by omega, hQ⟩ ?_
  rw [hp_eq, hs_eq]; exact Entails.rfl

/-- Rebudgets `(pa1, sa1)` into `(pa2, sa2)` across `(physExtra, slotsExtra)` inside `MallocngHeapPAt`. -/
theorem MallocngHeapPAt_rebudget {vg : VaGranularity} {P Q : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {pa1 sa1 pa2 sa2 : Nat}
    (himp : ∀ st pe1 se1, Pure.MallocngStateInv st → P st pa1 pe1 sa1 se1 →
      ∃ pe2 se2, pa2 + pe2 = pa1 + pe1 ∧ sa2 + se2 = sa1 + se1 ∧ Q st pa2 pe2 sa2 se2) :
    MallocngHeapPAt vg P γ pl pa1 sa1 ⊢ MallocngHeapPAt vg Q γ pl pa2 sa2 := by
  rw [MallocngHeapPAt_eq_errno_sep, MallocngHeapPAt_eq_errno_sep]
  exact sepConj_mono_right ErrnoOwn (MallocngHeapCorePAt_rebudget himp)

/-- Granularity-parameterized `realloc(NULL, req)` contract stepping `heapIn → heapOut`. -/
@[expose] def reallocNullStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (reallocNullNonOomSpecAt vg heapIn block physAvail slotsAvail stackNeed).pre
  post := (reallocNullNonOomSpecAt vg heapOut block physAvail slotsAvail stackNeed).post

@[simp] theorem reallocNullStepSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    reallocNullStepSpecAt .gib64 heap heap block physAvail slotsAvail stackNeed =
      reallocNullNonOomSpec heap block physAvail slotsAvail stackNeed := rfl

#derive_abi_frames reallocNullStepSpecAt

/-- Granularity-parameterized `realloc(ptr, newReq)` contract stepping `heapIn → heapOut`
    (`newReq ≤ maxMallocReqAt vg`). -/
@[expose] def reallocGrowStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (reallocGrowSpecAt vg heapIn block ptr bs oldReq physAvail slotsAvail stackNeed).pre
  post := (reallocGrowSpecAt vg heapOut block ptr bs oldReq physAvail slotsAvail stackNeed).post

@[simp] theorem reallocGrowStepSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail stackNeed : Nat) :
    reallocGrowStepSpecAt .gib64 heap heap block ptr bs oldReq physAvail slotsAvail stackNeed =
      reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed := rfl

#derive_abi_frames reallocGrowStepSpecAt

/-- Slot-gated `realloc(ptr, newReq)` contract stepping `heapIn → heapOut`, gated directly on
    `newReq ≤ Pure.MAX_MALLOC_REQ ∧ Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes`. -/
@[expose] def reallocGrowSlotStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗ heapIn physAvail slotsAvail
  post := (reallocGrowSpec heapOut block ptr bs oldReq physAvail slotsAvail stackNeed).post

#derive_abi_frames reallocGrowSlotStepSpecAt

/-- Fixed-`newReq` slot-gated `realloc(ptr, newReq)` contract stepping `heapIn → heapOut`. -/
@[expose] def reallocGrowReqStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq newReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗ heapIn physAvail slotsAvail
  post := (reallocGrowSpec heapOut block ptr bs oldReq physAvail slotsAvail stackNeed).post

#derive_abi_frames reallocGrowReqStepSpecAt

/-- Granularity-parameterized fully-initialized `realloc(ptr, newReq)` contract (`oldReq = bs.length`). -/
@[expose] def reallocFullSpecAt (vg : VaGranularity) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ maxMallocReqAt vg ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗ block ptr bs.length ∗ heap physAvail slotsAvail
  post := (reallocFullSpec heap block ptr bs physAvail slotsAvail stackNeed).post

@[simp] theorem reallocFullSpecAt_gib64 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) :
    reallocFullSpecAt .gib64 heap block ptr bs physAvail slotsAvail stackNeed =
      reallocFullSpec heap block ptr bs physAvail slotsAvail stackNeed := rfl

#derive_abi_frames reallocFullSpecAt

/-- Lifts any 2-arg/1-ret `AbiCallOk` contract on `__libc_realloc` across the 1-instruction
    `reallocAtom` tail-jump wrapper (`0x0: b __libc_realloc`) via ProofLib V4 (`ReallocV4.realloc_lower_l2`)
    for any precondition yielding persistent `tpidrOwn .discarded tp` (e.g. via `ErrnoOwn`). -/
theorem realloc_wrap_v4_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hPreSplit : ∀ rb, spec.pre rb ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre rb)
    (hPreOnly01 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → spec.pre rb1 ⊢ spec.pre rb2)
    (hPostOnly0 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1'.x0 = rb2'.x0 → spec.post rb1 rb1' ⊢ spec.post rb2 rb2')
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]
  let v4Spec := v4SpecOfAbiSpec1 ccLibcRealloc cc2_1 spec
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc s => sym = symLibcRealloc ∧ cc = ccLibcRealloc ∧ s = v4Spec
    callsInd := fun _ _ _ => False
  }
  have hLower := ReallocV4.realloc_lower_l2 onExit pl ctx envCtx spec.stackNeed hpl hcode_wrap
    (fun s ⟨_, _, hs⟩ => by
      subst hs
      exact fnSpecAt_v4SpecOfAbiSpec1 ccLibcRealloc (callConvToCallSig?_cc2_1 spec.stackNeed) rfl (Nat.le_refl _) rfl
        (fun rb => hPreOnly01 _ _ rfl rfl)
        (fun rb rb' => hPostOnly0 _ _ _ _ rfl rfl rfl)
        hok)
  let _ := hPreSplit
  refine abiCallOk_of_v4_noTpidrWith_rb (post := fun rb rets => v4Spec.post (readCallConvArgs cc2_1 rb) rets)
    (Nat.le_refl _) (fun rb rb' _ => ?_) hLower ?_
  · dsimp only [v4Spec, v4SpecOfAbiSpec1]
    refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
    have hrv : rb'.x0 = rv := by injection hEq with h1; injection h1
    subst hrv
    exact hPostOnly0 _ _ _ _ rfl rfl rfl
  · intro rb ab _hab
    have hCall : envCtx.calls symLibcRealloc ccLibcRealloc v4Spec := ⟨rfl, rfl, rfl⟩
    wp_erased_enter_l2
    apply ErasedSteps.wpOps_nil_erased
    refine Entails.trans ?_
      (wpTerm_tailCall_erased _ _ _ _ _ _ _ _ _ _ emp hCall fun rets => ?_)
    · have hPreEq : v4Spec.pre (envGetList (readCallConvArgs cc2_1 rb).reverse [1, 0]) =
          spec.pre (writeCallConvLocs {} cc2_1.argLocs (readCallConvArgs cc2_1 rb)) := rfl
      rw [hPreEq]
      refine Entails.trans (by sep_frame : (spec.pre rb ∗ allocaRes realloc_l2.allocas ab) ⊢ spec.pre rb ∗ emp) ?_
      exact sepConj_mono_left emp (hPreOnly01 _ _ rfl rfl)
    · have hPostEq : v4Spec.post (envGetList (readCallConvArgs cc2_1 rb).reverse [1, 0]) rets =
          v4Spec.post (readCallConvArgs cc2_1 rb) rets := rfl
      have halloc : allocaRes realloc_l2.allocas ab = emp := rfl
      rw [hPostEq, halloc]
      refine Entails.trans ?_ (bupd_intro _)
      sep_frame

/-- Lifts any `SepNoTpidr` 2-arg/1-ret `AbiCallOk` contract on `__libc_realloc` across
    `reallocAtom` via ProofLib V4 (`ReallocV4.realloc_lower_l2` + `abiCallOk_of_v4_noTpidr`). -/
theorem realloc_wrap_v4_noTpidr_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} [∀ rb, SepNoTpidr (spec.pre rb)] [∀ rb rb', SepNoTpidr (spec.post rb rb')]
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hPreOnly01 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → spec.pre rb1 ⊢ spec.pre rb2)
    (hPostOnly0 : ∀ rb1 rb2 rb1' rb2' : MachineRegs,
      rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 → rb1'.x0 = rb2'.x0 → spec.post rb1 rb1' ⊢ spec.post rb2 rb2')
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]
  let v4Spec := v4SpecOfAbiSpec1 ccLibcRealloc cc2_1 spec
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc s => sym = symLibcRealloc ∧ cc = ccLibcRealloc ∧ s = v4Spec
    callsInd := fun _ _ _ => False
  }
  have hLower := ReallocV4.realloc_lower_l2 onExit pl ctx envCtx spec.stackNeed hpl hcode_wrap
    (fun s ⟨_, _, hs⟩ => by
      subst hs
      exact fnSpecAt_v4SpecOfAbiSpec1 ccLibcRealloc (callConvToCallSig?_cc2_1 spec.stackNeed) rfl (Nat.le_refl _) rfl
        (fun rb => hPreOnly01 _ _ rfl rfl)
        (fun rb rb' => hPostOnly0 _ _ _ _ rfl rfl rfl)
        hok)
  refine abiCallOk_of_v4_noTpidrWith_rb (post := fun rb rets => v4Spec.post (readCallConvArgs cc2_1 rb) rets)
    (Nat.le_refl _) (fun rb rb' _ => ?_) hLower ?_
  · dsimp only [v4Spec, v4SpecOfAbiSpec1]
    refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
    have hrv : rb'.x0 = rv := by injection hEq with h1; injection h1
    subst hrv
    exact hPostOnly0 _ _ _ _ rfl rfl rfl
  · intro rb ab _hab
    have hCall : envCtx.calls symLibcRealloc ccLibcRealloc v4Spec := ⟨rfl, rfl, rfl⟩
    wp_erased_enter_l2
    apply ErasedSteps.wpOps_nil_erased
    refine Entails.trans ?_
      (wpTerm_tailCall_erased _ _ _ _ _ _ _ _ _ _ emp hCall fun rets => ?_)
    · have hPreEq : v4Spec.pre (envGetList (readCallConvArgs cc2_1 rb).reverse [1, 0]) =
          spec.pre (writeCallConvLocs {} cc2_1.argLocs (readCallConvArgs cc2_1 rb)) := rfl
      rw [hPreEq]
      refine Entails.trans (by sep_frame : (spec.pre rb ∗ allocaRes realloc_l2.allocas ab) ⊢ spec.pre rb ∗ emp) ?_
      exact sepConj_mono_left emp (hPreOnly01 _ _ rfl rfl)
    · have hPostEq : v4Spec.post (envGetList (readCallConvArgs cc2_1 rb).reverse [1, 0]) rets =
          v4Spec.post (readCallConvArgs cc2_1 rb) rets := rfl
      have halloc : allocaRes realloc_l2.allocas ab = emp := rfl
      rw [hPostEq, halloc]
      refine Entails.trans ?_ (bupd_intro _)
      sep_frame

end

/-! ## 3. Private Spec-Family Wrappers Around `realloc_wrap_v4_ok` -/

private theorem realloc_wrap_null_at_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {pa sa sn : Nat}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hHeapSplit : heap pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap pa sa)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpecAt vg heap block pa sa sn)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpecAt vg heap block pa sa sn) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right hHeapSplit)
    (fun _ _ h0 h1 => by dsimp only [reallocNullNonOomSpecAt]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocNullNonOomSpecAt, reallocNullNonOomSpec]; rw [h1, h0']; exact Entails.rfl)
    hok

private theorem realloc_wrap_grow_req_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heapIn heapOut : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq pa sa sn : Nat}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hHeapSplit : heapIn pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heapIn pa sa)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowReqStepSpecAt vg heapIn heapOut block ptr bs oldReq newReq pa sa sn)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowReqStepSpecAt vg heapIn heapOut block ptr bs oldReq newReq pa sa sn) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right hHeapSplit))))
    (fun _ _ h0 h1 => by dsimp only [reallocGrowReqStepSpecAt]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocGrowReqStepSpecAt, reallocGrowSpec]; rw [h1, h0']; exact Entails.rfl)
    hok

private theorem realloc_wrap_grow_slot_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heapIn heapOut : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq pa sa sn : Nat}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hHeapSplit : heapIn pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heapIn pa sa)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSlotStepSpecAt vg heapIn heapOut block ptr bs oldReq pa sa sn)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSlotStepSpecAt vg heapIn heapOut block ptr bs oldReq pa sa sn) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right hHeapSplit))))
    (fun _ _ h0 h1 => by dsimp only [reallocGrowSlotStepSpecAt]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocGrowSlotStepSpecAt, reallocGrowSpec]; rw [h1, h0']; exact Entails.rfl)
    hok

private theorem realloc_wrap_grow_step_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heapIn heapOut : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq pa sa sn : Nat}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hHeapSplit : heapIn pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heapIn pa sa)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowStepSpecAt vg heapIn heapOut block ptr bs oldReq pa sa sn)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowStepSpecAt vg heapIn heapOut block ptr bs oldReq pa sa sn) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right hHeapSplit))))
    (fun _ _ h0 h1 => by dsimp only [reallocGrowStepSpecAt, reallocGrowSpecAt]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocGrowStepSpecAt, reallocGrowSpecAt, reallocGrowSpec]; rw [h1, h0']; exact Entails.rfl)
    hok

private theorem realloc_wrap_grow_at_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq pa sa sn : Nat}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hHeapSplit : heap pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap pa sa)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpecAt vg heap block ptr bs oldReq pa sa sn)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpecAt vg heap block ptr bs oldReq pa sa sn) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right hHeapSplit))))
    (fun _ _ h0 h1 => by dsimp only [reallocGrowSpecAt]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocGrowSpecAt, reallocGrowSpec]; rw [h1, h0']; exact Entails.rfl)
    hok

private theorem realloc_wrap_full_at_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {pa sa sn : Nat}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hHeapSplit : heap pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap pa sa)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocFullSpecAt vg heap block ptr bs pa sa sn)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocFullSpecAt vg heap block ptr bs pa sa sn) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun _ => sep_dup_tpidr_of_right (sep_dup_tpidr_of_right (sep_dup_tpidr_of_right hHeapSplit)))
    (fun _ _ h0 h1 => by dsimp only [reallocFullSpecAt]; rw [h0, h1]; exact Entails.rfl)
    (fun _ _ _ _ _ h1 h0' => by dsimp only [reallocFullSpecAt, reallocFullSpec]; rw [h1, h0']; exact Entails.rfl)
    hok

/-! ## 4. Public `NULL`, Grow, & Full-Buffer Contracts -/

public section

/-- Granularity-parameterized `__libc_realloc(NULL, req)` over `MallocngHeapPAt vg P`. -/
theorem libc_realloc_null_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) pa sa 4880))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) := by
  rw [hpl.sym_libc_realloc]
  exact libc_realloc_null_atom_ok_at (MallocngHeapPAt vg P γ pl) (MallocngBlock γ)
    physAvail slotsAvail hpl hcode_lr (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
    (h_malloc physAvail slotsAvail)

/-- Granularity-parameterized `realloc(NULL, req)` over `MallocngHeapPAt vg P`. -/
theorem realloc_null_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) pa sa 4880))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) :=
  realloc_wrap_null_at_ok hpl hcode_wrap (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
    (libc_realloc_null_p_sym_ok_at hpl hcode_lr h_malloc physAvail slotsAvail)

/-- Granularity-parameterized `__libc_realloc(NULL, req)` over `MallocngHeapAt vg`. -/
theorem libc_realloc_null_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) := by
  rw [hpl.sym_libc_realloc]
  exact libc_realloc_null_atom_ok_at (MallocngHeapAt vg γ pl) (MallocngBlock γ)
    physAvail slotsAvail hpl hcode_lr (mallocngHeapAt_dup_tpidr vg γ pl physAvail slotsAvail)
    (h_malloc physAvail slotsAvail)

/-- Granularity-parameterized `realloc(NULL, req)` over `MallocngHeapAt vg`. -/
theorem realloc_null_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) :=
  realloc_wrap_null_at_ok hpl hcode_wrap (mallocngHeapAt_dup_tpidr vg γ pl physAvail slotsAvail)
    (libc_realloc_null_sym_ok_at hpl hcode_lr h_malloc physAvail slotsAvail)

/-- Fixed-`newReq` in-place slack-resize preservation obligation (`P → R`) exposing `st.allocTable`. -/
abbrev ReallocInplaceReqStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (ptr : BitVec 64) (oldReq newReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId : Nat) (info : Pure.BlockInfo)
    (gPos idx off : Nat) (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    st.allocTable allocId = some (Pure.encodeBlockInfo info) →
    info.ptr = ptr → info.reqSize = oldReq →
    ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
    (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc < 48 → oldReq ≤ newReq →
    newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off → newReq ≤ 131051 →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    R (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra)

/-- Fixed-`newReq` `MMAP_SC` `mremap` resize preservation obligation (`P → R`) exposing `st.allocTable`. -/
abbrev ReallocMremapReqStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (ptr : BitVec 64) (oldReq newReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId : Nat) (info : Pure.BlockInfo)
    (gPos off : Nat) (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (newBase : BitVec 64) (newPages : Nat),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    st.allocTable allocId = some (Pure.encodeBlockInfo info) →
    info.ptr = ptr → info.reqSize = oldReq →
    ptr = (st.groups[gPos]'hgPos).slotAddr 0 + BitVec.ofNat 64 (16 * off) →
    (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC → (st.groups[gPos]'hgPos).mapPages ≤ newPages →
    newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off) →
    oldReq ≤ newReq → Pure.MMAP_THRESHOLD ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
    Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % PAGE_SIZE = 0 →
    newBase.toNat + newPages * 4096 ≤ USER_VA_LIMIT →
    R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (physAvail - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      physExtra
      (slotsAvail - (vmaTokenSlotCost vg (newPages * 4096) -
        vmaTokenSlotCost vg ((st.groups[gPos]'hgPos).mapPages * 4096)))
      slotsExtra

/-- Generalized symbol-level `AbiCallOk` for `__libc_realloc(NULL, req)` over `MallocngHeapP P`. -/
theorem libc_realloc_null_p_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapP P γ pl) (MallocngBlock γ) pa sa 4880)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpec (MallocngHeapP P γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) := by
  rw [hpl.sym_libc_realloc]
  exact libc_realloc_null_atom_ok (MallocngHeapP P γ pl) (MallocngBlock γ) physAvail slotsAvail hpl hcode_lr
    (mallocngHeapP_dup_tpidr P γ pl physAvail slotsAvail) (h_malloc physAvail slotsAvail)

/-- Generalized symbol-level `AbiCallOk` for `realloc(NULL, req)` over `MallocngHeapP P`. -/
theorem realloc_null_p_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapP P γ pl) (MallocngBlock γ) pa sa 4880)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpec (MallocngHeapP P γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) :=
  realloc_wrap_null_at_ok (vg := .gib64) hpl hcode_wrap (mallocngHeapP_dup_tpidr P γ pl physAvail slotsAvail)
    (libc_realloc_null_p_sym_ok hpl hcode_lr h_malloc physAvail slotsAvail)

/-- Symbol-level `AbiCallOk` for `__libc_realloc(NULL, req)` (`stackNeed := 4960`). -/
@[fn_spec "__libc_realloc"]
theorem libc_realloc_null_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) := by
  rw [hpl.sym_libc_realloc]
  exact libc_realloc_null_atom_ok (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail hpl hcode_lr
    (mallocngHeap_dup_tpidr γ pl physAvail slotsAvail) (h_malloc physAvail slotsAvail)

/-- Symbol-level `AbiCallOk` for `realloc(NULL, req)` (`stackNeed := 4960`). -/
@[fn_spec "realloc"]
theorem realloc_null_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail 4960) :=
  realloc_wrap_null_at_ok (vg := .gib64) hpl hcode_wrap (mallocngHeap_dup_tpidr γ pl physAvail slotsAvail)
    (libc_realloc_null_sym_ok hpl hcode_lr h_malloc physAvail slotsAvail)

/-- Universal-`newReq` in-place slack-resize preservation obligation (`P → R`). -/
abbrev ReallocInplaceStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (oldReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId newReq gPos idx off : Nat)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc < 48 → oldReq ≤ newReq →
    newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off → newReq ≤ 131051 →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    R (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra)

/-- Universal-`newReq` `MMAP_SC` `mremap` resize preservation obligation (`P → R`). -/
abbrev ReallocMremapStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (oldReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId newReq gPos off : Nat)
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (newBase : BitVec 64) (newPages : Nat),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC → (st.groups[gPos]'hgPos).mapPages ≤ newPages →
    newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off) →
    oldReq ≤ newReq → Pure.MMAP_THRESHOLD ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % PAGE_SIZE = 0 →
    newBase.toNat + newPages * 4096 ≤ USER_VA_LIMIT →
    R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (physAvail - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      physExtra
      (slotsAvail - (vmaTokenSlotCost vg (newPages * 4096) -
        vmaTokenSlotCost vg ((st.groups[gPos]'hgPos).mapPages * 4096)))
      slotsExtra

/-- Master fixed-`newReq` symbol-level `AbiCallOk` for `__libc_realloc(ptr, newReq)` at granularity `vg`,
    gated on `Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes` and stepping `P → Q → R`,
    proved end-to-end via ProofLib V4 (`ReallocV4.libc_realloc_lower_l2`). -/
theorem libc_realloc_grow_req_pqr_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq physAvail slotsAvail : Nat)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) newReq physAvail slotsAvail 4880))
    (h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680))
    (hPR_inplace : ReallocInplaceReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowReqStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq newReq physAvail slotsAvail 4960) := by
  rw [hpl.sym_libc_realloc]
  let roPair : SepProp := RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl
  have hro_pair : ctx ⊢ roPair := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hsc_ro hdeb_ro)
  refine abiCallOk_with_pers_pre hro_pair ?_
  let malV4 := v4SpecOfAbiSpec1 ccMallocImpl cc1_1
    (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
      (MallocngBlock γ) newReq physAvail slotsAvail 4880)
  let mcpV4 := v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs oldReq)
  let freV4 := v4SpecOfAbiSpec0 ccLibcFree cc1_0
    (freeBlockVecPrefixSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl)
      (MallocngBlock γ) ptr bs oldReq
      (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)
  let envCtx : Arm64EnvCtx := {
    symAddr := fun sym =>
      if sym == symMallocContext then pl.symAddr "__malloc_context"
      else if sym == symSizeClasses then pl.symAddr "__malloc_size_classes"
      else pl.atomAddr debruijn32_5048Atom.id
    calls := fun sym cc s =>
      (sym = symMallocImpl ∧ cc = ccMallocImpl ∧ s = malV4) ∨
      (sym = symMemcpy ∧ cc = ccMemcpy ∧ s = mcpV4) ∨
      (sym = symLibcFree ∧ cc = ccLibcFree ∧ s = freV4) ∨
      (sym = symMremap ∧ cc = ccMremap ∧
        ∃ metaAddr activeByte remSlack off' uninitReq kRem,
          s = v4SpecOfAbiSpec1 ccMremap cc4_1
            (mremapMmapPrefixSpecAt vg metaAddr activeByte remSlack off' uninitReq kRem bs))
    callsInd := fun _ _ _ => False
  }
  have hSymCtx : envCtx.symAddr symMallocContext = pl.atomAddr malloc_contextAtom.id := hpl.sym_malloc_context
  have hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id := hpl.sym_size_classes
  have hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id := rfl
  have hLower := ReallocV4.libc_realloc_lower_l2 onExit pl ctx envCtx hpl hcode_lr
    (fun s h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact fnSpecAt_v4SpecOfAbiSpec1 ccMallocImpl (callConvToCallSig?_cc1_1 4880) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h_malloc
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact fnSpecAt_v4SpecOfAbiSpec1 ccMemcpy (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (AbiCallOk.mono_ctx hdeps_ctx (memcpyVecPrefix_ok_at deps bs oldReq))
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact fnSpecAt_v4SpecOfAbiSpec0 ccLibcFree (callConvToCallSig?_cc1_0 1680) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (freeBlockVecPrefix_ok h_free)
      · exact absurd h0 (by decide))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, metaAddr, activeByte, remSlack, off', uninitReq, kRem, rfl⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact fnSpecAt_v4SpecOfAbiSpec1 ccMremap (callConvToCallSig?_cc4_1 144) rfl (Nat.le_refl _) rfl
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (mremapMmapPrefix_ok_at hpl deps hdeps_ctx metaAddr activeByte remSlack off' uninitReq kRem bs))
    (fun s h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide))
    rfl rfl rfl
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun rb rets =>
      ⌜rb.x1.toNat = newReq⌝ ∗
        reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets)
    (Nat.le_refl _)
    (fun rb rb' _ => ?_) hLower ?_
  · refine pure_sepConj_elim_left fun hx1 => ?_
    unfold reallocGrowV4Post
    refine sepExists_elim fun retPtr => pure_sepConj_elim_left fun ⟨hEq, hnz, hal, hva, h64⟩ => ?_
    have hret : rb'.x0 = retPtr := by injection hEq with h1; injection h1
    subst hret
    dsimp only [reallocGrowReqStepSpecAt, reallocGrowSpec]
    rw [hx1]
    exact pure_sepConj_intro_left ⟨hnz, hal, hva, h64⟩ (by sep_frame)
  · intro rb ab _hab
    dsimp only [reallocGrowReqStepSpecAt, roPair]
    refine Entails.trans (show _ ⊢
        ⌜rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
          1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes ∧
          Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail) by sep_frame) ?_
    refine pure_sepConj_elim_left fun
      ⟨hx0, hx1, hptr_nz, hlen_bs, hle_grow, hnew_lo, hnew_hi, hnew_slot, hphys_avail, hslots_avail⟩ => ?_
    have hargs : readCallConvArgs cc2_1 rb = [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 newReq)] := by
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _
      rw [hx0, ← hx1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hargs]
    have hPostWrap :
        ∀ rets,
          |==> (allocaRes libc_realloc_l2.allocas ab ∗
            reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets) ⊢
          |==> (allocaRes libc_realloc_l2.allocas ab ∗
            (⌜rb.x1.toNat = newReq⌝ ∗
              reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets)) :=
      fun _ => bupd_mono (sepConj_mono_right _ (pure_sepConj_intro_left hx1 Entails.rfl))
    have hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl malV4 := Or.inl ⟨rfl, rfl, rfl⟩
    have hCallMemcpy : envCtx.calls symMemcpy ccMemcpy mcpV4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    have hCallFree : envCtx.calls symLibcFree ccLibcFree freV4 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have hCallMremap : ∀ (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off' uninitReq kRem : Nat),
        envCtx.calls symMremap ccMremap
          (v4SpecOfAbiSpec1 ccMremap cc4_1
            (mremapMmapPrefixSpecAt vg metaAddr activeByte remSlack off' uninitReq kRem bs)) :=
      fun metaAddr activeByte remSlack off' uninitReq kRem =>
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, metaAddr, activeByte, remSlack, off', uninitReq, kRem, rfl⟩))
    dsimp only [wpFnTerm]
    refine Entails.trans ?_
      (wpBlockTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } libc_realloc_l2 ab
        hPostWrap (fun _ => Entails.rfl) (fun _ _ h => h) 0 _)
    refine Entails.trans (by sep_frame)
      (wp_realloc_entry_to_21_p_at (vg := vg) (F := RODataAtomLoaded debruijn32_5048Atom pl)
        hSymCtx hSymSc hptr_nz hnew_hi ?_)
    intro st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off
      g remSlack offset16 flags hinv hcap hP htbl hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req
    refine Entails.trans (by sep_frame)
      (wp_realloc_21_pqr_at hSymSc hSymDeb hR_mono hCallMalloc hCallMemcpy hCallFree
        hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
        hnew_lo hnew_hi hlen_bs hle_grow hphys_avail hslots_avail
        (fun hsc hfit hnew_thr =>
          hPR_inplace st physExtra slotsExtra allocId info gPos idx off hgPos hidx
            hinv hcap hP htbl hinfo_ptr hinfo_req hptr hsl hsc hle_grow hfit hnew_thr
            hphys_avail hslots_avail)
        (fun _hor =>
          wp_realloc_mremap_45_pqr_at hR_mono hCallMalloc hCallMemcpy hCallFree hCallMremap
            hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
            (fun hidx0 newBase newPages hsl0 hsc63 hmp_le hnew_pg hnew_thr hnb_min hnb_pg hnb_va => by
              have hgw := inv_groups_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
              have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
              obtain ⟨hlast0, _, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
              have hidx_eq0 : idx = 0 := by have := hsf.slots_len; omega
              subst hidx_eq0
              exact hPR_mremap st physExtra slotsExtra allocId info gPos off hgPos hidx0 newBase newPages
                hinv hcap hP htbl hinfo_ptr hinfo_req hptr hsl0 hsc63 hmp_le hnew_pg
                hle_grow hnew_thr hnew_hi hnew_slot hphys_avail hslots_avail hnb_min hnb_pg hnb_va)
            hlen_bs hle_grow hnew_lo hnew_hi hnew_slot hphys_avail hslots_avail
            (hva_guard st physExtra slotsExtra hinv hcap hP)))

/-- Fixed-`newReq` symbol-level `AbiCallOk` for `realloc(ptr, newReq)` at granularity `vg`,
    gated on `Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes` and stepping `P → Q → R`. -/
theorem realloc_grow_req_pqr_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq physAvail slotsAvail : Nat)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) newReq physAvail slotsAvail 4880))
    (h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680))
    (hPR_inplace : ReallocInplaceReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowReqStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq newReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_req_ok hpl hcode_wrap (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
    (libc_realloc_grow_req_pqr_sym_ok_at hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
      ptr bs oldReq newReq physAvail slotsAvail h_malloc h_free hPR_inplace hPR_mremap hva_guard)

/-- Slot-gated (`Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes`) `__libc_realloc(ptr, newReq)`
    stepping `P → Q → R` at granularity `vg`. -/
theorem libc_realloc_grow_slot_pqr_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSlotStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocGrowSlotStepSpecAt]
  apply Reaches.assert_pure
    (φ := 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes rb0.x1.toNat 4080 ≤ vg.maxLargeVmaBytes ∧
      Pure.reallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.reallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame)
  rintro ⟨h1_s, hmax_s, hslot_s, hp_s, hs_s⟩
  have hm_req : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) rb0.x1.toNat physAvail slotsAvail 4880) :=
    AbiCallOk.conseq
      (spec := mallocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [mallocReqStepSpec, mallocStepSpec, mallocNonOomSpec]
        exact pure_sepConj_elim_left fun ⟨hx0_eq, h⟩ => by
          rw [hx0_eq]; exact pure_sepConj_intro_left h Entails.rfl)
      (fun _ _ => Entails.rfl) (h_malloc physAvail slotsAvail)
  have hok := libc_realloc_grow_req_pqr_sym_ok_at hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
    ptr bs oldReq rb0.x1.toNat physAvail slotsAvail hm_req
    (h_free ptr oldReq (physAvail - Pure.mallocPhysCost rb0.x1.toNat)
      (slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat))
    (fun st pe se aid _ gPos idx off hgPos hidx hinv hcap hP _ _ _ _ hsl hsc hle hf ht hp hs =>
      hPR_inplace st pe se aid rb0.x1.toNat gPos idx off hgPos hidx hinv hcap hP hsl hsc hle hf ht hp hs)
    (fun st pe se aid _ gPos off hgPos hidx0 nb np hinv hcap hP _ _ _ _ hsl0 hsc hmp hnp hle hthr hhi _ hp hs hmin hal hva =>
      hPR_mremap st pe se aid rb0.x1.toNat gPos off hgPos hidx0 nb np hinv hcap hP hsl0 hsc hmp hnp hle hthr hhi hp hs hmin hal hva)
    (fun st pe se hinv hcap hP => hva_guard rb0.x1.toNat st pe se h1_s hmax_s hslot_s hp_s hs_s hinv hcap hP)
    rb0 4960 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hok
  dsimp only [reallocGrowReqStepSpecAt]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_elim_left fun ⟨h0, hne, hl, hg, h1, hm, hsl, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h0, rfl, hne, hl, hg, h1, hm, hsl, hp, hs⟩ Entails.rfl)))

/-- Slot-gated (`Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes`) `realloc(ptr, newReq)`
    stepping `P → Q → R` at granularity `vg`. -/
theorem realloc_grow_slot_pqr_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSlotStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_slot_ok hpl hcode_wrap (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
    (libc_realloc_grow_slot_pqr_sym_ok_at hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
      h_malloc h_free ptr bs oldReq physAvail slotsAvail hPR_inplace hPR_mremap hva_guard)

/-- Slot-gated (`Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes`) `__libc_realloc(ptr, newReq)`
    over `MallocngHeapAt vg`. -/
theorem libc_realloc_grow_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hva_guard : ∀ (newReq : Nat),
      1 ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      physAvail ≤ maxHeapPhysInit vg →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSlotStepSpecAt vg (MallocngHeapAt vg γ pl) (MallocngHeapAt vg γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_realloc_grow_slot_pqr_sym_ok_at (Q := fun _ _ _ _ _ => True) hpl deps
    HeapStatePred.shiftMono_true hcode_lr hsc_ro hdeb_ro hdeps_ctx
    (fun pa sa => by rw [MallocngHeapPAt_true_fn_eq]; exact h_malloc pa sa)
    (fun p r pa sa => by rw [MallocngHeapPAt_true_fn_eq]; exact h_free p r pa sa)
    ptr bs oldReq physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun newReq _ _ _ h1 hmax hsl hp hs _ hcap _ =>
      largeVaReserveGuardAt_mono (hva_guard newReq h1 hmax hsl hp hs (by omega))
        (Nat.le_refl _) (Nat.le_add_right _ _))

/-- Slot-gated (`Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes`) `realloc(ptr, newReq)`
    over `MallocngHeapAt vg`. -/
theorem realloc_grow_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hva_guard : ∀ (newReq : Nat),
      1 ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      physAvail ≤ maxHeapPhysInit vg →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSlotStepSpecAt vg (MallocngHeapAt vg γ pl) (MallocngHeapAt vg γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_slot_ok hpl hcode_wrap (mallocngHeapAt_dup_tpidr vg γ pl physAvail slotsAvail)
    (libc_realloc_grow_slot_sym_ok_at hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx
      h_malloc h_free ptr bs oldReq physAvail slotsAvail hva_guard)

/-- Granularity-parameterized `__libc_realloc(ptr, newReq)` (`newReq ≤ maxMallocReqAt vg`)
    stepping `P → Q → R`. -/
theorem libc_realloc_grow_pqr_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocGrowStepSpecAt, reallocGrowSpecAt]
  apply Reaches.assert_pure
    (φ := 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
      Pure.reallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.reallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame)
  rintro ⟨h1_vg, hnew_vg, hp_vg, hs_vg⟩
  have hnew_max : rb0.x1.toNat ≤ Pure.MAX_MALLOC_REQ := Nat.le_trans hnew_vg (maxMallocReqAt_le vg)
  have hnew_slot : Pure.mmapAllocPageBytes rb0.x1.toNat 4080 ≤ vg.maxLargeVmaBytes :=
    mmapAllocPageBytes_le_maxLargeVmaBytes_of_maxMallocReqAt hnew_vg
  have hm_req : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) rb0.x1.toNat physAvail slotsAvail 4880) :=
    AbiCallOk.conseq
      (spec := mallocStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [mallocReqStepSpec, mallocStepSpecAt, mallocNonOomSpecAt]
        exact pure_sepConj_elim_left fun ⟨hx0_eq, h1, _, hp, hs⟩ => by
          rw [hx0_eq]; exact pure_sepConj_intro_left ⟨h1, hnew_vg, hp, hs⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (h_malloc physAvail slotsAvail)
  have hok := libc_realloc_grow_req_pqr_sym_ok_at hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
    ptr bs oldReq rb0.x1.toNat physAvail slotsAvail hm_req
    (h_free ptr oldReq (physAvail - Pure.mallocPhysCost rb0.x1.toNat)
      (slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat))
    (fun st pe se aid _ gPos idx off hgPos hidx hinv hcap hP _ _ _ _ hsl hsc hle hf ht hp hs =>
      hPR_inplace st pe se aid rb0.x1.toNat gPos idx off hgPos hidx hinv hcap hP hsl hsc hle hf ht hp hs)
    (fun st pe se aid _ gPos off hgPos hidx0 nb np hinv hcap hP _ _ _ _ hsl0 hsc hmp hnp hle hthr hhi _ hp hs hmin hal hva =>
      hPR_mremap st pe se aid rb0.x1.toNat gPos off hgPos hidx0 nb np hinv hcap hP hsl0 hsc hmp hnp hle hthr hhi hp hs hmin hal hva)
    (fun st pe se hinv hcap hP => hva_guard rb0.x1.toNat st pe se h1_vg hnew_vg hp_vg hs_vg hinv hcap hP)
    rb0 4960 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hok
  dsimp only [reallocGrowReqStepSpecAt]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_elim_left fun ⟨h0, hne, hl, hg, h1, _, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h0, rfl, hne, hl, hg, h1, hnew_max, hnew_slot, hp, hs⟩ Entails.rfl)))

/-- Granularity-parameterized `realloc(ptr, newReq)` (`newReq ≤ maxMallocReqAt vg`) stepping `P → Q → R`. -/
theorem realloc_grow_pqr_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_step_ok hpl hcode_wrap (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
    (libc_realloc_grow_pqr_sym_ok_at hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
      h_malloc h_free ptr bs oldReq physAvail slotsAvail hPR_inplace hPR_mremap hva_guard)

/-- Granularity-parameterized `__libc_realloc(ptr, newReq)` stepping `P → Q → P`. -/
theorem libc_realloc_grow_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hP_mono : P.ShiftMono) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt vg P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt vg P P oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  libc_realloc_grow_pqr_sym_ok_at (R := P) hpl deps hP_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
    h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap hva_guard

/-- Granularity-parameterized `realloc(ptr, newReq)` stepping `P → Q → P`. -/
theorem realloc_grow_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hP_mono : P.ShiftMono) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt vg P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt vg P P oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_at_ok hpl hcode_wrap (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
    (libc_realloc_grow_pq_sym_ok_at hpl deps hP_mono hcode_lr hsc_ro
      hdeb_ro hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap hva_guard)

/-- Granularity-parameterized `__libc_realloc(ptr, newReq)` over `MallocngHeapPAt vg P`. -/
theorem libc_realloc_grow_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hP_mono : P.ShiftMono) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt vg P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt vg P P oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  libc_realloc_grow_pq_sym_ok_at (Q := P) hpl deps hP_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
    h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap hva_guard

/-- Granularity-parameterized `realloc(ptr, newReq)` over `MallocngHeapPAt vg P`. -/
theorem realloc_grow_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hP_mono : P.ShiftMono) (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt vg P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt vg P P oldReq physAvail slotsAvail)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_at_ok hpl hcode_wrap (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
    (libc_realloc_grow_p_sym_ok_at hpl deps hP_mono hcode_lr hsc_ro
      hdeb_ro hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap hva_guard)

/-- Granularity-parameterized `__libc_realloc(ptr, newReq)` over `MallocngHeapAt vg`. -/
theorem libc_realloc_grow_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hva_guard : ∀ (newReq : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_realloc_grow_p_sym_ok_at hpl deps HeapStatePred.shiftMono_true hcode_lr hsc_ro hdeb_ro hdeps_ctx
    (fun pa sa => by rw [MallocngHeapPAt_true_fn_eq]; exact h_malloc pa sa)
    (fun p r pa sa => by rw [MallocngHeapPAt_true_fn_eq]; exact h_free p r pa sa)
    ptr bs oldReq physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun newReq _ _ _ h1 hmax hp hs _ _ _ =>
      largeVaReserveGuardAt_mono (hva_guard newReq h1 hmax hp hs) (Nat.le_refl _) (Nat.le_add_right _ _))

/-- Granularity-parameterized `realloc(ptr, newReq)` over `MallocngHeapAt vg`. -/
theorem realloc_grow_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hva_guard : ∀ (newReq : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_at_ok hpl hcode_wrap (mallocngHeapAt_dup_tpidr vg γ pl physAvail slotsAvail)
    (libc_realloc_grow_sym_ok_at hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail hva_guard)

/-- Granularity-parameterized fully-initialized `__libc_realloc(ptr, newReq)` (`oldReq = bs.length`). -/
theorem libc_realloc_full_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hva_guard : ∀ (newReq : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocFullSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr bs physAvail slotsAvail 4960) := by
  refine AbiCallOk.conseq
    (spec := reallocGrowSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr bs bs.length physAvail slotsAvail 4960)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
    (libc_realloc_grow_sym_ok_at hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx h_malloc h_free ptr bs bs.length physAvail slotsAvail hva_guard)
  intro rb; dsimp only [reallocFullSpecAt, reallocGrowSpecAt]
  rw [Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  exact pure_sepConj_elim_left fun ⟨h0, hne, hle, h1, hmax, hp, hs⟩ =>
    pure_sepConj_intro_left ⟨h0, hne, Nat.le_refl _, hle, h1, hmax, hp, hs⟩ Entails.rfl

/-- Granularity-parameterized fully-initialized `realloc(ptr, newReq)` (`oldReq = bs.length`). -/
theorem realloc_full_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hva_guard : ∀ (newReq : Nat),
      1 ≤ newReq → newReq ≤ maxMallocReqAt vg →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocFullSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr bs physAvail slotsAvail 4960) :=
  realloc_wrap_full_at_ok hpl hcode_wrap (mallocngHeapAt_dup_tpidr vg γ pl physAvail slotsAvail)
    (libc_realloc_full_sym_ok_at hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx h_malloc h_free ptr bs physAvail slotsAvail hva_guard)

theorem mallocngHeapAt_with_bound (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapAt vg γ pl pa sa ⊢ ⌜pa ≤ maxHeapPhysInit vg⌝ ∗ MallocngHeapAt vg γ pl pa sa := by
  unfold MallocngHeapAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap⟩ => pure_sepConj_intro_left (by omega) ?_
  refine Entails.trans ?_ (sepExists_intro _ st); refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se); refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap⟩ Entails.rfl

theorem mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost {vg : VaGranularity} {n pa : Nat}
    (hp : Pure.reallocPhysCost n ≤ pa) (hcap : pa ≤ vg.slotBytes) :
    Pure.mmapAllocPageBytes n 4080 ≤ vg.slotBytes := by
  have hsl_lo : 67108864 ≤ vg.slotBytes := by
    cases vg
    · have : VaGranularity.gib64.slotBytes = 68719476736 := rfl; omega
    · have : VaGranularity.gib2.slotBytes = 2147483648 := rfl; omega
    · have : VaGranularity.gib1.slotBytes = 1073741824 := rfl; omega
    · have : VaGranularity.mib512.slotBytes = 536870912 := rfl; omega
    · have : VaGranularity.mib256.slotBytes = 268435456 := rfl; omega
    · have : VaGranularity.mib64.slotBytes = 67108864 := rfl; omega
  have ht : Pure.MMAP_THRESHOLD = 131052 := by decide
  have hge := Pure.mmapAllocPageBytes_ge n 0
  unfold Pure.mmapAllocPageBytes at hge; rw [Nat.add_zero] at hge
  unfold Pure.reallocPhysCost Pure.mallocPhysCost at hp; rw [ht] at hp
  have hn_bound : n + 8195 ≤ vg.slotBytes := by split at hp <;> omega
  unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)

theorem mmapAllocPageBytes_le_gib2_of_reallocPhysCost {n pa : Nat}
    (hp : Pure.reallocPhysCost n ≤ pa) (hcap : pa ≤ VaGranularity.slotBytes .gib2) :
    Pure.mmapAllocPageBytes n 4080 ≤ VaGranularity.slotBytes .gib2 :=
  mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost hp hcap

theorem mallocngHeapPAt_with_slot_bound (vg : VaGranularity) (P : HeapStatePred)
    (γ : GName) (pl : LinkPlacement) (pa sa : Nat)
    (hP_slot : ∀ st pe se, Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        pa + pe ≤ maxHeapPhysInit vg →
      P st pa pe sa se → pa ≤ vg.slotBytes) :
    MallocngHeapPAt vg P γ pl pa sa ⊢ ⌜pa ≤ vg.slotBytes⌝ ∗ MallocngHeapPAt vg P γ pl pa sa := by
  unfold MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ =>
    pure_sepConj_intro_left (hP_slot st pe se hinv hcap hP) ?_
  refine Entails.trans ?_ (sepExists_intro _ st); refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se); refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap, hP⟩ Entails.rfl

/-- Full-range (`reallocGrowSpec`) `__libc_realloc` at any `vg`, deriving `slotBytes` from `physAvail`. -/
theorem libc_realloc_grow_fullrange_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hpa_slot : vg ≠ .gib64 → physAvail ≤ maxHeapPhysInit vg →
      physAvail ≤ vg.slotBytes := by intro hne; exact absurd rfl hne) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  refine AbiCallOk.conseq
    (spec := reallocGrowSlotStepSpecAt vg (MallocngHeapAt vg γ pl) (MallocngHeapAt vg γ pl)
      (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
    (libc_realloc_grow_slot_sym_ok_at hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail
      (fun newReq _ _ _ hp _ hpa_cap => by
        cases vg with
        | mib64 =>
          left
          exact Nat.le_trans
            (mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost hp
              (hpa_slot (by intro h; cases h) hpa_cap))
            (VaGranularity.slotBytes_le_maxVmaBytes .mib64)
        | gib64 | gib2 | gib1 | mib512 | mib256 => trivial))
  intro rb; dsimp only [reallocGrowSpec, reallocGrowSlotStepSpecAt]
  refine pure_sepConj_elim_left fun ⟨h0, hne, hl, hg, h1, hmax, hp, hs⟩ => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (mallocngHeapAt_with_bound vg γ pl physAvail slotsAvail)))) ?_
  refine elim_pure_4th fun hpa_cap => ?_
  have hslot : Pure.mmapAllocPageBytes rb.x1.toNat 4080 ≤ vg.maxLargeVmaBytes := by
    cases vg with
    | gib64 => exact mmapAllocPageBytes_le_maxLargeVmaBytes_of_maxMallocReqAt hmax
    | gib2 =>
      exact Nat.le_trans
        (mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost hp
          (hpa_slot (by intro h; cases h) hpa_cap))
        (VaGranularity.slotBytes_le_maxLargeVmaBytes .gib2)
    | gib1 =>
      exact Nat.le_trans
        (mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost hp
          (hpa_slot (by intro h; cases h) hpa_cap))
        (VaGranularity.slotBytes_le_maxLargeVmaBytes .gib1)
    | mib512 =>
      exact Nat.le_trans
        (mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost hp
          (hpa_slot (by intro h; cases h) hpa_cap))
        (VaGranularity.slotBytes_le_maxLargeVmaBytes .mib512)
    | mib256 =>
      exact Nat.le_trans
        (mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost hp
          (hpa_slot (by intro h; cases h) hpa_cap))
        (VaGranularity.slotBytes_le_maxLargeVmaBytes .mib256)
    | mib64 =>
      exact Nat.le_trans
        (mmapAllocPageBytes_le_slotBytes_of_reallocPhysCost hp
          (hpa_slot (by intro h; cases h) hpa_cap))
        (VaGranularity.slotBytes_le_maxLargeVmaBytes .mib64)
  exact pure_sepConj_intro_left ⟨h0, hne, hl, hg, h1, hmax, hslot, hp, hs⟩ Entails.rfl

/-- Full-range (`reallocGrowSpec`) `realloc` at any `vg`, deriving `slotBytes` from `physAvail`. -/
theorem realloc_grow_fullrange_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hpa_slot : vg ≠ .gib64 → physAvail ≤ maxHeapPhysInit vg →
      physAvail ≤ vg.slotBytes := by intro hne; exact absurd rfl hne) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_at_ok (vg := .gib64) hpl hcode_wrap (mallocngHeapAt_dup_tpidr vg γ pl physAvail slotsAvail)
    (libc_realloc_grow_fullrange_sym_ok_at hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx
      h_malloc h_free ptr bs oldReq physAvail slotsAvail hpa_slot)

/-- Generalized symbol-level `AbiCallOk` for `__libc_realloc(ptr, newReq)` over `MallocngHeapP P`,
    stepping `P → Q` across fallback `__libc_malloc_impl` and `Q → P` across fallback `__libc_free`. -/
theorem libc_realloc_grow_pq_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl) (hP_mono : P.ShiftMono)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpec (MallocngHeapP P γ pl) (MallocngHeapP Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapP Q γ pl) (MallocngHeapP P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt .gib64 P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt .gib64 P P oldReq physAvail slotsAvail) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeapP P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  simpa only [MallocngHeapPAt_gib64, reallocGrowSpecAt_gib64] using
    libc_realloc_grow_pq_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hP_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
      (fun pa sa => by simpa only [MallocngHeapPAt_gib64, mallocStepSpecAt_gib64] using h_malloc pa sa)
      (fun p r pa sa => by simpa only [MallocngHeapPAt_gib64] using h_free p r pa sa)
      ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap

/-- Generalized symbol-level `AbiCallOk` for `realloc(ptr, newReq)` over `MallocngHeapP P`,
    stepping `P → Q → P` across the fallback path. -/
theorem realloc_grow_pq_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl) (hP_mono : P.ShiftMono)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpec (MallocngHeapP P γ pl) (MallocngHeapP Q γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapP Q γ pl) (MallocngHeapP P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt .gib64 P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt .gib64 P P oldReq physAvail slotsAvail) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec (MallocngHeapP P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_at_ok (vg := .gib64) hpl hcode_wrap (mallocngHeapP_dup_tpidr P γ pl physAvail slotsAvail)
    (libc_realloc_grow_pq_sym_ok hpl deps hP_mono hcode_lr hsc_ro
      hdeb_ro hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap)

/-- Generalized symbol-level `AbiCallOk` for `__libc_realloc(ptr, newReq)` over `MallocngHeapP P`. -/
theorem libc_realloc_grow_p_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl) (hP_mono : P.ShiftMono)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapP P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapP P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt .gib64 P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt .gib64 P P oldReq physAvail slotsAvail) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeapP P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  libc_realloc_grow_pq_sym_ok (Q := P) hpl deps hP_mono hcode_lr hsc_ro hdeb_ro
    hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap

/-- Generalized symbol-level `AbiCallOk` for `realloc(ptr, newReq)` over `MallocngHeapP P`. -/
theorem realloc_grow_p_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl) (hP_mono : P.ShiftMono)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapP P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapP P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_inplace : ReallocInplaceStepAt .gib64 P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt .gib64 P P oldReq physAvail slotsAvail) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec (MallocngHeapP P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_at_ok (vg := .gib64) hpl hcode_wrap (mallocngHeapP_dup_tpidr P γ pl physAvail slotsAvail)
    (libc_realloc_grow_p_sym_ok hpl deps hP_mono hcode_lr hsc_ro
      hdeb_ro hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_inplace hP_mremap)

/-- Symbol-level `AbiCallOk` for `__libc_realloc(ptr, newReq)` (`reallocGrowSpec`, `stackNeed := 4960`). -/
@[fn_spec "__libc_realloc"]
theorem libc_realloc_grow_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  simpa only [MallocngHeapAt_gib64, reallocGrowSpecAt_gib64] using
    libc_realloc_grow_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lr hsc_ro hdeb_ro hdeps_ctx
      (fun pa sa => by simpa only [MallocngHeapAt_gib64, mallocNonOomSpecAt_gib64] using h_malloc pa sa)
      (fun p r pa sa => by simpa only [MallocngHeapAt_gib64] using h_free p r pa sa)
      ptr bs oldReq physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `realloc(ptr, newReq)` (`reallocGrowSpec`, `stackNeed := 4960`). -/
@[fn_spec "realloc"]
theorem realloc_grow_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_grow_at_ok (vg := .gib64) hpl hcode_wrap (mallocngHeap_dup_tpidr γ pl physAvail slotsAvail)
    (libc_realloc_grow_sym_ok hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx h_malloc h_free ptr bs oldReq physAvail slotsAvail)

/-- Specialized `__libc_realloc(ptr, newReq)` contract for a fully-initialized buffer (`oldReq = bs.length`). -/
@[fn_spec "__libc_realloc"]
theorem libc_realloc_full_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocFullSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs physAvail slotsAvail 4960) := by
  simpa only [MallocngHeapAt_gib64, reallocFullSpecAt_gib64] using
    libc_realloc_full_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lr hsc_ro hdeb_ro hdeps_ctx
      (fun pa sa => by simpa only [MallocngHeapAt_gib64, mallocNonOomSpecAt_gib64] using h_malloc pa sa)
      (fun p r pa sa => by simpa only [MallocngHeapAt_gib64] using h_free p r pa sa)
      ptr bs physAvail slotsAvail

/-- Specialized `realloc(ptr, newReq)` contract for a fully-initialized buffer (`oldReq = bs.length`). -/
@[fn_spec "realloc"]
theorem realloc_full_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl) (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocFullSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr bs physAvail slotsAvail 4960) :=
  realloc_wrap_full_at_ok (vg := .gib64) hpl hcode_wrap (mallocngHeap_dup_tpidr γ pl physAvail slotsAvail)
    (libc_realloc_full_sym_ok hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx h_malloc h_free ptr bs physAvail slotsAvail)

end

end VerifiedLibraries.Mallocng
