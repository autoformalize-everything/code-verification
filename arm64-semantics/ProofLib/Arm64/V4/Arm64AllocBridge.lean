/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64ShallowBridges
public import ProofLib.Core.V4
public import ProofLib.ABI.V2.Contract
public import ProofLib.ABI.V2.FnSpecAt
public import Arm64.Trusted.Process
import ProofLib.Process.ElfInit
import ProofLib.Sep.Tactics

/-!
# AArch64 ProofLib V4 Orthogonal Allocation-Budget Bridge (`ProofLib.Arm64.V4.Arm64AllocBridge`)

- **Layer / Role**: AArch64 ProofLib V4 orthogonal heap-budget bridge (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Contents**:
  1. `Arm64AllocBackend onExit am`: abstract AArch64 V4 allocator backend parameterized by
     `am : AllocModel` (`.oomAllowed`, `.monotonic B`, or `.reclaiming B`) with
     `Heap : AllocState → SepProp` and `Block : BitVec 64 → Nat → SepProp`, hiding `vaSlots`,
     `VaGranularity`, and allocator slab pools from application proofs.
  2. `V4CallSpec.ofAllocCallSummaryAt`: lifts an orthogonal `AllocCallSummary U RegWidth` +
     `am : AllocModel` into `V4CallSpec SepProp` with automatic `SepNoTpidr` instances whenever
     `[∀ s, SepNoTpidr (b.Heap s)]`.
  3. `Arm64AllocLeafProof`: prove a leaf function once polymorphically over `(am : AllocModel)`
     and `(alloc : Arm64AllocBackend onExit am)`, then instantiate to `.oomAllowed`,
     `.monotonic B`, and `.reclaiming B` without re-proving a single line.
  4. Whole-binary adequacy bridges `elfRunsTo_oomAllowed_of_alloc` (discharging `physMemAvail`
     via `oom := fun _ _ => True`) and `elfRunsTo_bounded_of_alloc` (`oom := fun _ _ => False`).
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow

namespace ProofLib.Arm64.V4

public section

/-! ## 1. Optional Allocation-Operation Cap & Canonical AArch64 Allocator `CallSpec`s -/

/-- Optional cumulative allocation-operation cap enforced by a concrete backend (`none` = unlimited,
    e.g., for recycled slab pools or unbounded backends). -/
@[expose] def checkTotalOpsCap (cap : Option Nat) (s : AllocState) (d : AllocDelta) : Prop :=
  match cap with
  | none => True
  | some n => s.totalAllocOps + d.allocCount ≤ n

@[simp] theorem checkTotalOpsCap_none (s : AllocState) (d : AllocDelta) :
    checkTotalOpsCap none s d := trivial

theorem checkTotalOpsCap_some_iff (n : Nat) (s : AllocState) (d : AllocDelta) :
    checkTotalOpsCap (some n) s d ↔ s.totalAllocOps + d.allocCount ≤ n := Iff.rfl

/-- Canonical AArch64 `malloc(req)` `CallSpec` parameterized by `am : AllocModel` and `s : AllocState`. -/
@[expose] def arm64AllocMallocCallSpec (am : AllocModel) (maxReq : Nat)
    (maxLiveAllocs maxTotalOps : Option Nat)
    (heap : AllocState → SepProp) (block : BitVec 64 → Nat → SepProp)
    (s : AllocState) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn1 stackNeed .sysv
    (fun reqWord =>
      let req := reqWord.toNat
      let d := AllocDelta.ofAlloc req
      ⌜1 ≤ req ∧ req ≤ maxReq ∧
        d.Allows am s ∧
        checkLiveAllocCap maxLiveAllocs s d ∧
        checkTotalOpsCap maxTotalOps s d⌝ ∗
      heap s)
    (fun reqWord ptr =>
      let req := reqWord.toNat
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap (s.recordAlloc req))

/-- Canonical AArch64 `free(ptr)` `CallSpec` for a known non-null allocation `(ptr, req)`. -/
@[expose] def arm64AllocFreeBlockCallSpec
    (heap : AllocState → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req : Nat) (s : AllocState) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn1_void stackNeed .sysv
    (fun pWord =>
      ⌜pWord = ptr ∧ ptr ≠ 0#64 ∧ req ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs⌝ ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap s)
    (fun _ => heap (s.recordFree req))

/-- Canonical AArch64 `free(NULL)` `CallSpec`, preserving `s : AllocState` unchanged. -/
@[expose] def arm64AllocFreeNullCallSpec
    (heap : AllocState → SepProp) (s : AllocState) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn1_void stackNeed .sysv
    (fun pWord => ⌜pWord = 0#64⌝ ∗ heap s)
    (fun _ => heap s)

/-- Canonical AArch64 `realloc(NULL, req)` `CallSpec` parameterized by `am : AllocModel`. -/
@[expose] def arm64AllocReallocNullCallSpec (am : AllocModel) (maxReq : Nat)
    (maxLiveAllocs maxTotalOps : Option Nat)
    (heap : AllocState → SepProp) (block : BitVec 64 → Nat → SepProp)
    (s : AllocState) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn2 stackNeed .sysv
    (fun pWord reqWord =>
      let req := reqWord.toNat
      let d := AllocDelta.ofAlloc req
      ⌜pWord = 0#64 ∧ 1 ≤ req ∧ req ≤ maxReq ∧
        d.Allows am s ∧
        checkLiveAllocCap maxLiveAllocs s d ∧
        checkTotalOpsCap maxTotalOps s d⌝ ∗
      heap s)
    (fun _ reqWord ptr =>
      let req := reqWord.toNat
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap (s.recordAlloc req))

/-- Canonical AArch64 `realloc(ptr, newReq)` growth `CallSpec` over a `Vec`-shaped live buffer
    (`bs.length ≤ oldReq ≤ newReq`), parameterized by `am : AllocModel`. -/
@[expose] def arm64AllocReallocGrowCallSpec (am : AllocModel) (maxReq : Nat)
    (maxLiveAllocs maxTotalOps : Option Nat)
    (heap : AllocState → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (s : AllocState) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn2 stackNeed .sysv
    (fun pWord newReqWord =>
      let newReq := newReqWord.toNat
      let d := AllocDelta.ofRealloc oldReq newReq
      ⌜pWord = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
        1 ≤ oldReq ∧ 1 ≤ newReq ∧ newReq ≤ maxReq ∧
        oldReq ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs ∧
        d.Allows am s ∧
        checkLiveAllocCap maxLiveAllocs s d ∧
        checkTotalOpsCap maxTotalOps s d⌝ ∗
      ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      block ptr oldReq ∗
      heap s)
    (fun _ newReqWord newPtr =>
      let newReq := newReqWord.toNat
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (s.recordReallocGrow oldReq newReq))

/-! ## 2. Abstract AArch64 V4 Allocator Backend (`Arm64AllocBackend`) -/

/-- Abstract AArch64 ProofLib V4 allocator backend parameterized by `am : AllocModel`.
    Hides concrete allocator internals (`SlabPool`, `vaSlots`, `VaGranularity`, size classes,
    and ghost names) behind `Heap : AllocState → SepProp` and `Block : BitVec 64 → Nat → SepProp`. -/
structure Arm64AllocBackend (onExit : ProcessOutcome → Prop) (am : AllocModel) where
  /-- Persistent code/rodata/dependency context required by the allocator. -/
  Ctx : SepProp
  [ctx_pers : SepPersistent Ctx]
  /-- Allocator heap ownership indexed purely by `AllocState`. -/
  Heap : AllocState → SepProp
  /-- Opaque per-allocation metadata token, kept strictly separate from payload `ptsTo`. -/
  Block : BitVec 64 → Nat → SepProp
  /-- Maximum single-allocation request size supported by the backend. -/
  maxReq : Nat
  /-- Optional concurrent live-allocation cap (`none` = unbounded). -/
  maxLiveAllocs : Option Nat := none
  /-- Optional cumulative allocation-op cap (`none` = unlimited / recycled). -/
  maxTotalOps : Option Nat := none
  /-- Entry addresses of the allocator symbols. -/
  mallocAddr : BitVec 64
  freeAddr : BitVec 64
  reallocAddr : BitVec 64
  /-- AAPCS64 stack headroom required by each allocator entry point. -/
  mallocStackNeed : Nat := 0
  freeStackNeed : Nat := 0
  reallocStackNeed : Nat := 0
  /-- `malloc(req)` contract under `am`. -/
  malloc_ok : ∀ s : AllocState,
    Ctx ⊢ FnSpecAt onExit mallocAddr
      (arm64AllocMallocCallSpec am maxReq maxLiveAllocs maxTotalOps Heap Block s mallocStackNeed)
  /-- `free(ptr)` contract for a live non-null allocation `(ptr, req)`. -/
  free_block_ok : ∀ (ptr : BitVec 64) (req : Nat) (s : AllocState),
    Ctx ⊢ FnSpecAt onExit freeAddr
      (arm64AllocFreeBlockCallSpec Heap Block ptr req s freeStackNeed)
  /-- `free(NULL)` contract preserving `s`. -/
  free_null_ok : ∀ s : AllocState,
    Ctx ⊢ FnSpecAt onExit freeAddr
      (arm64AllocFreeNullCallSpec Heap s freeStackNeed)
  /-- `realloc(NULL, req)` contract under `am`. -/
  realloc_null_ok : ∀ s : AllocState,
    Ctx ⊢ FnSpecAt onExit reallocAddr
      (arm64AllocReallocNullCallSpec am maxReq maxLiveAllocs maxTotalOps Heap Block s reallocStackNeed)
  /-- `realloc(ptr, newReq)` growth contract under `am`. -/
  realloc_grow_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (s : AllocState),
    Ctx ⊢ FnSpecAt onExit reallocAddr
      (arm64AllocReallocGrowCallSpec am maxReq maxLiveAllocs maxTotalOps Heap Block
        ptr bs oldReq s reallocStackNeed)

attribute [instance] Arm64AllocBackend.ctx_pers

namespace Arm64AllocBackend

/-- Project an `Arm64AllocBackend` into the ISA-agnostic `AllocShallowBackend SepProp am`. -/
@[expose] def toShallowBackend {onExit : ProcessOutcome → Prop} {am : AllocModel}
    (b : Arm64AllocBackend onExit am) : AllocShallowBackend SepProp am where
  heapState := { interpState := b.Heap }
  blockToken := b.Block
  maxLiveAllocs := b.maxLiveAllocs

/-- Lift `b.malloc_ok` into any stronger persistent caller context `ctx ⊢ b.Ctx`. -/
theorem malloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {am : AllocModel}
    (b : Arm64AllocBackend onExit am) {ctx : SepProp}
    (hctx : ctx ⊢ b.Ctx) (s : AllocState) :
    ctx ⊢ FnSpecAt onExit b.mallocAddr
      (arm64AllocMallocCallSpec am b.maxReq b.maxLiveAllocs b.maxTotalOps b.Heap b.Block s
        b.mallocStackNeed) :=
  Entails.trans hctx (b.malloc_ok s)

/-- Lift `b.free_block_ok` into any stronger persistent caller context `ctx ⊢ b.Ctx`. -/
theorem free_block_ok_in_ctx {onExit : ProcessOutcome → Prop} {am : AllocModel}
    (b : Arm64AllocBackend onExit am) {ctx : SepProp}
    (hctx : ctx ⊢ b.Ctx) (ptr : BitVec 64) (req : Nat) (s : AllocState) :
    ctx ⊢ FnSpecAt onExit b.freeAddr
      (arm64AllocFreeBlockCallSpec b.Heap b.Block ptr req s b.freeStackNeed) :=
  Entails.trans hctx (b.free_block_ok ptr req s)

/-- Lift `b.free_null_ok` into any stronger persistent caller context `ctx ⊢ b.Ctx`. -/
theorem free_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {am : AllocModel}
    (b : Arm64AllocBackend onExit am) {ctx : SepProp}
    (hctx : ctx ⊢ b.Ctx) (s : AllocState) :
    ctx ⊢ FnSpecAt onExit b.freeAddr
      (arm64AllocFreeNullCallSpec b.Heap s b.freeStackNeed) :=
  Entails.trans hctx (b.free_null_ok s)

/-- Lift `b.realloc_null_ok` into any stronger persistent caller context `ctx ⊢ b.Ctx`. -/
theorem realloc_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {am : AllocModel}
    (b : Arm64AllocBackend onExit am) {ctx : SepProp}
    (hctx : ctx ⊢ b.Ctx) (s : AllocState) :
    ctx ⊢ FnSpecAt onExit b.reallocAddr
      (arm64AllocReallocNullCallSpec am b.maxReq b.maxLiveAllocs b.maxTotalOps b.Heap b.Block s
        b.reallocStackNeed) :=
  Entails.trans hctx (b.realloc_null_ok s)

/-- Lift `b.realloc_grow_ok` into any stronger persistent caller context `ctx ⊢ b.Ctx`. -/
theorem realloc_grow_ok_in_ctx {onExit : ProcessOutcome → Prop} {am : AllocModel}
    (b : Arm64AllocBackend onExit am) {ctx : SepProp}
    (hctx : ctx ⊢ b.Ctx) (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (s : AllocState) :
    ctx ⊢ FnSpecAt onExit b.reallocAddr
      (arm64AllocReallocGrowCallSpec am b.maxReq b.maxLiveAllocs b.maxTotalOps b.Heap b.Block
        ptr bs oldReq s b.reallocStackNeed) :=
  Entails.trans hctx (b.realloc_grow_ok ptr bs oldReq s)

/-- Strengthen an `Arm64AllocBackend` from a weaker `am₂` to a stronger `am₁` (`am₁.Weaker am₂`)
    when `b.Heap s` implies `s.WellFormed`. For instance, any `.reclaiming B` backend directly
    serves `.monotonic B` callers without re-proving any allocator atom. -/
def strengthen {onExit : ProcessOutcome → Prop} {am₁ am₂ : AllocModel}
    (b : Arm64AllocBackend onExit am₂)
    (hw : am₁.Weaker am₂)
    (hHeapWf : ∀ s, b.Heap s ⊢ ⌜s.WellFormed⌝ ∗ b.Heap s) :
    Arm64AllocBackend onExit am₁ where
  Ctx := b.Ctx
  ctx_pers := b.ctx_pers
  Heap := b.Heap
  Block := b.Block
  maxReq := b.maxReq
  maxLiveAllocs := b.maxLiveAllocs
  maxTotalOps := b.maxTotalOps
  mallocAddr := b.mallocAddr
  freeAddr := b.freeAddr
  reallocAddr := b.reallocAddr
  mallocStackNeed := b.mallocStackNeed
  freeStackNeed := b.freeStackNeed
  reallocStackNeed := b.reallocStackNeed
  malloc_ok := fun s =>
    Entails.trans (b.malloc_ok s) <|
      fnSpecAt_mono
        (fun args => by
          dsimp only [arm64AllocMallocCallSpec, CallSpec.fn1]
          refine pure_sepConj_elim_left fun ⟨h1, hmax, hall, hlive, hops⟩ => ?_
          refine Entails.trans (hHeapWf s) ?_
          refine pure_sepConj_elim_left fun hwf => ?_
          exact pure_sepConj_intro_left
            ⟨h1, hmax, AllocDelta.allows_of_weaker hwf (AllocDelta.wellFormed_ofAlloc _) hw hall,
              hlive, hops⟩
            Entails.rfl)
        (fun _ _ => Entails.rfl)
  free_block_ok := b.free_block_ok
  free_null_ok := b.free_null_ok
  realloc_null_ok := fun s =>
    Entails.trans (b.realloc_null_ok s) <|
      fnSpecAt_mono
        (fun args => by
          dsimp only [arm64AllocReallocNullCallSpec, CallSpec.fn2]
          refine pure_sepConj_elim_left fun ⟨hnull, h1, hmax, hall, hlive, hops⟩ => ?_
          refine Entails.trans (hHeapWf s) ?_
          refine pure_sepConj_elim_left fun hwf => ?_
          exact pure_sepConj_intro_left
            ⟨hnull, h1, hmax, AllocDelta.allows_of_weaker hwf (AllocDelta.wellFormed_ofAlloc _) hw hall,
              hlive, hops⟩
            Entails.rfl)
        (fun _ _ => Entails.rfl)
  realloc_grow_ok := fun ptr bs oldReq s =>
    Entails.trans (b.realloc_grow_ok ptr bs oldReq s) <|
      fnSpecAt_mono
        (fun args => by
          dsimp only [arm64AllocReallocGrowCallSpec, CallSpec.fn2]
          refine pure_sepConj_elim_left fun ⟨hp, hne, hbs, hle, ho1, hn1, hmax, hlb, hla, hall, hlive, hops⟩ => ?_
          refine Entails.trans (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hHeapWf s)))) ?_
          have hpull :
              (ptsTo ptr .full bs ∗
                ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                b.Block ptr oldReq ∗ (⌜s.WellFormed⌝ ∗ b.Heap s)) ⊢
              (⌜s.WellFormed⌝ ∗
                (ptsTo ptr .full bs ∗
                  ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                  b.Block ptr oldReq ∗ b.Heap s)) := by
            sep_perm
          refine Entails.trans hpull ?_
          refine pure_sepConj_elim_left fun hwf => ?_
          exact pure_sepConj_intro_left
            ⟨hp, hne, hbs, hle, ho1, hn1, hmax, hlb, hla,
              AllocDelta.allows_of_weaker hwf (AllocDelta.wellFormed_ofRealloc _ _) hw hall,
              hlive, hops⟩
            Entails.rfl)
        (fun _ _ => Entails.rfl)

@[simp] theorem strengthen_ctx {onExit : ProcessOutcome → Prop} {am₁ am₂ : AllocModel}
    (b : Arm64AllocBackend onExit am₂) (hw : am₁.Weaker am₂)
    (hHeapWf : ∀ s, b.Heap s ⊢ ⌜s.WellFormed⌝ ∗ b.Heap s) :
    (b.strengthen hw hHeapWf).Ctx = b.Ctx := by
  unfold Arm64AllocBackend.strengthen; rfl

@[simp] theorem strengthen_heap {onExit : ProcessOutcome → Prop} {am₁ am₂ : AllocModel}
    (b : Arm64AllocBackend onExit am₂) (hw : am₁.Weaker am₂)
    (hHeapWf : ∀ s, b.Heap s ⊢ ⌜s.WellFormed⌝ ∗ b.Heap s) :
    (b.strengthen hw hHeapWf).Heap = b.Heap := by
  unfold Arm64AllocBackend.strengthen; rfl

@[simp] theorem strengthen_maxTotalOps {onExit : ProcessOutcome → Prop} {am₁ am₂ : AllocModel}
    (b : Arm64AllocBackend onExit am₂) (hw : am₁.Weaker am₂)
    (hHeapWf : ∀ s, b.Heap s ⊢ ⌜s.WellFormed⌝ ∗ b.Heap s) :
    (b.strengthen hw hHeapWf).maxTotalOps = b.maxTotalOps := by
  unfold Arm64AllocBackend.strengthen; rfl

end Arm64AllocBackend

/-! ## 3. `SepNoTpidr` Instances & `V4CallSpec.ofAllocCallSummaryAt` -/

instance sepNoTpidr_allocShallowBackend_heapState {onExit : ProcessOutcome → Prop}
    {am : AllocModel} (b : Arm64AllocBackend onExit am) [∀ s, SepNoTpidr (b.Heap s)]
    (s : AllocState) :
    SepNoTpidr (b.toShallowBackend.heapState.interpState s) :=
  inferInstanceAs (SepNoTpidr (b.Heap s))

instance sepNoTpidr_allocShallowBackend_worldSpec {U : Type} {onExit : ProcessOutcome → Prop}
    {am : AllocModel} (b : Arm64AllocBackend onExit am) [∀ s, SepNoTpidr (b.Heap s)]
    (userSpec : ShallowState U SepProp) [∀ u, SepNoTpidr (userSpec.interpState u)]
    (u : U × AllocState) :
    SepNoTpidr ((b.toShallowBackend.worldSpec userSpec).interpState u) :=
  sepNoTpidr_sepConj (userSpec.interpState u.1) (b.Heap u.2)

/-- Package an orthogonal `AllocCallSummary U RegWidth` + `am : AllocModel` as a `V4CallSpec SepProp`
    over `WorldState (U × AllocState)` using `b.toShallowBackend.worldSpec userSpec`. -/
@[expose] def V4CallSpec.ofAllocCallSummaryAt {U : Type} {onExit : ProcessOutcome → Prop}
    (ccId : CallConvId) (am : AllocModel)
    (userSpec : ShallowState U SepProp) (b : Arm64AllocBackend onExit am)
    (S : AllocCallSummary U RegWidth) (w : WorldState (U × AllocState))
    (σ : List Slice) : V4CallSpec SepProp :=
  V4CallSpec.ofWorldSummaryAt ccId (b.toShallowBackend.worldSpec userSpec)
    (S.toWorldCallSummary am) w σ

instance sepNoTpidr_v4CallSpec_ofAllocCallSummaryAt_pre {U : Type}
    {onExit : ProcessOutcome → Prop} (ccId : CallConvId) (am : AllocModel)
    (userSpec : ShallowState U SepProp) [∀ u, SepNoTpidr (userSpec.interpState u)]
    (b : Arm64AllocBackend onExit am) [∀ s, SepNoTpidr (b.Heap s)]
    (S : AllocCallSummary U RegWidth) (w : WorldState (U × AllocState))
    (σ : List Slice) (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofAllocCallSummaryAt ccId am userSpec b S w σ).pre args) := by
  dsimp only [V4CallSpec.ofAllocCallSummaryAt]; infer_instance

instance sepNoTpidr_v4CallSpec_ofAllocCallSummaryAt_post {U : Type}
    {onExit : ProcessOutcome → Prop} (ccId : CallConvId) (am : AllocModel)
    (userSpec : ShallowState U SepProp) [∀ u, SepNoTpidr (userSpec.interpState u)]
    (b : Arm64AllocBackend onExit am) [∀ s, SepNoTpidr (b.Heap s)]
    (S : AllocCallSummary U RegWidth) (w : WorldState (U × AllocState))
    (σ : List Slice) (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofAllocCallSummaryAt ccId am userSpec b S w σ).post args rets) := by
  dsimp only [V4CallSpec.ofAllocCallSummaryAt]; infer_instance

/-! ## 4. One-Proof-Three-Instantiations Leaf Wrapper (`Arm64AllocLeafProof`) -/

/-- An AArch64 leaf theorem proved once polymorphically over `(am : AllocModel)` and
    `(alloc : Arm64AllocBackend onExit am)`. Instantiate directly to `.oomAllowed`,
    `.monotonic B`, or `.reclaiming B` without re-proving the leaf body. -/
structure Arm64AllocLeafProof {U : Type} (onExit : ProcessOutcome → Prop)
    (entry : BitVec 64) (sig : CallSig) (ccId : CallConvId)
    (extraCtx : SepProp) (userSpec : ShallowState U SepProp)
    (summary : AllocCallSummary U RegWidth) where
  /-- Polymorphic proof valid for every `AllocModel` and every compatible `Arm64AllocBackend`. -/
  proof :
    ∀ (am : AllocModel) (alloc : Arm64AllocBackend onExit am)
      (w : WorldState (U × AllocState)) (σ : List Slice),
      (extraCtx ∗ alloc.Ctx) ⊢
        FnSpecAt onExit entry
          (V4CallSpec.toCallSpec sig
            (V4CallSpec.ofAllocCallSummaryAt ccId am userSpec alloc summary w σ))

/-- Instantiate an `Arm64AllocLeafProof` to `.oomAllowed` (zero byte-budget obligations). -/
theorem Arm64AllocLeafProof.instOomAllowed {U : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (p : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (alloc : Arm64AllocBackend onExit .oomAllowed)
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    (extraCtx ∗ alloc.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId .oomAllowed userSpec alloc summary w σ)) :=
  p.proof .oomAllowed alloc w σ

/-- Instantiate an `Arm64AllocLeafProof` to `.monotonic bound`. -/
theorem Arm64AllocLeafProof.instMonotonic {U : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (p : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (bound : Nat) (alloc : Arm64AllocBackend onExit (.monotonic bound))
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    (extraCtx ∗ alloc.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId (.monotonic bound) userSpec alloc summary w σ)) :=
  p.proof (.monotonic bound) alloc w σ

/-- Instantiate an `Arm64AllocLeafProof` to `.reclaiming bound`. -/
theorem Arm64AllocLeafProof.instReclaiming {U : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {sig : CallSig} {ccId : CallConvId}
    {extraCtx : SepProp} {userSpec : ShallowState U SepProp}
    {summary : AllocCallSummary U RegWidth}
    (p : Arm64AllocLeafProof onExit entry sig ccId extraCtx userSpec summary)
    (bound : Nat) (alloc : Arm64AllocBackend onExit (.reclaiming bound))
    (w : WorldState (U × AllocState)) (σ : List Slice) :
    (extraCtx ∗ alloc.Ctx) ⊢
      FnSpecAt onExit entry
        (V4CallSpec.toCallSpec sig
          (V4CallSpec.ofAllocCallSummaryAt ccId (.reclaiming bound) userSpec alloc summary w σ)) :=
  p.proof (.reclaiming bound) alloc w σ

/-! ## 5. Whole-Binary `ElfRunsTo` Adequacy Bridges (`.oomAllowed` vs. `.bounded`) -/

/-- Whole-binary adequacy for `.oomAllowed` theorems: lifts any `ExecAt` proof at VA granularity `g`
    (assuming an arbitrary internal physical-memory headroom `minPhysMem inputs`) directly to
    `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` with zero `physMemAvail`
    hypothesis in `pre`. -/
theorem elfRunsTo_oomAllowed_of_alloc (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfRunsTo_universal_of_execAt_budgeted_at g minPhysMem
    hparse hbrk hvalid hexec hpre_shift hpost_eq hmin_eq

/-- Direct whole-binary adequacy for `.oomAllowed` theorems: lifts an OOM-mode `ExecAt` proof
    directly from `oomAllowed ∗ fullStateWorldAt g s0` to
    `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` with zero `physMemAvail`
    shifting or `minPhysMem` headroom hypothesis. -/
theorem elfRunsTo_oomAllowed_direct (g : VaGranularity := .gib64)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      oomAllowed ∗ fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfRunsTo_of_loadState_execAt_oom_at g hparse hbrk hvalid hexec

/-- Whole-binary adequacy for `.bounded` (`.monotonic B` / `.reclaiming B`) theorems: lifts a
    budgeted `ExecAt` proof at VA granularity `g` directly to
    `ElfRunsTo elfBytes (fun i => pre i ∧ minPhysMem i ≤ i.init.physMemAvail) post (fun _ _ => False)`. -/
theorem elfRunsTo_bounded_of_alloc (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes
      (fun inputs => pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail)
      post (fun _ _ => False) Program.pureMem :=
  AtomSep.Process.elfRunsTo_of_loadState_execAt_at g hparse hbrk
    (fun inputs h => hvalid inputs h.1)
    (fun inputs s0 h hs0 => hexec inputs s0 h.1 h.2 hs0)

end

end ProofLib.Arm64.V4
