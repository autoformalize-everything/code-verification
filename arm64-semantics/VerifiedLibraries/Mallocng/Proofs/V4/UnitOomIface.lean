/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AllocBridge
public import VerifiedLibraries.Mallocng.Proofs.Iface
import ProofLib.Sep.Tactics

/-!
# Genuine `B = Unit` Unbounded OOM-Tolerant `mallocng` Interface (`UnitOomIface`)

- **Layer / Role**: Reusable verified `mallocng` adapter for `.oomAllowed` whole-binary
  `ElfRunsTo ... (oom := fun _ _ => True)` proofs (`Role::Proof`, `0 TCB`).
- **Purpose**: Provides a genuine `Unit`-indexed allocator interface (`MallocngUnitOomIface`)
  with **zero finite live-block cap and zero finite total-operation cap**:
  - `Heap : Unit → SepProp` and `HeapCore : Unit → SepProp` encapsulate persistent `oomAllowed`
    together with an existentially quantified `(physAvail, slotsAvail)` budget (`1 ≤ slotsAvail`)
    that is replenished on demand before every allocation via `oomAllowed` ghost updates.
  - `CanAlloc () req _align := 1 ≤ req ∧ req ≤ maxSingleReq` (defaulting to
    `Pure.MAX_MALLOC_REQ = 20 GiB`), with `afterAlloc`/`afterFree`/`afterRealloc := ()`.
  - Projects cleanly with zero re-proving to:
    1. `MallocngIface onExit pl maxSingleReq` (`toMallocngIface`), whose `Heap pa sa` is
       budget-invariant (`Heap pa sa = Heap pa' sa'`), so existing `MallocngIface`-based
       subroutine proofs require zero pool rewrites;
    2. `Arm64AllocBackend onExit .oomAllowed` (`toArm64AllocBackend`), with
       `maxLiveAllocs := none` and `maxTotalOps := none`.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4.Shallow ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

namespace VerifiedLibraries.Mallocng

public section

/-! ## 1. Budget-Free `Unit`-Mode AAPCS64 Allocator `AbiSpec`s -/

/-- Budget-free OOM-mode AAPCS64 `malloc(req)` / `__libc_malloc_impl(req)` contract for any
    `1 ≤ req ≤ maxReq` (default `Pure.MAX_MALLOC_REQ = 20 GiB`). -/
@[expose] def mallocUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧ req ≤ maxReq⌝ ∗ heap
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap

#derive_abi_frames mallocUnitSpec

/-- Budget-free OOM-mode AAPCS64 `calloc(nmemb, sz)` contract returning a 16-byte-aligned
    zero-filled buffer of `total := nmemb * sz` bytes (`1 ≤ total ≤ maxReq`). -/
@[expose] def callocUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧ total ≤ maxReq⌝ ∗ heap
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + total ≤ USER_VA_LIMIT ∧
      ptr.toNat + total ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate total 0#8) ∗
    block ptr total ∗
    heap

#derive_abi_frames callocUnitSpec

/-- Budget-free OOM-mode AAPCS64 `realloc(NULL, req)` contract for any `1 ≤ req ≤ maxReq`. -/
@[expose] def reallocNullUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x1.toNat
    ⌜rb.x0 = 0#64 ∧ 1 ≤ req ∧ req ≤ maxReq⌝ ∗ heap
  post := fun rb rb' =>
    let req := rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap

#derive_abi_frames reallocNullUnitSpec

/-- Budget-free OOM-mode AAPCS64 `realloc(ptr, newReq)` growth contract (`oldReq ≤ newReq ≤ maxReq`,
    `ptr ≠ 0#64`) over a `Vec`-shaped buffer (`bs.length ≤ oldReq`). -/
@[expose] def reallocGrowUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap
  post := fun rb rb' =>
    let newReq := rb.x1.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap

#derive_abi_frames reallocGrowUnitSpec

/-- Budget-free OOM-mode AAPCS64 `realloc(ptr, newReq)` contract for a fully initialized buffer
    (`bs.length = oldReq`). -/
@[expose] def reallocFullUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      bs.length ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq⌝ ∗
    ptsTo ptr .full bs ∗
    block ptr bs.length ∗
    heap
  post := fun rb rb' =>
    let newReq := rb.x1.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap

#derive_abi_frames reallocFullUnitSpec

/-- Budget-free OOM-mode AAPCS64 `free(NULL)` contract (`rb.x0 = 0#64`). -/
@[expose] def freeNullUnitSpec (heap : SepProp) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = 0#64⌝ ∗ heap
  post := fun _rb _rb' => heap

#derive_abi_frames freeNullUnitSpec

/-- Budget-free OOM-mode AAPCS64 `free(ptr)` contract for a non-null block `(ptr, req)`. -/
@[expose] def freeBlockUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap
  post := fun _rb _rb' => heap

#derive_abi_frames freeBlockUnitSpec

/-- Budget-free OOM-mode unified `free(p)` contract accepting either `p = 0#64` or a valid block
    `(p, req)`. -/
@[expose] def freeUnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    heap ∗
    (⌜rb.x0 = 0#64⌝ ∨ₛ
      (∃ₛ req, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ block rb.x0 req))
  post := fun _rb _rb' => heap

#derive_abi_frames freeUnitSpec

/-! ## 2. Genuine `B = Unit` Unbounded OOM-Tolerant `MallocngUnitOomIface` -/

/-- Genuine `Unit`-indexed OOM-tolerant `mallocng` allocator interface with unlimited concurrent
    live blocks and unlimited alloc/realloc/free cycles (`CanAlloc () req _ := 1 ≤ req ∧ req ≤ maxSingleReq`,
    `afterAlloc`/`afterFree`/`afterRealloc := ()`). -/
structure MallocngUnitOomIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (maxSingleReq : Nat := Pure.MAX_MALLOC_REQ) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  Heap : Unit → SepProp
  HeapCore : Unit → SepProp
  Block : BitVec 64 → Nat → SepProp
  heap_eq_errno_sep : ∀ u : Unit, Heap u = (ErrnoOwn ∗ HeapCore u)
  block_bounds : ∀ (ptr : BitVec 64) (req : Nat),
    Block ptr req ⊢
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        0 < req ∧
        req ≤ maxSingleReq ∧
        req < 2 ^ 63 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      Block ptr req
  CanAlloc : Unit → Nat → Nat → Prop := fun _ req _ => 1 ≤ req ∧ req ≤ maxSingleReq
  CanRealloc : Unit → Nat → Nat → Nat → Prop := fun _ _ newReq _ => 1 ≤ newReq ∧ newReq ≤ maxSingleReq
  afterAlloc : Unit → Nat → Unit := fun _ _ => ()
  afterFree : Unit → Nat → Unit := fun _ _ => ()
  afterRealloc : Unit → Nat → Nat → Unit := fun _ _ _ => ()
  mallocStackNeed : Nat := 4880
  reallocStackNeed : Nat := 4960
  freeStackNeed : Nat := 1680
  mallocStackNeed_le : mallocStackNeed ≤ 8192
  reallocStackNeed_le : reallocStackNeed ≤ 8192
  freeStackNeed_le : freeStackNeed ≤ 4096
  malloc_ok :
    AbiCallOk onExit (pl.symAddr "malloc") Ctx
      (mallocUnitSpec (Heap ()) Block mallocStackNeed maxSingleReq)
  libc_malloc_impl_ok :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") Ctx
      (mallocUnitSpec (Heap ()) Block mallocStackNeed maxSingleReq)
  realloc_null_ok :
    AbiCallOk onExit (pl.symAddr "realloc") Ctx
      (reallocNullUnitSpec (Heap ()) Block reallocStackNeed maxSingleReq)
  libc_realloc_null_ok :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") Ctx
      (reallocNullUnitSpec (Heap ()) Block reallocStackNeed maxSingleReq)
  realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat),
    AbiCallOk onExit (pl.symAddr "realloc") Ctx
      (reallocGrowUnitSpec (Heap ()) Block ptr bs oldReq reallocStackNeed maxSingleReq)
  libc_realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat),
    AbiCallOk onExit (pl.symAddr "__libc_realloc") Ctx
      (reallocGrowUnitSpec (Heap ()) Block ptr bs oldReq reallocStackNeed maxSingleReq)
  free_ok :
    AbiCallOk onExit (pl.symAddr "free") Ctx
      (freeUnitSpec (Heap ()) Block freeStackNeed)
  libc_free_ok :
    AbiCallOk onExit (pl.symAddr "__libc_free") Ctx
      (freeUnitSpec (Heap ()) Block freeStackNeed)

attribute [instance] MallocngUnitOomIface.isPers

namespace MallocngUnitOomIface

theorem malloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocUnitSpec (u.Heap ()) u.Block u.mallocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx u.malloc_ok

theorem libc_malloc_impl_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocUnitSpec (u.Heap ()) u.Block u.mallocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx u.libc_malloc_impl_ok

theorem realloc_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullUnitSpec (u.Heap ()) u.Block u.reallocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx u.realloc_null_ok

theorem libc_realloc_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullUnitSpec (u.Heap ()) u.Block u.reallocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx u.libc_realloc_null_ok

theorem realloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowUnitSpec (u.Heap ()) u.Block ptr bs oldReq u.reallocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx (u.realloc_ok ptr bs oldReq)

theorem libc_realloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowUnitSpec (u.Heap ()) u.Block ptr bs oldReq u.reallocStackNeed maxSingleReq) :=
  AbiCallOk.mono_ctx hctx (u.libc_realloc_ok ptr bs oldReq)

theorem realloc_full_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocFullUnitSpec (u.Heap ()) u.Block ptr bs u.reallocStackNeed maxSingleReq) := by
  refine AbiCallOk.conseq
    (spec := reallocGrowUnitSpec (u.Heap ()) u.Block ptr bs bs.length u.reallocStackNeed maxSingleReq)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
    (u.realloc_ok_in_ctx hctx ptr bs bs.length)
  intro rb
  dsimp only [reallocFullUnitSpec, reallocGrowUnitSpec]
  rw [Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  refine pure_sepConj_elim_left fun ⟨hp, hne, hle, h1, hmax⟩ => ?_
  refine pure_sepConj_intro_left ⟨hp, hne, Nat.le_refl _, hle, h1, hmax⟩ ?_
  sep_perm

theorem free_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed) :=
  AbiCallOk.mono_ctx hctx u.free_ok

theorem libc_free_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed) :=
  AbiCallOk.mono_ctx hctx u.libc_free_ok

theorem free_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullUnitSpec (u.Heap ()) u.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) (u.free_ok_in_ctx hctx)
  intro rb
  dsimp only [freeNullUnitSpec, freeUnitSpec]
  refine pure_sepConj_elim_left fun hnull => ?_
  exact Entails.trans (by sep_perm : u.Heap () ⊢ u.Heap () ∗ emp)
    (sepConj_mono_right (u.Heap ())
      (Entails.trans (pure_sepConj_intro_left hnull Entails.rfl)
        (Entails.trans (by rw [sepConj_emp]; exact Entails.rfl) (sepOr_intro_left _ _))))

theorem libc_free_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullUnitSpec (u.Heap ()) u.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) (u.libc_free_ok_in_ctx hctx)
  intro rb
  dsimp only [freeNullUnitSpec, freeUnitSpec]
  refine pure_sepConj_elim_left fun hnull => ?_
  exact Entails.trans (by sep_perm : u.Heap () ⊢ u.Heap () ∗ emp)
    (sepConj_mono_right (u.Heap ())
      (Entails.trans (pure_sepConj_intro_left hnull Entails.rfl)
        (Entails.trans (by rw [sepConj_emp]; exact Entails.rfl) (sepOr_intro_left _ _))))

theorem free_block_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx)
    (ptr : BitVec 64) (req : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockUnitSpec (u.Heap ()) u.Block ptr req u.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) (u.free_ok_in_ctx hctx)
  intro rb
  dsimp only [freeBlockUnitSpec, freeUnitSpec]
  refine pure_sepConj_elim_left fun ⟨hp, hne⟩ => ?_
  subst hp
  refine Entails.trans (by sep_perm :
      ptsToUninit rb.x0 req ∗ u.Block rb.x0 req ∗ u.Heap () ⊢
      u.Heap () ∗ (ptsToUninit rb.x0 req ∗ u.Block rb.x0 req)) ?_
  refine sepConj_mono_right (u.Heap ()) ?_
  exact Entails.trans (pure_sepConj_intro_left hne Entails.rfl)
    (Entails.trans (sepExists_intro (fun r => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 r ∗ u.Block rb.x0 r) req)
      (sepOr_intro_right _ _))

theorem libc_free_block_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    {ctx : SepProp} (hctx : ctx ⊢ u.Ctx)
    (ptr : BitVec 64) (req : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockUnitSpec (u.Heap ()) u.Block ptr req u.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) (u.libc_free_ok_in_ctx hctx)
  intro rb
  dsimp only [freeBlockUnitSpec, freeUnitSpec]
  refine pure_sepConj_elim_left fun ⟨hp, hne⟩ => ?_
  subst hp
  refine Entails.trans (by sep_perm :
      ptsToUninit rb.x0 req ∗ u.Block rb.x0 req ∗ u.Heap () ⊢
      u.Heap () ∗ (ptsToUninit rb.x0 req ∗ u.Block rb.x0 req)) ?_
  refine sepConj_mono_right (u.Heap ()) ?_
  exact Entails.trans (pure_sepConj_intro_left hne Entails.rfl)
    (Entails.trans (sepExists_intro (fun r => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 r ∗ u.Block rb.x0 r) req)
      (sepOr_intro_right _ _))

/-! ### Projections to `MallocngIface` and `Arm64AllocBackend .oomAllowed` -/

/-- Project `MallocngUnitOomIface` to a budget-invariant `MallocngIface onExit pl maxSingleReq`
    whose `Heap pa sa = u.Heap ()` ignores `(pa, sa)` completely. Existing `MallocngIface`-based
    proofs can instantiate this adapter without rewriting any pool accounting. -/
def toMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    MallocngIface onExit pl maxSingleReq where
  Ctx := u.Ctx
  isPers := u.isPers
  Heap := fun _ _ => u.Heap ()
  HeapCore := fun _ _ => u.HeapCore ()
  Block := u.Block
  heap_eq_errno_sep := fun _ _ => u.heap_eq_errno_sep ()
  Heap_mono := fun _ _ => Entails.rfl
  HeapCore_mono := fun _ _ => Entails.rfl
  mallocStackNeed := u.mallocStackNeed
  reallocStackNeed := u.reallocStackNeed
  freeStackNeed := u.freeStackNeed
  mallocStackNeed_le := u.mallocStackNeed_le
  reallocStackNeed_le := u.reallocStackNeed_le
  freeStackNeed_le := u.freeStackNeed_le
  malloc_ok := fun _ _ =>
    AbiCallOk.conseq (spec := mallocUnitSpec (u.Heap ()) u.Block u.mallocStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [mallocNonOomSpec, mallocUnitSpec]
        exact pure_sepConj_elim_left fun ⟨h1, hmax, _, _⟩ =>
          pure_sepConj_intro_left ⟨h1, hmax⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      u.malloc_ok
  libc_malloc_impl_ok := fun _ _ =>
    AbiCallOk.conseq (spec := mallocUnitSpec (u.Heap ()) u.Block u.mallocStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [mallocNonOomSpec, mallocUnitSpec]
        exact pure_sepConj_elim_left fun ⟨h1, hmax, _, _⟩ =>
          pure_sepConj_intro_left ⟨h1, hmax⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      u.libc_malloc_impl_ok
  realloc_null_ok := fun _ _ =>
    AbiCallOk.conseq (spec := reallocNullUnitSpec (u.Heap ()) u.Block u.reallocStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [reallocNullNonOomSpec, reallocNullUnitSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, hmax, _, _⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, hmax⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      u.realloc_null_ok
  libc_realloc_null_ok := fun _ _ =>
    AbiCallOk.conseq (spec := reallocNullUnitSpec (u.Heap ()) u.Block u.reallocStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [reallocNullNonOomSpec, reallocNullUnitSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, hmax, _, _⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, hmax⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      u.libc_realloc_null_ok
  realloc_ok := fun ptr bs oldReq _ _ =>
    AbiCallOk.conseq (spec := reallocGrowUnitSpec (u.Heap ()) u.Block ptr bs oldReq u.reallocStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [reallocGrowSpec, reallocGrowUnitSpec]
        exact pure_sepConj_elim_left fun ⟨hp, hne, hbs, hle, h1, hmax, _, _⟩ =>
          pure_sepConj_intro_left ⟨hp, hne, hbs, hle, h1, hmax⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (u.realloc_ok ptr bs oldReq)
  libc_realloc_ok := fun ptr bs oldReq _ _ =>
    AbiCallOk.conseq (spec := reallocGrowUnitSpec (u.Heap ()) u.Block ptr bs oldReq u.reallocStackNeed maxSingleReq)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [reallocGrowSpec, reallocGrowUnitSpec]
        exact pure_sepConj_elim_left fun ⟨hp, hne, hbs, hle, h1, hmax, _, _⟩ =>
          pure_sepConj_intro_left ⟨hp, hne, hbs, hle, h1, hmax⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (u.libc_realloc_ok ptr bs oldReq)
  free_ok := fun _ _ _ =>
    AbiCallOk.conseq (spec := freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [freeBudgetSpec, freeUnitSpec]
        refine sepConj_mono_right (u.Heap ()) (sepOr_elim ?_ ?_)
        · exact Entails.trans (by sep_frame; exact hpure.1 : ⌜rb.x0 = 0#64 ∧ _ = 0⌝ ⊢ ⌜rb.x0 = 0#64⌝)
            (sepOr_intro_left _ _)
        · refine sepExists_elim fun req => pure_sepConj_elim_left fun ⟨hne, _⟩ => ?_
          exact Entails.trans (pure_sepConj_intro_left hne Entails.rfl)
            (Entails.trans
              (sepExists_intro (fun r => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 r ∗ u.Block rb.x0 r) req)
              (sepOr_intro_right _ _)))
      (fun _ _ => Entails.rfl)
      u.free_ok
  libc_free_ok := fun _ _ _ =>
    AbiCallOk.conseq (spec := freeUnitSpec (u.Heap ()) u.Block u.freeStackNeed)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [freeBudgetSpec, freeUnitSpec]
        refine sepConj_mono_right (u.Heap ()) (sepOr_elim ?_ ?_)
        · exact Entails.trans (by sep_frame; exact hpure.1 : ⌜rb.x0 = 0#64 ∧ _ = 0⌝ ⊢ ⌜rb.x0 = 0#64⌝)
            (sepOr_intro_left _ _)
        · refine sepExists_elim fun req => pure_sepConj_elim_left fun ⟨hne, _⟩ => ?_
          exact Entails.trans (pure_sepConj_intro_left hne Entails.rfl)
            (Entails.trans
              (sepExists_intro (fun r => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 r ∗ u.Block rb.x0 r) req)
              (sepOr_intro_right _ _)))
      (fun _ _ => Entails.rfl)
      u.libc_free_ok

@[simp] theorem toMallocngIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngIface.Ctx = u.Ctx := by
  unfold toMallocngIface; rfl

@[simp] theorem toMallocngIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) (pa sa : Nat) :
    u.toMallocngIface.Heap pa sa = u.Heap () := by
  unfold toMallocngIface; rfl

@[simp] theorem toMallocngIface_heapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) (pa sa : Nat) :
    u.toMallocngIface.HeapCore pa sa = u.HeapCore () := by
  unfold toMallocngIface; rfl

@[simp] theorem toMallocngIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toMallocngIface.Block = u.Block := by
  unfold toMallocngIface; rfl

theorem toMallocngIface_heap_rebudget {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (pa sa pa' sa' : Nat) :
    u.toMallocngIface.Heap pa sa ⊢ u.toMallocngIface.Heap pa' sa' := by
  rw [toMallocngIface_heap, toMallocngIface_heap]
  exact Entails.rfl

theorem toMallocngIface_heapCore_rebudget {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (pa sa pa' sa' : Nat) :
    u.toMallocngIface.HeapCore pa sa ⊢ u.toMallocngIface.HeapCore pa' sa' := by
  rw [toMallocngIface_heapCore, toMallocngIface_heapCore]
  exact Entails.rfl

theorem toMallocngIface_block_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (ptr : BitVec 64) (req : Nat) :
    u.toMallocngIface.Block ptr req ⊢
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        0 < req ∧
        req ≤ maxSingleReq ∧
        req < 2 ^ 63 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      u.toMallocngIface.Block ptr req := by
  rw [toMallocngIface_block]
  exact u.block_bounds ptr req

theorem toMallocngIface_hasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    HasBlockVaLimit u.toMallocngIface := by
  intro ptr req _ _ _
  refine Entails.trans (sepConj_mono_left _ (u.toMallocngIface_block_bounds ptr req)) ?_
  sep_frame

/-- Project `MallocngUnitOomIface` directly to an unbounded `Arm64AllocBackend onExit .oomAllowed`
    (`maxLiveAllocs := none`, `maxTotalOps := none`). -/
def toArm64AllocBackend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    Arm64AllocBackend onExit .oomAllowed where
  Ctx := u.Ctx
  ctx_pers := u.isPers
  Heap := fun s => ⌜s.WellFormed⌝ ∗ u.Heap ()
  Block := u.Block
  maxReq := maxSingleReq
  maxLiveAllocs := none
  maxTotalOps := none
  mallocAddr := pl.symAddr "malloc"
  freeAddr := pl.symAddr "free"
  reallocAddr := pl.symAddr "realloc"
  mallocStackNeed := u.mallocStackNeed
  freeStackNeed := u.freeStackNeed
  reallocStackNeed := u.reallocStackNeed
  malloc_ok := fun s => by
    have hAbi : AbiCallOk onExit (pl.symAddr "malloc") u.Ctx
        (arm64AllocMallocCallSpec .oomAllowed maxSingleReq none none
          (fun st => ⌜st.WellFormed⌝ ∗ u.Heap ()) u.Block s u.mallocStackNeed).toAbiSpec := by
      apply AbiCallOk.of_exact_stack
      intro rb hsp
      change Reaches onExit (pl.symAddr "malloc")
        (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.mallocStackNeed ∗
          (⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxSingleReq ∧ True ∧ True ∧ True⌝ ∗
            ⌜s.WellFormed⌝ ∗ u.Heap ()))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp u.mallocStackNeed ∗
          (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
            rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
           ptsToUninit rb'.x0 rb.x0.toNat ∗
           u.Block rb'.x0 rb.x0.toNat ∗
           ⌜(s.recordAlloc rb.x0.toNat).WellFormed⌝ ∗ u.Heap ()))
      refine Reaches.assert_pure
        (φ := 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxSingleReq ∧ s.WellFormed)
        (by sep_frame; exact ⟨hpure.1, hpure.2.1, hpure_1⟩) fun ⟨h1, hmr, hwf⟩ => ?_
      have hcall := u.malloc_ok rb u.mallocStackNeed hsp (Nat.le_refl _)
      refine Reaches.conseq ?_ ?_ hcall
      · dsimp only [mallocUnitSpec]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left ⟨h1, hmr⟩ (by sep_frame)
      · intro pc
        dsimp only [mallocUnitSpec]
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
          sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left (AllocState.wellFormed_recordAlloc hwf _) Entails.rfl
    exact fnSpecAt_of_abiCallOk hAbi
  free_block_ok := fun ptr req s => by
    have hAbi : AbiCallOk onExit (pl.symAddr "free") u.Ctx
        (arm64AllocFreeBlockCallSpec (fun st => ⌜st.WellFormed⌝ ∗ u.Heap ()) u.Block
          ptr req s u.freeStackNeed).toAbiSpec := by
      apply AbiCallOk.of_exact_stack
      intro rb hsp
      change Reaches onExit (pl.symAddr "free")
        (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.freeStackNeed ∗
          (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ req ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs⌝ ∗
           ptsToUninit ptr req ∗ u.Block ptr req ∗
           ⌜s.WellFormed⌝ ∗ u.Heap ()))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp u.freeStackNeed ∗
          ⌜(s.recordFree req).WellFormed⌝ ∗ u.Heap ())
      refine Reaches.assert_pure
        (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ s.WellFormed)
        (by sep_frame; exact ⟨hpure.1, hpure.2.1, hpure_1⟩) fun ⟨hp, hne, hwf⟩ => ?_
      have hcall := u.free_block_ok_in_ctx Entails.rfl ptr req rb u.freeStackNeed hsp (Nat.le_refl _)
      refine Reaches.conseq ?_ ?_ hcall
      · dsimp only [freeBlockUnitSpec]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left ⟨hp, hne⟩ (by sep_frame)
      · intro pc
        dsimp only [freeBlockUnitSpec]
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
          sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
        exact pure_sepConj_intro_left (AllocState.wellFormed_recordFree hwf _) Entails.rfl
    exact fnSpecAt_of_abiCallOk hAbi
  free_null_ok := fun s => by
    have hAbi : AbiCallOk onExit (pl.symAddr "free") u.Ctx
        (arm64AllocFreeNullCallSpec (fun st => ⌜st.WellFormed⌝ ∗ u.Heap ())
          s u.freeStackNeed).toAbiSpec := by
      apply AbiCallOk.of_exact_stack
      intro rb hsp
      change Reaches onExit (pl.symAddr "free")
        (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.freeStackNeed ∗
          (⌜rb.x0 = 0#64⌝ ∗ ⌜s.WellFormed⌝ ∗ u.Heap ()))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp u.freeStackNeed ∗
          ⌜s.WellFormed⌝ ∗ u.Heap ())
      refine Reaches.assert_pure (φ := rb.x0 = 0#64 ∧ s.WellFormed)
        (by sep_frame) fun ⟨hnull, hwf⟩ => ?_
      have hcall := u.free_null_ok_in_ctx Entails.rfl rb u.freeStackNeed hsp (Nat.le_refl _)
      refine Reaches.conseq ?_ ?_ hcall
      · dsimp only [freeNullUnitSpec]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left hnull (by sep_frame)
      · intro pc
        dsimp only [freeNullUnitSpec]
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
          sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
        exact pure_sepConj_intro_left hwf Entails.rfl
    exact fnSpecAt_of_abiCallOk hAbi
  realloc_null_ok := fun s => by
    have hAbi : AbiCallOk onExit (pl.symAddr "realloc") u.Ctx
        (arm64AllocReallocNullCallSpec .oomAllowed maxSingleReq none none
          (fun st => ⌜st.WellFormed⌝ ∗ u.Heap ()) u.Block s u.reallocStackNeed).toAbiSpec := by
      apply AbiCallOk.of_exact_stack
      intro rb hsp
      change Reaches onExit (pl.symAddr "realloc")
        (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.reallocStackNeed ∗
          (⌜rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq ∧ True ∧ True ∧ True⌝ ∗
            ⌜s.WellFormed⌝ ∗ u.Heap ()))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp u.reallocStackNeed ∗
          (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
            rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
           ptsToUninit rb'.x0 rb.x1.toNat ∗
           u.Block rb'.x0 rb.x1.toNat ∗
           ⌜(s.recordAlloc rb.x1.toNat).WellFormed⌝ ∗ u.Heap ()))
      refine Reaches.assert_pure
        (φ := rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq ∧ s.WellFormed)
        (by sep_frame; exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure_1⟩) fun ⟨hx0, h1, hmr, hwf⟩ => ?_
      have hcall := u.realloc_null_ok rb u.reallocStackNeed hsp (Nat.le_refl _)
      refine Reaches.conseq ?_ ?_ hcall
      · dsimp only [reallocNullUnitSpec]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left ⟨hx0, h1, hmr⟩ (by sep_frame)
      · intro pc
        dsimp only [reallocNullUnitSpec]
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
          sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left (AllocState.wellFormed_recordAlloc hwf _) Entails.rfl
    exact fnSpecAt_of_abiCallOk hAbi
  realloc_grow_ok := fun ptr bs oldReq s => by
    have hAbi : AbiCallOk onExit (pl.symAddr "realloc") u.Ctx
        (arm64AllocReallocGrowCallSpec .oomAllowed maxSingleReq none none
          (fun st => ⌜st.WellFormed⌝ ∗ u.Heap ()) u.Block ptr bs oldReq s
          u.reallocStackNeed).toAbiSpec := by
      apply AbiCallOk.of_exact_stack
      intro rb hsp
      change Reaches onExit (pl.symAddr "realloc")
        (u.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp u.reallocStackNeed ∗
          (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
            1 ≤ oldReq ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq ∧
            oldReq ≤ s.liveBytes ∧ 1 ≤ s.liveAllocs ∧ True ∧ True ∧ True⌝ ∗
           ptsTo ptr .full bs ∗
           ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
           u.Block ptr oldReq ∗
           ⌜s.WellFormed⌝ ∗ u.Heap ()))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp u.reallocStackNeed ∗
          (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
            rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
           ptsTo rb'.x0 .full bs ∗
           ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x1.toNat - bs.length) ∗
           u.Block rb'.x0 rb.x1.toNat ∗
           ⌜(s.recordReallocGrow oldReq rb.x1.toNat).WellFormed⌝ ∗ u.Heap ()))
      refine Reaches.assert_pure
        (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
          1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq ∧ s.WellFormed)
        (by
          sep_frame
          exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1,
            hpure.2.2.2.2.2.1, hpure.2.2.2.2.2.2.1, hpure_1⟩)
        fun ⟨hp, hne, hbs, hle, hn1, hmr, hwf⟩ => ?_
      have hcall := u.realloc_ok ptr bs oldReq rb u.reallocStackNeed hsp (Nat.le_refl _)
      refine Reaches.conseq ?_ ?_ hcall
      · dsimp only [reallocGrowUnitSpec]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left ⟨hp, hne, hbs, hle, hn1, hmr⟩ (by sep_frame)
      · intro pc
        dsimp only [reallocGrowUnitSpec]
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
          sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
        exact pure_sepConj_intro_left (AllocState.wellFormed_recordReallocGrow hwf _ _) Entails.rfl
    exact fnSpecAt_of_abiCallOk hAbi

@[simp] theorem toArm64AllocBackend_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toArm64AllocBackend.Ctx = u.Ctx := by
  unfold toArm64AllocBackend; rfl

@[simp] theorem toArm64AllocBackend_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) (s : AllocState) :
    u.toArm64AllocBackend.Heap s = (⌜s.WellFormed⌝ ∗ u.Heap ()) := by
  unfold toArm64AllocBackend; rfl

@[simp] theorem toArm64AllocBackend_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toArm64AllocBackend.Block = u.Block := by
  unfold toArm64AllocBackend; rfl

@[simp] theorem toArm64AllocBackend_maxReq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toArm64AllocBackend.maxReq = maxSingleReq := by
  unfold toArm64AllocBackend; rfl

@[simp] theorem toArm64AllocBackend_maxLiveAllocs {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toArm64AllocBackend.maxLiveAllocs = none := by
  unfold toArm64AllocBackend; rfl

@[simp] theorem toArm64AllocBackend_maxTotalOps {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) :
    u.toArm64AllocBackend.maxTotalOps = none := by
  unfold toArm64AllocBackend; rfl

theorem toArm64AllocBackend_heap_wellFormed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq) (s : AllocState) :
    u.toArm64AllocBackend.Heap s ⊢ ⌜s.WellFormed⌝ ∗ u.toArm64AllocBackend.Heap s := by
  rw [toArm64AllocBackend_heap]
  exact pure_sepConj_elim_left fun hwf =>
    pure_sepConj_intro_left hwf (pure_sepConj_intro_left hwf Entails.rfl)

end MallocngUnitOomIface

/-! ## 3. Generic Replenishing Constructor Over Any OOM-Replenishable `MallocngIface` -/

theorem mallocPhysCost_le_pow95 {req : Nat} (hreq : req ≤ Pure.MAX_MALLOC_REQ) :
    Pure.mallocPhysCost req ≤ 2 ^ 95 := by
  unfold Pure.MAX_MALLOC_REQ at hreq
  unfold Pure.mallocPhysCost
  split
  · simp only [Nat.min_def]; split <;> omega
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

private theorem reallocPhysCost_le_pow95 {newReq : Nat} (hreq : newReq ≤ Pure.MAX_MALLOC_REQ) :
    Pure.reallocPhysCost newReq ≤ 2 ^ 95 :=
  mallocPhysCost_le_pow95 hreq

/-- OOM-mode heap core wrapping `m.HeapCore` with persistent `oomAllowed` and an existentially
    quantified positive slot budget (`1 ≤ sa`), replenished on demand before every allocating
    call. -/
def unboundedOomHeapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq) : SepProp :=
  oomAllowed ∗ ∃ₛ (pa sa : Nat), ⌜1 ≤ sa⌝ ∗ m.HeapCore pa sa

/-- OOM-mode full heap (`ErrnoOwn ∗ unboundedOomHeapCore m`). -/
def unboundedOomHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq) : SepProp :=
  ErrnoOwn ∗ unboundedOomHeapCore m

/-- OOM-mode block token wrapping `block` with pure non-null, 16-byte-alignment, positive size
    (`1 ≤ req ≤ maxSingleReq`), and user-VA / no-wraparound bounds
    (`ptr.toNat + req ≤ USER_VA_LIMIT`). -/
def unboundedOomBlock (block : BitVec 64 → Nat → SepProp) (maxSingleReq : Nat)
    (ptr : BitVec 64) (req : Nat) : SepProp :=
  ⌜ptr ≠ 0#64 ∧
    ptr.toNat % 16 = 0 ∧
    1 ≤ req ∧
    req ≤ maxSingleReq ∧
    ptr.toNat + req ≤ USER_VA_LIMIT ∧
    ptr.toNat + req ≤ 2 ^ 64⌝ ∗
  block ptr req

theorem unboundedOomBlock_bounds (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq : Nat) (ptr : BitVec 64) (req : Nat) :
    unboundedOomBlock block maxSingleReq ptr req ⊢
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        1 ≤ req ∧
        req ≤ maxSingleReq ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      unboundedOomBlock block maxSingleReq ptr req := by
  unfold unboundedOomBlock
  exact pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

theorem unboundedOomBlock_to_base (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq : Nat) (ptr : BitVec 64) (req : Nat) :
    unboundedOomBlock block maxSingleReq ptr req ⊢ block ptr req := by
  unfold unboundedOomBlock
  sep_frame

theorem unboundedOomBlock_intro {block : BitVec 64 → Nat → SepProp}
    {maxSingleReq : Nat} {ptr : BitVec 64} {req : Nat}
    (hne : ptr ≠ 0#64) (hal : ptr.toNat % 16 = 0)
    (h1 : 1 ≤ req) (hmax : req ≤ maxSingleReq)
    (hva : ptr.toNat + req ≤ USER_VA_LIMIT) (h64 : ptr.toNat + req ≤ 2 ^ 64) :
    block ptr req ⊢ unboundedOomBlock block maxSingleReq ptr req :=
  pure_sepConj_intro_left ⟨hne, hal, h1, hmax, hva, h64⟩ Entails.rfl

theorem unboundedOomHeap_replenish {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa'))
    (pa' sa' : Nat) (hpa' : pa' ≤ 2 ^ 95) :
    unboundedOomHeap m ⊢ |==> (oomAllowed ∗ m.Heap pa' sa') := by
  dsimp only [unboundedOomHeap, unboundedOomHeapCore]
  rw [sepExists_sepConj_right, sepExists_sepConj_right]
  refine sepExists_elim fun pa => ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right]
  refine sepExists_elim fun sa => ?_
  refine Entails.trans (by sep_perm :
      ErrnoOwn ∗ oomAllowed ∗ ⌜1 ≤ sa⌝ ∗ m.HeapCore pa sa ⊢
      ⌜1 ≤ sa⌝ ∗ ErrnoOwn ∗ (oomAllowed ∗ m.HeapCore pa sa)) ?_
  refine pure_sepConj_elim_left fun hsa => ?_
  refine Entails.trans (sepConj_mono_right ErrnoOwn (hReplenish pa sa pa' sa' hsa hpa')) ?_
  refine Entails.trans (bupd_frame_l ErrnoOwn _) (bupd_mono ?_)
  rw [m.heap_eq_errno_sep pa' sa']
  sep_perm

theorem unboundedOomHeap_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (pa sa : Nat) (hsa : 1 ≤ sa) :
    (oomAllowed ∗ m.Heap pa sa) ⊢ unboundedOomHeap m := by
  dsimp only [unboundedOomHeap, unboundedOomHeapCore]
  rw [m.heap_eq_errno_sep pa sa]
  refine Entails.trans (by sep_perm :
      oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ⊢
      ErrnoOwn ∗ oomAllowed ∗ m.HeapCore pa sa) ?_
  refine sepConj_mono_right ErrnoOwn (sepConj_mono_right oomAllowed ?_)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left hsa Entails.rfl

theorem unboundedOomHeap_pack_r {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (pa sa : Nat) (hsa : 1 ≤ sa) :
    (m.Heap pa sa ∗ oomAllowed) ⊢ unboundedOomHeap m :=
  Entails.trans (by sep_perm) (unboundedOomHeap_pack m pa sa hsa)

/-- Construct a genuine `B = Unit` unbounded `MallocngUnitOomIface` from any `MallocngIface`
    whose `HeapCore` supports OOM-mode replenishment (`mallocngHeapCore_oom_replenish`). -/
def mkMallocngUnitOomIfaceOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ := by exact Nat.le_refl _)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa')) :
    MallocngUnitOomIface onExit pl maxSingleReq where
  Ctx := m.Ctx
  isPers := m.isPers
  Heap := fun _ => unboundedOomHeap m
  HeapCore := fun _ => unboundedOomHeapCore m
  Block := unboundedOomBlock m.Block maxSingleReq
  heap_eq_errno_sep := fun _ => rfl
  block_bounds := fun ptr req => by
    refine Entails.trans (unboundedOomBlock_bounds m.Block maxSingleReq ptr req) ?_
    refine pure_sepConj_elim_left fun ⟨hne, hal, h1, hmr, hva, h64⟩ => ?_
    have hlt63 : req < 2 ^ 63 := by
      have hmax : Pure.MAX_MALLOC_REQ < 2 ^ 63 := by unfold Pure.MAX_MALLOC_REQ; omega
      omega
    exact pure_sepConj_intro_left ⟨hne, hal, by omega, hmr, hlt63, hva, h64⟩ Entails.rfl
  mallocStackNeed := m.mallocStackNeed
  reallocStackNeed := m.reallocStackNeed
  freeStackNeed := m.freeStackNeed
  mallocStackNeed_le := m.mallocStackNeed_le
  reallocStackNeed_le := m.reallocStackNeed_le
  freeStackNeed_le := m.freeStackNeed_le
  malloc_ok := by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [mallocUnitSpec]
    refine Reaches.assert_pure (φ := 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxSingleReq)
      (by sep_frame) fun ⟨h1, hmr⟩ => ?_
    let pa' := Pure.mallocPhysCost rb.x0.toNat
    let sa' := Pure.mallocSlotsCost rb.x0.toNat + 1
    have hpa' : pa' ≤ 2 ^ 95 := mallocPhysCost_le_pow95 (Nat.le_trans hmr hMaxReq)
    refine Reaches.bupd_in_pre
      (Pre := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.mallocStackNeed)
      (A := unboundedOomHeap m) (B := oomAllowed ∗ m.Heap pa' sa')
      (by sep_frame) (unboundedOomHeap_replenish m hReplenish pa' sa' hpa') ?_
    have hcall := m.malloc_ok pa' sa' rb m.mallocStackNeed hsp (Nat.le_refl _)
    have hframed := Reaches.frame oomAllowed hcall
    refine Reaches.conseq ?_ ?_ hframed
    · dsimp only [mallocNonOomSpec]
      refine Entails.trans (by sep_perm :
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.mallocStackNeed) ∗ oomAllowed ∗ m.Heap pa' sa' ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.mallocStackNeed ∗ m.Heap pa' sa') ∗ oomAllowed) ?_
      refine sepConj_mono_left oomAllowed ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      exact pure_sepConj_intro_left ⟨h1, hmr, Nat.le_refl _, by dsimp only [sa']; omega⟩ Entails.rfl
    · intro pc
      dsimp only [mallocNonOomSpec]
      refine Entails.trans (by sep_perm :
          (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp m.mallocStackNeed ∗
            ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb'.x0 rb.x0.toNat ∗ m.Block rb'.x0 rb.x0.toNat ∗
            m.Heap (pa' - Pure.mallocPhysCost rb.x0.toNat) (sa' - Pure.mallocSlotsCost rb.x0.toNat)) ∗
            oomAllowed ⊢
          ⌜pc = rb.x30⌝ ∗
            (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.mallocStackNeed ∗
              ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit rb'.x0 rb.x0.toNat ∗ m.Block rb'.x0 rb.x0.toNat ∗
              m.Heap (pa' - Pure.mallocPhysCost rb.x0.toNat) (sa' - Pure.mallocSlotsCost rb.x0.toNat)) ∗
            oomAllowed) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
      refine pure_sepConj_intro_left ⟨hne, hal, hva, h64⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono
        (unboundedOomBlock_intro hne hal h1 hmr hva h64)
        (unboundedOomHeap_pack_r m _ _ (by dsimp only [sa']; omega)))
  libc_malloc_impl_ok := by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [mallocUnitSpec]
    refine Reaches.assert_pure (φ := 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxSingleReq)
      (by sep_frame) fun ⟨h1, hmr⟩ => ?_
    let pa' := Pure.mallocPhysCost rb.x0.toNat
    let sa' := Pure.mallocSlotsCost rb.x0.toNat + 1
    have hpa' : pa' ≤ 2 ^ 95 := mallocPhysCost_le_pow95 (Nat.le_trans hmr hMaxReq)
    refine Reaches.bupd_in_pre
      (Pre := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.mallocStackNeed)
      (A := unboundedOomHeap m) (B := oomAllowed ∗ m.Heap pa' sa')
      (by sep_frame) (unboundedOomHeap_replenish m hReplenish pa' sa' hpa') ?_
    have hcall := m.libc_malloc_impl_ok pa' sa' rb m.mallocStackNeed hsp (Nat.le_refl _)
    have hframed := Reaches.frame oomAllowed hcall
    refine Reaches.conseq ?_ ?_ hframed
    · dsimp only [mallocNonOomSpec]
      refine Entails.trans (by sep_perm :
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.mallocStackNeed) ∗ oomAllowed ∗ m.Heap pa' sa' ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.mallocStackNeed ∗ m.Heap pa' sa') ∗ oomAllowed) ?_
      refine sepConj_mono_left oomAllowed ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      exact pure_sepConj_intro_left ⟨h1, hmr, Nat.le_refl _, by dsimp only [sa']; omega⟩ Entails.rfl
    · intro pc
      dsimp only [mallocNonOomSpec]
      refine Entails.trans (by sep_perm :
          (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp m.mallocStackNeed ∗
            ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb'.x0 rb.x0.toNat ∗ m.Block rb'.x0 rb.x0.toNat ∗
            m.Heap (pa' - Pure.mallocPhysCost rb.x0.toNat) (sa' - Pure.mallocSlotsCost rb.x0.toNat)) ∗
            oomAllowed ⊢
          ⌜pc = rb.x30⌝ ∗
            (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.mallocStackNeed ∗
              ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit rb'.x0 rb.x0.toNat ∗ m.Block rb'.x0 rb.x0.toNat ∗
              m.Heap (pa' - Pure.mallocPhysCost rb.x0.toNat) (sa' - Pure.mallocSlotsCost rb.x0.toNat)) ∗
            oomAllowed) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
      refine pure_sepConj_intro_left ⟨hne, hal, hva, h64⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono
        (unboundedOomBlock_intro hne hal h1 hmr hva h64)
        (unboundedOomHeap_pack_r m _ _ (by dsimp only [sa']; omega)))
  realloc_null_ok := by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [reallocNullUnitSpec]
    refine Reaches.assert_pure
      (φ := rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq)
      (by sep_frame) fun ⟨hx0, h1, hmr⟩ => ?_
    let pa' := Pure.mallocPhysCost rb.x1.toNat
    let sa' := Pure.mallocSlotsCost rb.x1.toNat + 1
    have hpa' : pa' ≤ 2 ^ 95 := mallocPhysCost_le_pow95 (Nat.le_trans hmr hMaxReq)
    refine Reaches.bupd_in_pre
      (Pre := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed)
      (A := unboundedOomHeap m) (B := oomAllowed ∗ m.Heap pa' sa')
      (by sep_frame) (unboundedOomHeap_replenish m hReplenish pa' sa' hpa') ?_
    have hcall := m.realloc_null_ok pa' sa' rb m.reallocStackNeed hsp (Nat.le_refl _)
    have hframed := Reaches.frame oomAllowed hcall
    refine Reaches.conseq ?_ ?_ hframed
    · dsimp only [reallocNullNonOomSpec]
      refine Entails.trans (by sep_perm :
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed) ∗ oomAllowed ∗ m.Heap pa' sa' ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗ m.Heap pa' sa') ∗ oomAllowed) ?_
      refine sepConj_mono_left oomAllowed ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      exact pure_sepConj_intro_left ⟨hx0, h1, hmr, Nat.le_refl _, by dsimp only [sa']; omega⟩ Entails.rfl
    · intro pc
      dsimp only [reallocNullNonOomSpec]
      refine Entails.trans (by sep_perm :
          (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp m.reallocStackNeed ∗
            ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb'.x0 rb.x1.toNat ∗ m.Block rb'.x0 rb.x1.toNat ∗
            m.Heap (pa' - Pure.mallocPhysCost rb.x1.toNat) (sa' - Pure.mallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed ⊢
          ⌜pc = rb.x30⌝ ∗
            (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.reallocStackNeed ∗
              ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit rb'.x0 rb.x1.toNat ∗ m.Block rb'.x0 rb.x1.toNat ∗
              m.Heap (pa' - Pure.mallocPhysCost rb.x1.toNat) (sa' - Pure.mallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
      refine pure_sepConj_intro_left ⟨hne, hal, hva, h64⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono
        (unboundedOomBlock_intro hne hal h1 hmr hva h64)
        (unboundedOomHeap_pack_r m _ _ (by dsimp only [sa']; omega)))
  libc_realloc_null_ok := by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [reallocNullUnitSpec]
    refine Reaches.assert_pure
      (φ := rb.x0 = 0#64 ∧ 1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq)
      (by sep_frame) fun ⟨hx0, h1, hmr⟩ => ?_
    let pa' := Pure.mallocPhysCost rb.x1.toNat
    let sa' := Pure.mallocSlotsCost rb.x1.toNat + 1
    have hpa' : pa' ≤ 2 ^ 95 := mallocPhysCost_le_pow95 (Nat.le_trans hmr hMaxReq)
    refine Reaches.bupd_in_pre
      (Pre := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed)
      (A := unboundedOomHeap m) (B := oomAllowed ∗ m.Heap pa' sa')
      (by sep_frame) (unboundedOomHeap_replenish m hReplenish pa' sa' hpa') ?_
    have hcall := m.libc_realloc_null_ok pa' sa' rb m.reallocStackNeed hsp (Nat.le_refl _)
    have hframed := Reaches.frame oomAllowed hcall
    refine Reaches.conseq ?_ ?_ hframed
    · dsimp only [reallocNullNonOomSpec]
      refine Entails.trans (by sep_perm :
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed) ∗ oomAllowed ∗ m.Heap pa' sa' ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗ m.Heap pa' sa') ∗ oomAllowed) ?_
      refine sepConj_mono_left oomAllowed ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      exact pure_sepConj_intro_left ⟨hx0, h1, hmr, Nat.le_refl _, by dsimp only [sa']; omega⟩ Entails.rfl
    · intro pc
      dsimp only [reallocNullNonOomSpec]
      refine Entails.trans (by sep_perm :
          (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp m.reallocStackNeed ∗
            ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb'.x0 rb.x1.toNat ∗ m.Block rb'.x0 rb.x1.toNat ∗
            m.Heap (pa' - Pure.mallocPhysCost rb.x1.toNat) (sa' - Pure.mallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed ⊢
          ⌜pc = rb.x30⌝ ∗
            (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.reallocStackNeed ∗
              ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit rb'.x0 rb.x1.toNat ∗ m.Block rb'.x0 rb.x1.toNat ∗
              m.Heap (pa' - Pure.mallocPhysCost rb.x1.toNat) (sa' - Pure.mallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
      refine pure_sepConj_intro_left ⟨hne, hal, hva, h64⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono
        (unboundedOomBlock_intro hne hal h1 hmr hva h64)
        (unboundedOomHeap_pack_r m _ _ (by dsimp only [sa']; omega)))
  realloc_ok := fun ptr bs oldReq => by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [reallocGrowUnitSpec]
    refine Reaches.assert_pure
      (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
        1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq)
      (by sep_frame) fun ⟨hp, hne, hbs, hle, hn1, hmr⟩ => ?_
    let pa' := Pure.reallocPhysCost rb.x1.toNat
    let sa' := Pure.reallocSlotsCost rb.x1.toNat + 1
    have hpa' : pa' ≤ 2 ^ 95 := reallocPhysCost_le_pow95 (Nat.le_trans hmr hMaxReq)
    refine Reaches.bupd_in_pre
      (Pre := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        unboundedOomBlock m.Block maxSingleReq ptr oldReq)
      (A := unboundedOomHeap m) (B := oomAllowed ∗ m.Heap pa' sa')
      (by sep_frame) (unboundedOomHeap_replenish m hReplenish pa' sa' hpa') ?_
    have hcall := m.realloc_ok ptr bs oldReq pa' sa' rb m.reallocStackNeed hsp (Nat.le_refl _)
    have hframed := Reaches.frame oomAllowed hcall
    refine Reaches.conseq ?_ ?_ hframed
    · dsimp only [reallocGrowSpec]
      refine Entails.trans (by sep_perm :
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            unboundedOomBlock m.Block maxSingleReq ptr oldReq) ∗ oomAllowed ∗ m.Heap pa' sa' ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            unboundedOomBlock m.Block maxSingleReq ptr oldReq ∗ m.Heap pa' sa') ∗ oomAllowed) ?_
      refine sepConj_mono_left oomAllowed ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      refine pure_sepConj_intro_left
        ⟨hp, hne, hbs, hle, hn1, hmr, Nat.le_refl _, by dsimp only [sa']; omega⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (unboundedOomBlock_to_base m.Block maxSingleReq ptr oldReq)))
    · intro pc
      dsimp only [reallocGrowSpec]
      refine Entails.trans (by sep_perm :
          (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp m.reallocStackNeed ∗
            ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo rb'.x0 .full bs ∗
            ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x1.toNat - bs.length) ∗
            m.Block rb'.x0 rb.x1.toNat ∗
            m.Heap (pa' - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
              (sa' - Pure.reallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed ⊢
          ⌜pc = rb.x30⌝ ∗
            (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.reallocStackNeed ∗
              ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
              ptsTo rb'.x0 .full bs ∗
              ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x1.toNat - bs.length) ∗
              m.Block rb'.x0 rb.x1.toNat ∗
              m.Heap (pa' - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
                (sa' - Pure.reallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hne', hal', hva', h64'⟩ => ?_
      refine pure_sepConj_intro_left ⟨hne', hal', hva', h64'⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono
        (unboundedOomBlock_intro hne' hal' hn1 hmr hva' h64')
        (unboundedOomHeap_pack_r m _ _ (by dsimp only [sa']; omega))))
  libc_realloc_ok := fun ptr bs oldReq => by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [reallocGrowUnitSpec]
    refine Reaches.assert_pure
      (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x1.toNat ∧
        1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ maxSingleReq)
      (by sep_frame) fun ⟨hp, hne, hbs, hle, hn1, hmr⟩ => ?_
    let pa' := Pure.reallocPhysCost rb.x1.toNat
    let sa' := Pure.reallocSlotsCost rb.x1.toNat + 1
    have hpa' : pa' ≤ 2 ^ 95 := reallocPhysCost_le_pow95 (Nat.le_trans hmr hMaxReq)
    refine Reaches.bupd_in_pre
      (Pre := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        unboundedOomBlock m.Block maxSingleReq ptr oldReq)
      (A := unboundedOomHeap m) (B := oomAllowed ∗ m.Heap pa' sa')
      (by sep_frame) (unboundedOomHeap_replenish m hReplenish pa' sa' hpa') ?_
    have hcall := m.libc_realloc_ok ptr bs oldReq pa' sa' rb m.reallocStackNeed hsp (Nat.le_refl _)
    have hframed := Reaches.frame oomAllowed hcall
    refine Reaches.conseq ?_ ?_ hframed
    · dsimp only [reallocGrowSpec]
      refine Entails.trans (by sep_perm :
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            unboundedOomBlock m.Block maxSingleReq ptr oldReq) ∗ oomAllowed ∗ m.Heap pa' sa' ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.reallocStackNeed ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            unboundedOomBlock m.Block maxSingleReq ptr oldReq ∗ m.Heap pa' sa') ∗ oomAllowed) ?_
      refine sepConj_mono_left oomAllowed ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      refine pure_sepConj_intro_left
        ⟨hp, hne, hbs, hle, hn1, hmr, Nat.le_refl _, by dsimp only [sa']; omega⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (unboundedOomBlock_to_base m.Block maxSingleReq ptr oldReq)))
    · intro pc
      dsimp only [reallocGrowSpec]
      refine Entails.trans (by sep_perm :
          (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp m.reallocStackNeed ∗
            ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
              rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo rb'.x0 .full bs ∗
            ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x1.toNat - bs.length) ∗
            m.Block rb'.x0 rb.x1.toNat ∗
            m.Heap (pa' - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
              (sa' - Pure.reallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed ⊢
          ⌜pc = rb.x30⌝ ∗
            (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.reallocStackNeed ∗
              ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
                rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
              ptsTo rb'.x0 .full bs ∗
              ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x1.toNat - bs.length) ∗
              m.Block rb'.x0 rb.x1.toNat ∗
              m.Heap (pa' - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
                (sa' - Pure.reallocSlotsCost rb.x1.toNat)) ∗
            oomAllowed) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hne', hal', hva', h64'⟩ => ?_
      refine pure_sepConj_intro_left ⟨hne', hal', hva', h64'⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono
        (unboundedOomBlock_intro hne' hal' hn1 hmr hva' h64')
        (unboundedOomHeap_pack_r m _ _ (by dsimp only [sa']; omega))))
  free_ok := by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [freeUnitSpec, unboundedOomHeap, unboundedOomHeapCore]
    conv => lhs; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    refine Reaches.exists_left fun pa => Reaches.exists_left fun sa => ?_
    refine Reaches.assert_pure (φ := 1 ≤ sa) (by sep_frame) fun hsa => ?_
    refine Reaches.mono_pre ?_
      (Reaches.or_left
        (P1 := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
          oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗ ⌜rb.x0 = 0#64⌝)
        (P2 := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
          oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗
          ∃ₛ req, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req)
        ?_ ?_)
    · refine Entails.trans (by sep_perm :
          m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
            (ErrnoOwn ∗ oomAllowed ∗ ⌜1 ≤ sa⌝ ∗ m.HeapCore pa sa) ∗
            (⌜rb.x0 = 0#64⌝ ∨ₛ ∃ₛ req, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req) ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
            oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa) ∗
            (⌜rb.x0 = 0#64⌝ ∨ₛ ∃ₛ req, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req)) ?_
      rw [sepOr_sepConj_right]
      exact sepOr_elim (Entails.trans (by sep_perm) (sepOr_intro_left _ _))
        (Entails.trans (by sep_perm) (sepOr_intro_right _ _))
    · refine Reaches.assert_pure (φ := rb.x0 = 0#64) (by sep_frame) fun hnull => ?_
      have hcall := m.free_null_ok_in_ctx Entails.rfl pa sa rb m.freeStackNeed hsp (Nat.le_refl _)
      have hframed := Reaches.frame oomAllowed hcall
      refine Reaches.conseq ?_ ?_ hframed
      · dsimp only [freeNullBudgetSpec]
        rw [m.heap_eq_errno_sep pa sa]
        refine Entails.trans (by sep_perm :
            m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗ ⌜rb.x0 = 0#64⌝ ⊢
            (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              (ErrnoOwn ∗ m.HeapCore pa sa)) ∗ oomAllowed) ?_
        refine sepConj_mono_left oomAllowed ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact pure_sepConj_intro_left hnull Entails.rfl
      · intro pc
        dsimp only [freeNullBudgetSpec]
        refine Entails.trans (by sep_perm :
            (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.freeStackNeed ∗ m.Heap pa sa) ∗ oomAllowed ⊢
            ⌜pc = rb.x30⌝ ∗
              (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
                StackBelow rb.sp m.freeStackNeed ∗ m.Heap pa sa) ∗ oomAllowed) ?_
        refine sepConj_mono_right _ ?_
        rw [sepExists_sepConj_left]
        refine sepExists_mono fun rb' => ?_
        refine Entails.trans (by sep_perm) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact unboundedOomHeap_pack_r m pa sa hsa
    · conv => lhs; simp only [sepExists_sepConj_right]
      refine Reaches.exists_left fun req => ?_
      refine Reaches.assert_pure (φ := rb.x0 ≠ 0#64) (by sep_frame) fun hne => ?_
      have hcall := m.free_block_ok_in_ctx Entails.rfl rb.x0 req pa sa rb m.freeStackNeed hsp (Nat.le_refl _)
      have hframed := Reaches.frame oomAllowed hcall
      refine Reaches.conseq ?_ ?_ hframed
      · dsimp only [freeBlockBudgetSpec]
        rw [m.heap_eq_errno_sep pa sa]
        refine Entails.trans (by sep_perm :
            m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗
              ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req ⊢
            (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req ∗
              (ErrnoOwn ∗ m.HeapCore pa sa)) ∗ oomAllowed) ?_
        refine sepConj_mono_left oomAllowed ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        refine pure_sepConj_intro_left ⟨rfl, hne⟩ ?_
        exact sepConj_mono_right _ (sepConj_mono_left _
          (unboundedOomBlock_to_base m.Block maxSingleReq rb.x0 req))
      · intro pc
        dsimp only [freeBlockBudgetSpec]
        refine Entails.trans (by sep_perm :
            (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.freeStackNeed ∗ m.Heap (pa + Pure.freePhysRefund req) sa) ∗ oomAllowed ⊢
            ⌜pc = rb.x30⌝ ∗
              (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
                StackBelow rb.sp m.freeStackNeed ∗ m.Heap (pa + Pure.freePhysRefund req) sa) ∗ oomAllowed) ?_
        refine sepConj_mono_right _ ?_
        rw [sepExists_sepConj_left]
        refine sepExists_mono fun rb' => ?_
        refine Entails.trans (by sep_perm) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact unboundedOomHeap_pack_r m (pa + Pure.freePhysRefund req) sa hsa
  libc_free_ok := by
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [freeUnitSpec, unboundedOomHeap, unboundedOomHeapCore]
    conv => lhs; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    refine Reaches.exists_left fun pa => Reaches.exists_left fun sa => ?_
    refine Reaches.assert_pure (φ := 1 ≤ sa) (by sep_frame) fun hsa => ?_
    refine Reaches.mono_pre ?_
      (Reaches.or_left
        (P1 := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
          oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗ ⌜rb.x0 = 0#64⌝)
        (P2 := m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
          oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗
          ∃ₛ req, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req)
        ?_ ?_)
    · refine Entails.trans (by sep_perm :
          m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
            (ErrnoOwn ∗ oomAllowed ∗ ⌜1 ≤ sa⌝ ∗ m.HeapCore pa sa) ∗
            (⌜rb.x0 = 0#64⌝ ∨ₛ ∃ₛ req, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req) ⊢
          (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
            oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa) ∗
            (⌜rb.x0 = 0#64⌝ ∨ₛ ∃ₛ req, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req)) ?_
      rw [sepOr_sepConj_right]
      exact sepOr_elim (Entails.trans (by sep_perm) (sepOr_intro_left _ _))
        (Entails.trans (by sep_perm) (sepOr_intro_right _ _))
    · refine Reaches.assert_pure (φ := rb.x0 = 0#64) (by sep_frame) fun hnull => ?_
      have hcall := m.libc_free_ok 0 pa sa rb m.freeStackNeed hsp (Nat.le_refl _)
      have hframed := Reaches.frame oomAllowed hcall
      refine Reaches.conseq ?_ ?_ hframed
      · dsimp only [freeBudgetSpec]
        rw [m.heap_eq_errno_sep pa sa]
        refine Entails.trans (by sep_perm :
            m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗ ⌜rb.x0 = 0#64⌝ ⊢
            (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              ((ErrnoOwn ∗ m.HeapCore pa sa) ∗ emp)) ∗ oomAllowed) ?_
        refine sepConj_mono_left oomAllowed ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        refine sepConj_mono_right _ ?_
        exact Entails.trans (pure_sepConj_intro_left (φ := rb.x0 = 0#64 ∧ 0 = 0) ⟨hnull, rfl⟩ Entails.rfl)
          (Entails.trans (by rw [sepConj_emp]; exact Entails.rfl) (sepOr_intro_left _ _))
      · intro pc
        dsimp only [freeBudgetSpec]
        refine Entails.trans (by sep_perm :
            (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.freeStackNeed ∗ m.Heap (pa + 0) sa) ∗ oomAllowed ⊢
            ⌜pc = rb.x30⌝ ∗
              (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
                StackBelow rb.sp m.freeStackNeed ∗ m.Heap (pa + 0) sa) ∗ oomAllowed) ?_
        refine sepConj_mono_right _ ?_
        rw [sepExists_sepConj_left]
        refine sepExists_mono fun rb' => ?_
        refine Entails.trans (by sep_perm) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact unboundedOomHeap_pack_r m (pa + 0) sa hsa
    · conv => lhs; simp only [sepExists_sepConj_right]
      refine Reaches.exists_left fun req => ?_
      refine Reaches.assert_pure (φ := rb.x0 ≠ 0#64) (by sep_frame) fun hne => ?_
      have hcall := m.libc_free_ok (Pure.freePhysRefund req) pa sa rb m.freeStackNeed hsp (Nat.le_refl _)
      have hframed := Reaches.frame oomAllowed hcall
      refine Reaches.conseq ?_ ?_ hframed
      · dsimp only [freeBudgetSpec]
        rw [m.heap_eq_errno_sep pa sa]
        refine Entails.trans (by sep_perm :
            m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              oomAllowed ∗ ErrnoOwn ∗ m.HeapCore pa sa ∗
              ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req ⊢
            (m.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp m.freeStackNeed ∗
              (ErrnoOwn ∗ m.HeapCore pa sa) ∗
              (ptsToUninit rb.x0 req ∗ unboundedOomBlock m.Block maxSingleReq rb.x0 req)) ∗ oomAllowed) ?_
        refine sepConj_mono_left oomAllowed ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        refine sepConj_mono_right _ ?_
        refine Entails.trans (sepConj_mono_right _ (unboundedOomBlock_to_base m.Block maxSingleReq rb.x0 req)) ?_
        exact Entails.trans (pure_sepConj_intro_left ⟨hne, rfl⟩ Entails.rfl)
          (Entails.trans
            (sepExists_intro (fun r => ⌜rb.x0 ≠ 0#64 ∧ Pure.freePhysRefund req = Pure.freePhysRefund r⌝ ∗
              ptsToUninit rb.x0 r ∗ m.Block rb.x0 r) req)
            (sepOr_intro_right _ _))
      · intro pc
        dsimp only [freeBudgetSpec]
        refine Entails.trans (by sep_perm :
            (⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb.sp m.freeStackNeed ∗ m.Heap (pa + Pure.freePhysRefund req) sa) ∗ oomAllowed ⊢
            ⌜pc = rb.x30⌝ ∗
              (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
                StackBelow rb.sp m.freeStackNeed ∗ m.Heap (pa + Pure.freePhysRefund req) sa) ∗ oomAllowed) ?_
        refine sepConj_mono_right _ ?_
        rw [sepExists_sepConj_left]
        refine sepExists_mono fun rb' => ?_
        refine Entails.trans (by sep_perm) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact unboundedOomHeap_pack_r m (pa + Pure.freePhysRefund req) sa hsa

@[simp] theorem mkMallocngUnitOomIfaceOf_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa')) :
    (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).Ctx = m.Ctx := by
  unfold mkMallocngUnitOomIfaceOf; rfl

@[simp] theorem mkMallocngUnitOomIfaceOf_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa')) :
    (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).Heap () = unboundedOomHeap m := by
  unfold mkMallocngUnitOomIfaceOf; rfl

@[simp] theorem mkMallocngUnitOomIfaceOf_heapCore {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa')) :
    (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).HeapCore () = unboundedOomHeapCore m := by
  unfold mkMallocngUnitOomIfaceOf; rfl

@[simp] theorem mkMallocngUnitOomIfaceOf_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa')) :
    (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).Block =
      unboundedOomBlock m.Block maxSingleReq := by
  unfold mkMallocngUnitOomIfaceOf; rfl

theorem mkMallocngUnitOomIfaceOf_block_bounds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa'))
    (ptr : BitVec 64) (req : Nat) :
    (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).Block ptr req ⊢
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        0 < req ∧
        req ≤ maxSingleReq ∧
        req < 2 ^ 63 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).Block ptr req :=
  (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).block_bounds ptr req

/-- Enter `(mkMallocngUnitOomIfaceOf m ...).HeapCore ()` from `oomAllowed ∗ m.HeapCore pa sa`
    for any `pa : Nat` (including `pa = 0`) and any positive `1 ≤ sa`. -/
theorem mkMallocngUnitOomIfaceOf_enter_heapCore {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa'))
    (pa sa : Nat) (hsa : 1 ≤ sa) :
    (oomAllowed ∗ m.HeapCore pa sa) ⊢
      (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).HeapCore () := by
  unfold mkMallocngUnitOomIfaceOf; dsimp only [unboundedOomHeapCore]
  refine sepConj_mono_right oomAllowed ?_
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left hsa Entails.rfl

/-- Enter `(mkMallocngUnitOomIfaceOf m ...).Heap ()` from `oomAllowed ∗ m.Heap pa sa`
    for any `pa : Nat` (including `pa = 0`) and any positive `1 ≤ sa`. -/
theorem mkMallocngUnitOomIfaceOf_enter_heap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa'))
    (pa sa : Nat) (hsa : 1 ≤ sa) :
    (oomAllowed ∗ m.Heap pa sa) ⊢
      (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).Heap () := by
  unfold mkMallocngUnitOomIfaceOf
  exact unboundedOomHeap_pack m pa sa hsa

/-- Preserve `HasBlockVaLimit` across `mkMallocngUnitOomIfaceOf ... .toMallocngIface`. -/
theorem mkMallocngUnitOomIfaceOf_hasBlockVaLimit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hMaxReq : maxSingleReq ≤ Pure.MAX_MALLOC_REQ)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ m.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ m.HeapCore pa' sa'))
    (_hva : HasBlockVaLimit m) :
    HasBlockVaLimit (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).toMallocngIface :=
  (mkMallocngUnitOomIfaceOf m hMaxReq hReplenish).toMallocngIface_hasBlockVaLimit

end

end VerifiedLibraries.Mallocng
