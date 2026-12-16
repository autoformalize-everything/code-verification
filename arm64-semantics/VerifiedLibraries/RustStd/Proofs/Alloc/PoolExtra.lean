/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates

/-!
# Extended Pool-Polymorphic Allocator Contracts (`VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra`)

Shared pool-polymorphic allocator capability bundles and zeroed-allocation contracts reused across
crate-monomorphized and `liballoc` templates:
1. `rustAllocZeroedPoolSpec`: pool-polymorphic non-OOM `__rust_alloc_zeroed(size, align)` contract
   matching `rustAllocPoolSpec` verbatim while returning `List.replicate req 0#8`;
2. `AllocOnlyPoolOps`: lightweight capability bundle providing only
   `__rust_no_alloc_shim_is_unstable_v2` and `__rust_alloc` (for `box_new_uninit`, `Vec::clone`,
   `String::clone`, `String::from(Cow<str>)`, and non-zeroed `try_allocate_in`), with turnkey
   projection `AllocOnlyPoolOps.ofRawVecPoolOps`;
3. `AllocZeroedPoolOps`: extends `AllocOnlyPoolOps` with `__rust_alloc_zeroed` (for zeroed
   `RawVecInner::try_allocate_in` and `<u8 as SpecFromElem>::from_elem`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pool-Polymorphic `__rust_alloc_zeroed` Contract -/

/-- Pool-polymorphic non-OOM `__rust_alloc_zeroed(size, align)` contract parameterized by an
    arbitrary input heap state `heapIn`, size-indexed output heap `heapOut`, block token `block`,
    and side-condition `canAlloc req align`. -/
@[expose] def rustAllocZeroedPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ 2 ^ 62 ∧
      align ≤ 16 ∧
      align ≤ req ∧
      canAlloc req align⌝ ∗
    heapIn
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate req 0#8) ∗
    block ptr req ∗
    heapOut req

#derive_abi_frames rustAllocZeroedPoolSpec

/-! ## 2. Lightweight Allocation-Only & Zeroed-Allocation Capability Bundles -/

/-- Minimal pool-polymorphic capability bundle for code atoms that only call
    `__rust_no_alloc_shim_is_unstable_v2` and `__rust_alloc` (no `__rust_realloc` required). -/
structure AllocOnlyPoolOps (B : Type) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  Heap : B → SepProp
  Block : BitVec 64 → Nat → SepProp
  allocStackNeed : Nat
  CanAlloc : B → Nat → Nat → Prop
  afterAlloc : B → Nat → B
  no_alloc_shim_ok :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ b : B,
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") Ctx
      (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block
        (CanAlloc b) allocStackNeed)

attribute [instance] AllocOnlyPoolOps.ctx_persistent

/-- Project a full `RawVecPoolOps` bundle onto `AllocOnlyPoolOps`. -/
@[expose] def AllocOnlyPoolOps.ofRawVecPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) : AllocOnlyPoolOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  Heap := ops.Heap
  Block := ops.Block
  allocStackNeed := ops.allocStackNeed
  CanAlloc := ops.CanAlloc
  afterAlloc := ops.afterAlloc
  no_alloc_shim_ok := ops.no_alloc_shim_ok
  rust_alloc_ok := ops.rust_alloc_ok

/-- Pool-polymorphic capability bundle providing `__rust_no_alloc_shim_is_unstable_v2`,
    `__rust_alloc`, and `__rust_alloc_zeroed`. -/
structure AllocZeroedPoolOps (B : Type) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    extends AllocOnlyPoolOps B onExit pl where
  allocZeroedStackNeed : Nat
  CanAllocZeroed : B → Nat → Nat → Prop
  afterAllocZeroed : B → Nat → B
  rust_alloc_zeroed_ok : ∀ b : B,
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed") Ctx
      (rustAllocZeroedPoolSpec (Heap b) (fun req => Heap (afterAllocZeroed b req)) Block
        (CanAllocZeroed b) allocZeroedStackNeed)

end VerifiedLibraries.RustStd

end
