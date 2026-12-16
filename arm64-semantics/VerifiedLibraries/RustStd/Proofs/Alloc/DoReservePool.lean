/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveV4

/-!
# Pool-Polymorphic `RawVecInner::{finish_grow, do_reserve_and_handle}` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool`)

Generalizes `FinishGrow` and `DoReserveGen` over arbitrary allocator pool states `B` (or unbundled
`(heapIn, heapOut, block, canAlloc/canRealloc)` triples), allowing callers backed by standard
`MallocngIface`, slab pools, or custom allocator interfaces to reuse the `libstd` `finish_grow`
(`180` B) and `do_reserve_and_handle` (`140` B) proofs without duplicating symbolic execution:
1. Pool-polymorphic `__rust_alloc` / `__rust_realloc` contracts (`rustAllocPoolSpec`,
   `rustReallocPoolSpec`) and bundled capability interface `RawVecPoolOps` + `RawVecPoolOps.ofMallocng`;
2. Register-level `BitfieldOp.UBFM` capacity-growth evaluation lemmas (`grow_cap_reg_gen`,
   `grow_cap_reg_gen_fresh`, `grow_cap_reg_u8`, `grow_cap_reg_u8_fresh`, `grow_one_cap_reg`,
   `grow_one_cap_reg_u8`, `grow_one_cap_reg_min4`) and `abiCallOk_mono_stack`;
3. Unbundled and bundled pool-polymorphic `AbiCallOk` theorems for `finish_grow` and general-layout
   `do_reserve_and_handle` (including unified `RustRawVecAt` contracts handling `oldCap = 0` and
   `1 ≤ oldCap` uniformly).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Pool-Polymorphic `__rust_alloc` / `__rust_realloc` Specs & `RawVecPoolOps` -/

/-- Pool-polymorphic non-OOM `__rust_alloc(size, align)` contract parameterized by an arbitrary
    input heap state `heapIn`, size-indexed output heap `heapOut`, block token `block`, and
    side-condition `canAlloc req align`. -/
@[expose] def rustAllocPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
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
    ptsToUninit ptr req ∗
    block ptr req ∗
    heapOut req

#derive_abi_frames rustAllocPoolSpec

/-- Pool-polymorphic non-OOM `__rust_realloc(oldPtr, oldReq, align, newReq)` growth contract
    (`oldReq ≤ newReq`), preserving initialized prefix `bs` (`bs.length ≤ oldReq`) and extending
    uninitialized spare bytes to `newReq - bs.length`. -/
@[expose] def rustReallocPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq : Nat) (canRealloc : Nat → Nat → Prop) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x2.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = oldPtr ∧
      rb.x1.toNat = oldReq ∧
      oldPtr ≠ 0#64 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      bs.length ≤ oldReq ∧
      1 ≤ oldReq ∧
      oldReq ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      canRealloc newReq align⌝ ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heapIn
  post := fun rb rb' =>
    let newReq := rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heapOut newReq

#derive_abi_frames rustReallocPoolSpec

/-- Pool-polymorphic allocator capability bundle parameterized by an arbitrary pool state type `B`
    (e.g. `Nat × Nat` for `MallocngIface`, or a slab-pool budget struct). -/
structure RawVecPoolOps (B : Type) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  Heap : B → SepProp
  Block : BitVec 64 → Nat → SepProp
  allocStackNeed : Nat
  reallocStackNeed : Nat
  CanAlloc : B → Nat → Nat → Prop
  afterAlloc : B → Nat → B
  CanRealloc : B → Nat → Nat → Nat → Prop
  afterRealloc : B → Nat → Nat → B
  no_alloc_shim_ok :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ b : B,
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") Ctx
      (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block
        (CanAlloc b) allocStackNeed)
  rust_realloc_ok : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : B),
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") Ctx
      (rustReallocPoolSpec (Heap b) (fun newReq => Heap (afterRealloc b oldReq newReq)) Block
        oldPtr bs oldReq (CanRealloc b oldReq) reallocStackNeed)

attribute [instance] RawVecPoolOps.ctx_persistent

/-- Unified post-growth budget state (`afterRealloc` if `0 < oldCap`, else `afterAlloc`). -/
@[expose] def RawVecPoolOps.afterGrow {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (elemSize oldCap newCap : Nat) : B :=
  if 0 < oldCap then ops.afterRealloc b (elemSize * oldCap) (elemSize * newCap)
  else ops.afterAlloc b (elemSize * newCap)

/-- Unified growth budget precondition (`CanRealloc` if `0 < oldCap`, else `CanAlloc`). -/
@[expose] def RawVecPoolOps.CanGrow {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (elemAlign elemSize oldCap newCap : Nat) : Prop :=
  if 0 < oldCap then ops.CanRealloc b (elemSize * oldCap) (elemSize * newCap) elemAlign
  else ops.CanAlloc b (elemSize * newCap) elemAlign

/-- Turnkey instantiation of `RawVecPoolOps (Nat × Nat)` from `MallocngIface` + crate shim
    contracts for `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc`, and `__rust_realloc`. -/
@[expose] def RawVecPoolOps.ofMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (allocStackNeed reallocStackNeed : Nat)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : ∀ physAvail slotsAvail : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    RawVecPoolOps (Nat × Nat) onExit pl where
  Ctx := ctx
  Heap := fun b => m.Heap b.1 b.2
  Block := m.Block
  allocStackNeed := allocStackNeed
  reallocStackNeed := reallocStackNeed
  CanAlloc := fun b req _align =>
    req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.mallocPhysCost req ≤ b.1 ∧
    Mallocng.Pure.mallocSlotsCost req ≤ b.2
  afterAlloc := fun b req =>
    (b.1 - Mallocng.Pure.mallocPhysCost req, b.2 - Mallocng.Pure.mallocSlotsCost req)
  CanRealloc := fun b _oldReq newReq _align =>
    newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.reallocPhysCost newReq ≤ b.1 ∧
    Mallocng.Pure.reallocSlotsCost newReq ≤ b.2
  afterRealloc := fun b oldReq newReq =>
    (b.1 - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq,
     b.2 - Mallocng.Pure.reallocSlotsCost newReq)
  no_alloc_shim_ok := hshim
  rust_alloc_ok := fun b => by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [rustAllocPoolSpec]
    have hcall := halloc b.1 b.2 rb allocStackNeed hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [rdlAllocSpec]
      refine Entails.trans
        (by sep_perm :
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗
            ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ rb.x1.toNat ≤ 16 ∧
              rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ b.1 ∧
              Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ b.2⌝ ∗ m.Heap b.1 b.2 ⊢
          ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ rb.x1.toNat ≤ 16 ∧
            rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ b.1 ∧
            Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ b.2⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗ m.Heap b.1 b.2)) ?_
      refine pure_sepConj_elim_left fun ⟨h1, _, ha16, hareq, hmax, hp, hs⟩ => ?_
      have hp' : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ b.1 ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ b.2 := ⟨h1, hmax, ha16, hareq, hp, hs⟩
      sep_frame
    · intro _; dsimp only [rdlAllocSpec]; exact Entails.rfl
  rust_realloc_ok := fun oldPtr bs oldReq b => by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [rustReallocPoolSpec]
    have hcall := hrealloc oldPtr bs oldReq b.1 b.2 rb reallocStackNeed hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [rdlReallocGrowSpec]
      refine Entails.trans
        (by sep_perm :
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp reallocStackNeed ∗
            ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
              rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
              bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
              rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ b.1 ∧
              Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ b.2⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block oldPtr oldReq ∗ m.Heap b.1 b.2 ⊢
          ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
            rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
            bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
            rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ b.1 ∧
            Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ b.2⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp reallocStackNeed ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block oldPtr oldReq ∗ m.Heap b.1 b.2)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, _, hne, ha16, hanew, hbs, _, hold, _, hmax, hp, hs⟩ => ?_
      have hp' : rb.x0 = oldPtr ∧ oldPtr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ b.1 ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ b.2 :=
        ⟨hx0, hne, ha16, hanew, hbs, hold, by omega, hmax, hp, hs⟩
      sep_frame
    · intro _; dsimp only [rdlReallocGrowSpec]; exact Entails.rfl

/-- Turnkey `B = Unit` instantiation of `RawVecPoolOps Unit` from any budget-invariant
    `MallocngIface onExit pl` (such as `mkMallocngIfaceUnboundedOom`, where
    `m.Heap pa sa ⊢ m.Heap pa' sa'`), eliminating all per-op and live-block budget obligations. -/
@[expose] def RawVecPoolOps.ofMallocngRebudget {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hRebudget : ∀ pa sa pa' sa', m.Heap pa sa ⊢ m.Heap pa' sa')
    (allocStackNeed reallocStackNeed : Nat)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : ∀ physAvail slotsAvail : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    RawVecPoolOps Unit onExit pl where
  Ctx := ctx
  Heap := fun _ => m.Heap 0 0
  Block := m.Block
  allocStackNeed := allocStackNeed
  reallocStackNeed := reallocStackNeed
  CanAlloc := fun _ req _align => req ≤ Mallocng.Pure.MAX_MALLOC_REQ
  afterAlloc := fun _ _ => ()
  CanRealloc := fun _ _oldReq newReq _align => newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ
  afterRealloc := fun _ _ _ => ()
  no_alloc_shim_ok := hshim
  rust_alloc_ok := fun _ => by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [rustAllocPoolSpec]
    let pa := Mallocng.Pure.mallocPhysCost rb.x0.toNat
    let sa := Mallocng.Pure.mallocSlotsCost rb.x0.toNat
    have hcall := halloc pa sa rb allocStackNeed hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [rdlAllocSpec]
      refine Entails.trans (by sep_perm :
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗
            ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ rb.x1.toNat ≤ 16 ∧
              rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗ m.Heap 0 0 ⊢
          ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ rb.x1.toNat ≤ 16 ∧
            rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗ m.Heap 0 0)) ?_
      refine pure_sepConj_elim_left fun ⟨h1, _, ha16, hareq, hmax⟩ => ?_
      have hp' : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ pa ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ sa :=
        ⟨h1, hmax, ha16, hareq, Nat.le_refl _, Nat.le_refl _⟩
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (hRebudget 0 0 pa sa)))) ?_
      sep_frame
    · intro _
      dsimp only [rdlAllocSpec]
      refine sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (hRebudget _ _ 0 0)))))))
  rust_realloc_ok := fun oldPtr bs oldReq _ => by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [rustReallocPoolSpec]
    let pa := Mallocng.Pure.reallocPhysCost rb.x3.toNat
    let sa := Mallocng.Pure.reallocSlotsCost rb.x3.toNat
    have hcall := hrealloc oldPtr bs oldReq pa sa rb reallocStackNeed hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [rdlReallocGrowSpec]
      refine Entails.trans (by sep_perm :
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp reallocStackNeed ∗
            ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
              rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
              bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
              rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block oldPtr oldReq ∗ m.Heap 0 0 ⊢
          ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
            rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
            bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
            rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp reallocStackNeed ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block oldPtr oldReq ∗ m.Heap 0 0)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, _, hne, ha16, hanew, hbs, _, hold, _, hmax⟩ => ?_
      have hp' : rb.x0 = oldPtr ∧ oldPtr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ pa ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ sa :=
        ⟨hx0, hne, ha16, hanew, hbs, hold, by omega, hmax, Nat.le_refl _, Nat.le_refl _⟩
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (hRebudget 0 0 pa sa))))))) ?_
      sep_frame
    · intro _
      dsimp only [rdlReallocGrowSpec]
      refine sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (hRebudget _ _ 0 0))))))))

/-! ## 2. Register-Level `UBFM` Capacity Evaluators & Stack-Monotonicity Helper -/

theorem abiCallOk_mono_stack {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {s₂ : Nat} (hle : spec.stackNeed ≤ s₂)
    (h : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { spec with stackNeed := s₂ } :=
  AbiCallOk.conseq hle (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h

theorem grow_cap_reg_gen {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz_lt : elemSize < 2 ^ 64)
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64)
    (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hbf : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  dsimp only []
  rw [Pure.minCap_bv_eq hsz_lt, hbf]
  exact Pure.grow_cap_eval_gen (elemSize := elemSize) (oldCap := oldCap) (x1 := x1) (x2 := x2)
    hsum_lt hdbl_lt

theorem grow_cap_reg_gen_fresh {elemSize : Nat} {x1 x2 : BitVec 64}
    (hsz_lt : elemSize < 2 ^ 64) (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)) := by
  have h := grow_cap_reg_gen (elemSize := elemSize) (oldCap := 0) (x1 := x1) (x2 := x2)
    hsz_lt hsum_lt (by decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.zero_shiftLeft] using h

theorem grow_cap_reg_u8 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64) (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  change (let m1 := if decide ((BitVec.ofNat 64 oldCap <<< 1) < x2 + x1) = true then x2 + x1
            else BitVec.ofNat 64 oldCap <<< 1
          if decide (8#64 < m1) = true then m1 else 8#64) = _
  exact Pure.grow_cap_eval_u8 hsum_lt hdbl_lt

theorem grow_cap_reg_u8_fresh {x1 x2 : BitVec 64}
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)) := by
  have h := grow_cap_reg_u8 (oldCap := 0) (x1 := x1) (x2 := x2) hsum_lt (by decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.zero_shiftLeft] using h

theorem grow_one_cap_reg {minCap oldCap : Nat}
    (hmin_lt : minCap < 2 ^ 32) (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (BitVec.ofNat 64 minCap < dbl) = true then dbl
     else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 minCap))) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap minCap oldCap) := by
  have hze : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 minCap)) =
      BitVec.ofNat 64 minCap := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : minCap < 2 ^ 64), Nat.mod_eq_of_lt hmin_lt,
      Nat.mod_eq_of_lt (by omega : minCap < 2 ^ 64)]
  have hbf : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  dsimp only []
  rw [hbf, hze]
  exact Pure.grow_one_cap_eval (by omega) hdbl_lt

theorem grow_one_cap_reg_u8 {oldCap : Nat} (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (8#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap 8 oldCap) :=
  grow_one_cap_reg (minCap := 8) (by decide) hdbl_lt

theorem grow_one_cap_reg_min4 {oldCap : Nat} (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap 4 oldCap) :=
  grow_one_cap_reg (minCap := 4) (by decide) hdbl_lt

/-! ## 3. Pool-Polymorphic `RawVecInner::finish_grow` (`180` B `libstd` Atom) -/

/-- Pool-polymorphic fresh-allocation (`old_cap = 0`) contract for `libstd`'s `finish_grow`
    (`rb.x0 = outPtr`, `rb.x1 = 0#64`, `rb.x3 = new_cap`, `rb.x4 = align`, `rb.x5 = elem_size`). -/
@[expose] def finishGrowFreshPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (outPtr : BitVec 64) (allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      canAlloc newReq align⌝ ∗
    ptsToUninit outPtr 24 ∗
    heapIn
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗
    block newPtr newReq ∗
    heapOut newReq

#derive_abi_frames finishGrowFreshPoolSpec

/-- Pool-polymorphic reallocation growth (`old_cap > 0`) contract for `libstd`'s `finish_grow`
    (`rb.x0 = outPtr`, `rb.x1 ≠ 0#64`, `rb.x2 = oldPtr`, `rb.x3 = new_cap`, `rb.x4 = align`,
    `rb.x5 = elem_size`), with `heapOut oldReq newReq` and `canRealloc oldReq newReq align`. -/
@[expose] def finishGrowReallocPoolSpec (heapIn : SepProp) (heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canRealloc : Nat → Nat → Nat → Prop)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      1 ≤ oldReq ∧
      oldReq ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      canRealloc oldReq newReq align⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heapIn
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heapOut oldReq newReq

#derive_abi_frames finishGrowReallocPoolSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocPoolSpec_frameX16 rustAllocPoolSpec_frameX30
  rustReallocPoolSpec_frameX16 rustReallocPoolSpec_frameX30
  finishGrowFreshPoolSpec_frameX16 finishGrowFreshPoolSpec_frameX30
  finishGrowReallocPoolSpec_frameX16 finishGrowReallocPoolSpec_frameX30

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.pure_left hk)

private theorem ptsToUninit_split_24_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_split p 8 16 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 8 (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h16]

private theorem reclaim_out24 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split_24_8_8_8 p]
  have h1 : ptsToU64 p .full a ⊢ |==> ptsToUninit p 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 a)
  have h2 : ptsToU64 (p + 8#64) .full b ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 b)
  have h3 : ptsToU64 (p + 16#64) .full c ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 c)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact bupd_sepConj _ _

private def evalPureOps (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) :
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) →
      List ProofLib.V4.Val → List ProofLib.V4.Val
  | [], env => env
  | (pop, args) :: rest, env =>
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env)

private theorem evalPureOps_nil (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls [] env = env := rfl

private theorem evalPureOps_step (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64)
    (pop : ProofLib.V4.CorePureOp) (args : List ProofLib.V4.VarId)
    (rest : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls ((pop, args) :: rest) env =
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env) := rfl

private def splitPureOps : List ProofLib.V4.Op →
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) × List ProofLib.V4.Op
  | .pure pop args :: rest =>
      match splitPureOps rest with
      | (ps, tl) => ((pop, args) :: ps, tl)
  | ops => ([], ops)

private theorem wpOps_skipPure {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List ProofLib.V4.Op}
    {pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : ∀ env', env' = evalPureOps envCtx.symAddr ab cfg.tlsBase pures env →
      P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing pures env with
  | nil =>
      simp only [splitPureOps, Prod.mk.injEq] at hSplit
      rcases hSplit with ⟨rfl, rfl⟩
      exact hCont env rfl
  | cons op tl ih =>
      cases op with
      | pure pop args =>
          simp only [splitPureOps] at hSplit
          rcases hTl : splitPureOps tl with ⟨ps', rest'⟩
          rw [hTl] at hSplit
          injection hSplit with hp hr
          subst hp; subst hr
          exact ProofLib.V4.Tactics.wpOps_pure_erased_step ProofLib.Arm64.V4.arm64V4Arch
            envCtx cfg ab onExit (ih hTl (fun env' h => hCont env' h))
      | _ =>
          simp only [splitPureOps, Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          exact hCont env rfl

private theorem wpBlockTerm_step_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (fn : ProofLib.V4.V4Fn) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post tailPost : List ProofLib.V4.Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (bid : ProofLib.V4.BlockId) (blk : ProofLib.V4.V4Block) (args : List ProofLib.V4.Val)
    (hBlk : fn.blocks[bid]? = some blk) (P : SepProp)
    (hCont : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env => ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid
        (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env)) :
    P ⊢ ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hBlk hCont

private theorem wpOps_cons_load_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr dq bs) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
        (ProofLib.V4.Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.load w addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := dq) (bs := bs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs) ∗ F ⊢
      ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleImmut dq addr bs
  rw [← memStateSingleImmut_interp_eq dq addr bs]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl hNoWrap (memStateSingleImmut_wellSized dq addr bs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal w ⟨0, 0, w.bytes⟩ = ProofLib.V4.Val.decodeLE w bs := by
    simp only [st, ProofLib.V4.Shallow.MemState.loadVal, ProofLib.V4.Shallow.MemState.readSlice,
      memStateSingleImmut, memStateOfEntries, List.getElem?_cons_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hLen)]
  rw [hVal]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

private theorem wpOps_cons_store_full_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := .full) (bs := oldBs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr .full oldBs) ∗ F ⊢
      ⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr .full oldBs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleMut addr oldBs
  rw [← memStateSingleMut_interp_eq addr oldBs]
  refine wpOps_cons_store_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl rfl hNoWrap (memStateSingleMut_wellSized addr oldBs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  have hNew : ProofLib.V4.Shallow.interp (L := ProofLib.Arm64.V4.arm64V4Arch.logic)
      (st.storeVal w ⟨0, 0, w.bytes⟩ (ProofLib.V4.envGet env valVar)) =
      ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar)) := by
    change (ptsTo addr .full (List.take 0 oldBs ++
      ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar) ++
      List.drop (0 + w.bytes) oldBs) ∗ emp) = _
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (Nat.le_of_eq hLen), List.append_nil, sepConj_emp]
  rw [hNew]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

private theorem wpOps_cons_store_uninit_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp) (addr : BitVec 64) {n : Nat}
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k)
    (hn : n = w.bytes := by rfl) :
    (ptsToUninit addr n ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  subst hn
  exact ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem wpOps_cons_call_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp)
    (spec : ProofLib.V4.V4CallSpec SepProp) (F : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hCont : ∀ retVals : List ProofLib.V4.Val,
      (F ∗ spec.post (ProofLib.V4.envGetList env argVars) retVals) ⊢
        ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
          (retVals.reverse ++ env) k) :
    (spec.pre (ProofLib.V4.envGetList env argVars) ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule ProofLib.Arm64.V4.arm64V4Arch envCtx cfg ab onExit
    hCall (Entails.refl _) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hCont retVals))

private theorem wpOps_cons_umulh_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (a b : ProofLib.V4.VarId) (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (P : SepProp) (va vb : BitVec 64)
    (hIns : ProofLib.V4.envGetList env [a, b] = [.int .w64 va, .int .w64 vb])
    (hRest : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (BitVec.truncate 64 ((va.zeroExtend 128 * vb.zeroExtend 128) >>> 64)) :: env) k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
      (ProofLib.V4.Op.isaRaw 10 [a, b] :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_cons_umulh_erased hIns hRest

private theorem fg3stdPool_block9_wp
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    (outPtr newReqBv newPtr : BitVec 64) (R : SepProp)
    (hPost : (ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full newReqBv ∗ R) ⊢ post [.int .w64 newPtr]) :
    (ptsToUninit outPtr 24 ∗ R) ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        AllocV4.fg3stdPool_l2 ab post tailPost onExit 9
        [.int .w64 newPtr, .int .w64 outPtr, .int .w64 newReqBv] := by
  open ProofLib.V4 ProofLib.Arm64.V4 in
  rw [ptsToUninit_split_24_8_8_8 outPtr]
  -- Block 9: store newPtr at outPtr + 8, br 10 [outPtr, 0, newReqBv, newPtr]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env9 hEnv9 => ?_
  refine Entails.trans
    (by sep_perm : _ ⊢ ptsToUninit (outPtr + 8#64) 8 ∗
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 16#64) 8 ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 5 _ _ _ _ (outPtr + 8#64)
    (by subst hEnv9; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
      List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
  have hsv9 : Val.encodeLE .w64 (envGet env9 5) = leBytes64 newPtr := by
    subst hEnv9; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
      List.reverse, List.reverseAux, List.getD, Val.encodeLE]
  rw [hsv9]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  have hbr10 : envGetList env9 [5, 2, 4, 3] =
      [.int .w64 newPtr, .int .w64 0#64, .int .w64 outPtr, .int .w64 newReqBv] := by
    subst hEnv9
    simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet,
      List.reverse, List.reverseAux, List.getD]
  rw [hbr10]
  -- Block 10: br 11 [newPtr, 0, newReqBv, 16, outPtr]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
  refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env10 hEnv10 => ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  have hbr11 : envGetList env10 [6, 5, 0, 2, 4] =
      [.int .w64 newPtr, .int .w64 0#64, .int .w64 newReqBv, .int .w64 16#64, .int .w64 outPtr] := by
    subst hEnv10
    simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet,
      List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
  rw [hbr11]
  -- Block 11: store newReqBv at outPtr + 16, store 0 at outPtr, ret [newPtr]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env11 hEnv11 => ?_
  refine Entails.trans
    (by sep_perm : _ ⊢ ptsToUninit (outPtr + 16#64) 8 ∗
      (ptsToUninit outPtr 8 ∗ ptsTo (outPtr + 8#64) .full (leBytes64 newPtr) ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 3 _ _ _ _ (outPtr + 16#64)
    (by subst hEnv11; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
      List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
  have hsv11a : Val.encodeLE .w64 (envGet env11 3) = leBytes64 newReqBv := by
    subst hEnv11; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
      List.reverse, List.reverseAux, List.getD, Val.encodeLE]
  rw [hsv11a]
  refine Entails.trans
    (by sep_perm : _ ⊢ ptsToUninit outPtr 8 ∗
      (ptsTo (outPtr + 8#64) .full (leBytes64 newPtr) ∗
        ptsTo (outPtr + 16#64) .full (leBytes64 newReqBv) ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 1 4 _ _ _ _ outPtr
    (by subst hEnv11; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
      List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
  have hsv11b : Val.encodeLE .w64 (envGet env11 4) = leBytes64 0#64 := by
    subst hEnv11; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
      List.reverse, List.reverseAux, List.getD, Val.encodeLE]
  rw [hsv11b]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  have hret : envGetList env11 [5] = [.int .w64 newPtr] := by
    subst hEnv11; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList,
      envGet, List.reverse, List.reverseAux, List.getD]
  rw [hret]
  refine Entails.trans ?_ hPost
  have hpt0 : ptsTo outPtr .full (leBytes64 0#64) = ptsToU64 outPtr .full 0#64 := rfl
  have hpt1 : ptsTo (outPtr + 8#64) .full (leBytes64 newPtr) = ptsToU64 (outPtr + 8#64) .full newPtr := rfl
  have hpt2 : ptsTo (outPtr + 16#64) .full (leBytes64 newReqBv) =
      ptsToU64 (outPtr + 16#64) .full newReqBv := rfl
  rw [hpt0, hpt1, hpt2]
  sep_perm

private theorem eval_fg3std_block1_env (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64)
    (x0 x1 x2 x3 x4 x5 : BitVec 64) :
    evalPureOps symAddr ab tls
      [(ProofLib.V4.CorePureOp.bin .mul .w64, [4, 6]),
       (ProofLib.V4.CorePureOp.const .w64 0x8000000000000000#64, []),
       (ProofLib.V4.CorePureOp.const .w64 0#64, []),
       (ProofLib.V4.CorePureOp.bin .or .w64, [0, 8]),
       (ProofLib.V4.CorePureOp.bin .sub .w64, [2, 9]),
       (ProofLib.V4.CorePureOp.cmp .ugt .w64, [4, 0])]
      [ProofLib.V4.Val.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 x4, .int .w64 x5, .int .w64 1#64, .int .w64 0#64,
       .int .w64 8#64, .int .w64 x0].reverse =
    [.bool ((0x8000000000000000#64 - x4).ult (x5 * x3)),
     .int .w64 (0x8000000000000000#64 - x4),
     .int .w64 (0#64 ||| x4), .int .w64 0#64, .int .w64 0x8000000000000000#64,
     .int .w64 (x5 * x3),
     .int .w64 x0, .int .w64 8#64, .int .w64 0#64, .int .w64 1#64,
     .int .w64 x5, .int .w64 x4, .int .w64 x3, .int .w64 x2,
     .int .w64 x1, .int .w64 x0] := by
  open ProofLib.V4 ProofLib.Arm64.V4 in
  have hrev : [Val.int W.w64 x0, Val.int W.w64 x1, Val.int W.w64 x2, Val.int W.w64 x3,
      Val.int W.w64 x4, Val.int W.w64 x5, Val.int W.w64 1#64, Val.int W.w64 0#64,
      Val.int W.w64 8#64, Val.int W.w64 x0].reverse =
    [Val.int W.w64 x0, Val.int W.w64 8#64, Val.int W.w64 0#64, Val.int W.w64 1#64,
      Val.int W.w64 x5, Val.int W.w64 x4, Val.int W.w64 x3, Val.int W.w64 x2,
      Val.int W.w64 x1, Val.int W.w64 x0] := rfl
  rw [hrev]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte]
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]; simp only [evalCorePureOp]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte]
  rw [evalPureOps_step]
  simp only [evalCorePureOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte]
  rw [evalPureOps_nil]

private theorem envGet_zero_bool_asBool (b : Bool) (xs : List ProofLib.V4.Val) :
    (ProofLib.V4.envGet (.bool b :: xs) 0).asBool = b := rfl

private theorem fg3std_block1_args (b : Bool) (s c0 c1 m x0 x1 x2 x3 x4 x5 : BitVec 64) :
    ProofLib.V4.envGetList
      [.bool b, .int .w64 s, .int .w64 (0#64 ||| x4), .int .w64 c0, .int .w64 c1, .int .w64 m,
       .int .w64 x0, .int .w64 8#64, .int .w64 0#64, .int .w64 1#64,
       .int .w64 x5, .int .w64 x4, .int .w64 x3, .int .w64 x2,
       .int .w64 x1, .int .w64 x0]
      [14, 13, 10, 6, 5, 2] =
    [.int .w64 x1, .int .w64 x2, .int .w64 x5, .int .w64 x0, .int .w64 m, .int .w64 x4] := by
  simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, BitVec.zero_or]

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::finish_grow` (`180` B) on fresh
    allocations (`old_cap = 0`). -/
theorem finish_grow_fresh_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (outPtr : BitVec 64) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx (finishGrowFreshPoolSpec heapIn heapOut block canAlloc outPtr allocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let shimV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args => match args with | [] => emp | _ => ⌜False⌝
      post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝ }
  let allocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [v0, v1] =>
          match v0, v1 with
          | .int .w64 reqBv, .int .w64 alignBv =>
            ⌜1 ≤ reqBv.toNat ∧ reqBv.toNat ≤ 2 ^ 62 ∧ alignBv.toNat ≤ 16 ∧
              alignBv.toNat ≤ reqBv.toNat ∧ canAlloc reqBv.toNat alignBv.toNat⌝ ∗ heapIn
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 reqBv, .int .w64 _], .int .w64 ptr =>
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ heapOut reqBv.toNat
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 1 ∧ ccId = ccId_gpr 0 0 ∧ spec = shimV4) ∨
        (sym = 2 ∧ ccId = ccId_gpr 2 1 ∧ spec = allocV4)
      callsInd := fun _ _ _ => False }
  have hShimFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) shimV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 0)
      (callConvToCallSig?_cc0_0 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hAllocFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 allocStackNeed .sysv) allocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := allocStackNeed)
      (callConvToCallSig?_cc2_1 allocStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hLower := fg3stdPool_lower_fresh_l2 (envCtx := envCtx) allocStackNeed hcode hven_shim hven_alloc
    (fun _ h => by rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> contradiction)
    (fun spec h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨h2, _⟩
      · exact hShimFn
      · contradiction)
    (fun spec h => by
      rcases h with ⟨h1, _⟩ | ⟨_, _, rfl⟩
      · contradiction
      · exact hAllocFn)
  intro rb cap hsp hcap
  let newReq := rb.x5.toNat * rb.x3.toNat
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 newPtr =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
        ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut newReq
      | _ => ⌜False⌝
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [finishGrowFreshPoolSpec, allocaRes, wpFnTerm]
    change (_ ∗ emp) ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fg3stdPool_l2 ab
      _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
        .int .w64 rb.x4, .int .w64 rb.x5]
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hout_bnd, hx1, hnew1, hnew62, hal16, hal_le, hcan⟩ => ?_
    have hprod_lt64 : newReq < 2 ^ 64 := by dsimp only [newReq]; omega
    have humulh := Pure.umulh_eq_zero_of_lt64 hprod_lt64
    have hmul_eq := Pure.mul_eq_ofNat_of_lt64 hprod_lt64
    have hmul_toNat := Pure.mul_toNat_of_lt64 hprod_lt64
    -- Block 0: umulh x5 x3 == 0 → br 1
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
    refine wpOps_cons_umulh_erased _ _ _ _ 0 2 _ _ _ _ rb.x5 rb.x3
      (by simp [envGetList, envGet, List.reverse, List.reverseAux, List.getD]) ?_
    rw [humulh]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have h0cond : (envGet env0 0).asBool = false := by
      subst hEnv0
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
        Val.asInt, Val.asBool, envGet, List.reverse, List.reverseAux, List.getD]
    have h0args : envGetList env0 [13, 12, 11, 10, 9, 8, 1, 4, 3, 5] =
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
         .int .w64 rb.x4, .int .w64 rb.x5, .int .w64 1#64, .int .w64 0#64,
         .int .w64 8#64, .int .w64 rb.x0] := by
      subst hEnv0
      simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
        ↓reduceDIte, BitVec.zero_or]
    simp only [h0cond, Bool.false_eq_true, ↓reduceIte, h0args]
    -- Block 1: mul x5 x3, isize_max - align < mul is false → br 2
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1 hEnv1 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hisize_false : ((0x8000000000000000#64 - rb.x4).ult (rb.x5 * rb.x3)) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub]
      have hconst : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := rfl
      rw [hconst, hmul_toNat]; omega
    rw [hEnv1, eval_fg3std_block1_env, envGet_zero_bool_asBool, hisize_false]
    simp only [Bool.false_eq_true, ↓reduceIte, fg3std_block1_args]
    -- Block 2: x1 == 0 → br 5
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env2 hEnv2 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have h2cond : (envGet env2 0).asBool = true := by
      subst hEnv2
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
        Val.asInt, Val.asBool, envGet, List.reverse, List.reverseAux, List.getD, hx1]
    have h2args : envGetList env2 [4, 3, 2] =
        [.int .w64 rb.x0, .int .w64 (rb.x5 * rb.x3), .int .w64 rb.x4] := by
      subst hEnv2
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
    simp only [h2cond, ↓reduceIte, h2args]
    -- Block 5: (x5 * x3) == 0 is false → br 6
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env5 hEnv5 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hmul_ne0 : (rb.x5 * rb.x3 == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun h0 => ?_
      have hz : (rb.x5 * rb.x3).toNat = 0 := by rw [h0]; rfl
      rw [hmul_toNat] at hz; omega
    have h5cond : (envGet env5 0).asBool = false := by
      subst hEnv5
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
        Val.asInt, Val.asBool, envGet, List.reverse, List.reverseAux, List.getD, hmul_ne0]
    have h5args : envGetList env5 [4, 3, 2] =
        [.int .w64 rb.x0, .int .w64 (rb.x5 * rb.x3), .int .w64 rb.x4] := by
      subst hEnv5
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
    simp only [h5cond, Bool.false_eq_true, ↓reduceIte, h5args]
    -- Block 6: call shim, call alloc, condBr to 9
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine wpOps_cons_call_erased _ _ _ _ 1 (ccId_gpr 0 0) [] _ _ _ shimV4 _
      (Or.inl ⟨rfl, rfl, rfl⟩) fun shimRets => ?_
    rcases shimRets with _ | _
    · dsimp only [shimV4]
      refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
      refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env6 hEnv6 => ?_
      have hallocArgs : envGetList env6 [2, 0] = [.int .w64 (rb.x5 * rb.x3), .int .w64 rb.x4] := by
        subst hEnv6
        simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
      refine Entails.trans (Q := allocV4.pre (envGetList env6 [2, 0]) ∗ ptsToUninit outPtr 24)
        (by
          rw [hallocArgs]; dsimp only [allocV4]
          refine Entails.trans (by sep_perm : _ ⊢ heapIn ∗ ptsToUninit outPtr 24) ?_
          refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl)
          rw [hmul_toNat]; exact ⟨hnew1, hnew62, hal16, hal_le, hcan⟩) ?_
      refine wpOps_cons_call_erased _ _ _ _ 2 (ccId_gpr 2 1) [2, 0] _ env6 _ allocV4 _
        (Or.inr ⟨rfl, rfl, rfl⟩) fun allocRets => ?_
      rw [hallocArgs]
      rcases allocRets with _ | ⟨ar0, _ | _⟩
      · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      · cases ar0 with
        | int arw newPtr => cases arw with
          | w64 =>
            dsimp only [allocV4]
            rw [hmul_toNat]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
              ptsToUninit outPtr 24 ∗
              (ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut newReq)) ?_
            refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ => ?_
            refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env6b hEnv6b => ?_
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
            subst hEnv6b; subst hEnv6
            have hptr_ne0 : (newPtr != 0#64) = true := bne_iff_ne.mpr hptr_nz
            simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
              argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
              List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
              ↓reduceDIte, BitVec.zero_or, hptr_ne0, ↓reduceIte, hx0, hmul_eq]
            refine fg3stdPool_block9_wp outPtr (BitVec.ofNat 64 newReq) newPtr _ ?_
            dsimp only [postV4]
            refine Entails.trans ?_ (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
            refine pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ Entails.rfl
          | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · dsimp only [shimV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  · intro pc'
    dsimp only [finishGrowFreshPoolSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::finish_grow` (`180` B) on existing
    allocations (`old_cap > 0`). -/
theorem finish_grow_realloc_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx (finishGrowReallocPoolSpec heapIn heapOut block canRealloc outPtr oldPtr bs
        reallocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  intro rb cap hsp hcap
  let oldReq := rb.x5.toNat * rb.x1.toNat
  let newReq := rb.x5.toNat * rb.x3.toNat
  let reallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3] =>
          match v0, v1, v2, v3 with
          | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3 =>
            ⌜x0 = oldPtr ∧ x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
              x2.toNat ≤ 16 ∧ x2.toNat ≤ x3.toNat ∧ bs.length ≤ oldReq ∧
              1 ≤ oldReq ∧ oldReq ≤ x3.toNat ∧ x3.toNat ≤ 2 ^ 62 ∧
              canRealloc oldReq x3.toNat x2.toNat⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            block oldPtr oldReq ∗ heapIn
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 x3], .int .w64 newPtr =>
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + x3.toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + x3.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (x3.toNat - bs.length) ∗
            block newPtr x3.toNat ∗ heapOut oldReq x3.toNat
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 4 1 ∧ spec = reallocV4
      callsInd := fun _ _ _ => False }
  have hReallocFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 4 1 reallocStackNeed .sysv) reallocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := reallocStackNeed)
      (callConvToCallSig?_cc4_1 reallocStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hrealloc oldReq)
  have hLower := fg3stdPool_lower_realloc_l2 (envCtx := envCtx) reallocStackNeed hcode hven_realloc
    (fun spec ⟨_, _, hspec⟩ => hspec ▸ hReallocFn)
    (fun _ ⟨h0, _⟩ => by contradiction)
    (fun _ ⟨h0, _⟩ => by contradiction)
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 newPtr =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
        ptsTo newPtr .full bs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        block newPtr newReq ∗ heapOut oldReq newReq
      | _ => ⌜False⌝
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [finishGrowReallocPoolSpec, allocaRes, wpFnTerm]
    change (_ ∗ emp) ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fg3stdPool_l2 ab
      _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
        .int .w64 rb.x4, .int .w64 rb.x5]
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hout_bnd, hx1_nz, hx2, hold_nz, hbs_le, hold1,
      hold_le, hnew62, hal16, hal_le, hcan⟩ => ?_
    have hnew_lt64 : newReq < 2 ^ 64 := by dsimp only [newReq]; omega
    have hold_lt64 : oldReq < 2 ^ 64 := by dsimp only [oldReq]; omega
    have humulh := Pure.umulh_eq_zero_of_lt64 hnew_lt64
    have hmul_new_eq := Pure.mul_eq_ofNat_of_lt64 hnew_lt64
    have hmul_new_toNat := Pure.mul_toNat_of_lt64 hnew_lt64
    have hmul_old_toNat := Pure.mul_toNat_of_lt64 hold_lt64
    -- Block 0: umulh x5 x3 == 0 → br 1
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
    refine wpOps_cons_umulh_erased _ _ _ _ 0 2 _ _ _ _ rb.x5 rb.x3
      (by simp [envGetList, envGet, List.reverse, List.reverseAux, List.getD]) ?_
    rw [humulh]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have h0cond : (envGet env0 0).asBool = false := by
      subst hEnv0
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
        Val.asInt, Val.asBool, envGet, List.reverse, List.reverseAux, List.getD]
    have h0args : envGetList env0 [13, 12, 11, 10, 9, 8, 1, 4, 3, 5] =
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
         .int .w64 rb.x4, .int .w64 rb.x5, .int .w64 1#64, .int .w64 0#64,
         .int .w64 8#64, .int .w64 rb.x0] := by
      subst hEnv0
      simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
        ↓reduceDIte, BitVec.zero_or]
    simp only [h0cond, Bool.false_eq_true, ↓reduceIte, h0args]
    -- Block 1: mul x5 x3, isize_max - align < mul is false → br 2
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1 hEnv1 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hisize_false : ((0x8000000000000000#64 - rb.x4).ult (rb.x5 * rb.x3)) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub]
      have hconst : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := rfl
      rw [hconst, hmul_new_toNat]; omega
    rw [hEnv1, eval_fg3std_block1_env, envGet_zero_bool_asBool, hisize_false]
    simp only [Bool.false_eq_true, ↓reduceIte, fg3std_block1_args]
    -- Block 2: x1 == 0 is false → br 3
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env2 hEnv2 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hx1_eq0 : (rb.x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hx1_nz
    have h2cond : (envGet env2 0).asBool = false := by
      subst hEnv2
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
        Val.asInt, Val.asBool, envGet, List.reverse, List.reverseAux, List.getD, hx1_eq0]
    have h2args : envGetList env2 [7, 6, 5, 4, 3, 2] =
        [.int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x5, .int .w64 rb.x0,
         .int .w64 (rb.x5 * rb.x3), .int .w64 rb.x4] := by
      subst hEnv2
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux, List.getD]
    simp only [h2cond, Bool.false_eq_true, ↓reduceIte, h2args]
    -- Block 3: call realloc, condBr to 9
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env3 hEnv3 => ?_
    have hreArgs : envGetList env3 [4, 7, 2, 0] =
        [.int .w64 rb.x2, .int .w64 (rb.x5 * rb.x1), .int .w64 rb.x4, .int .w64 (rb.x5 * rb.x3)] := by
      subst hEnv3
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, argAt, Val.asInt,
        envGetList, envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or,
        BitVec.zero_add]
    refine Entails.trans (Q := reallocV4.pre (envGetList env3 [4, 7, 2, 0]) ∗ ptsToUninit outPtr 24)
      (by
        rw [hreArgs]; dsimp only [reallocV4]
        refine Entails.trans
          (by sep_perm : _ ⊢
            (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              block oldPtr oldReq ∗ heapIn) ∗ ptsToUninit outPtr 24) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl)
        rw [hmul_old_toNat, hmul_new_toNat]
        exact ⟨hx2, rfl, hold_nz, hal16, hal_le, hbs_le, hold1, hold_le, hnew62, hcan⟩) ?_
    refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 4 1) [4, 7, 2, 0] _ env3 _ reallocV4 _
      ⟨rfl, rfl, rfl⟩ fun reRets => ?_
    rw [hreArgs]
    rcases reRets with _ | ⟨rr0, _ | _⟩
    · dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · cases rr0 with
      | int rrw newPtr => cases rrw with
        | w64 =>
          dsimp only [reallocV4]
          rw [hmul_new_toNat]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsToUninit outPtr 24 ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              block newPtr newReq ∗ heapOut oldReq newReq)) ?_
          refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ => ?_
          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env3b hEnv3b => ?_
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          subst hEnv3b; subst hEnv3
          have hptr_ne0 : (newPtr != 0#64) = true := bne_iff_ne.mpr hptr_nz
          simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
            argAt, Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
            List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
            ↓reduceDIte, BitVec.zero_or, BitVec.zero_add, hptr_ne0, ↓reduceIte, hx0, hmul_new_eq]
          refine fg3stdPool_block9_wp outPtr (BitVec.ofNat 64 newReq) newPtr _ ?_
          dsimp only [postV4]
          refine Entails.trans ?_ (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
          refine pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ Entails.rfl
        | _ => dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      | _ => dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  · intro pc'
    dsimp only [finishGrowReallocPoolSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

/-! ## 4. Pool-Polymorphic General-Layout `RawVecInner::do_reserve_and_handle` (`140` B) -/

/-- Pool-polymorphic initial-allocation (`oldCap = 0`) contract for `libstd`'s
    `RawVecInner::do_reserve_and_handle` over arbitrary element layout `(elemAlign, elemSize)`. -/
@[expose] def doReserveFreshPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ 2 ^ 62 ∧
      canAlloc newReq elemAlign⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heapIn
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heapOut newReq

#derive_abi_frames doReserveFreshPoolSpec

/-- Pool-polymorphic growth (`1 ≤ oldCap`) contract for `libstd`'s
    `RawVecInner::do_reserve_and_handle` over arbitrary element layout `(elemAlign, elemSize)`. -/
@[expose] def doReserveGrowPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canRealloc : Nat → Nat → Prop)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ 2 ^ 62 ∧
      canRealloc newReq elemAlign⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heapOut newReq

#derive_abi_frames doReserveGrowPoolSpec

private theorem v4_grow_cap_gen_eval {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz_lt : elemSize < 2 ^ 64)
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64)
    (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    let dbl := BitVec.ofNat 64 oldCap <<< 1#64
    let m1 := if dbl.ult (x2 + x1) then x2 + x1 else dbl
    let minCap := if (BitVec.ofNat 64 elemSize == 1#64) then 8#64 else 4#64
    (if minCap.ult m1 then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have h1 := Pure.grow_cap_eval_gen (elemSize := elemSize) (oldCap := oldCap)
    (x1 := x1) (x2 := x2) hsum_lt hdbl_lt
  have hmin : (if (BitVec.ofNat 64 elemSize == 1#64) then (8#64 : BitVec 64) else 4#64) =
      BitVec.ofNat 64 (Pure.rawVecMinNonZeroCap elemSize) := by
    have hm := Pure.minCap_bv_eq hsz_lt
    simpa only [BitVec.truncate, BitVec.zeroExtend,
      show BitVec.setWidth 64 (BitVec.setWidth 32 8#64) = 8#64 from rfl,
      show BitVec.setWidth 64 (BitVec.setWidth 32 4#64) = 4#64 from rfl] using hm
  have hult : ∀ a b : BitVec 64, a.ult b = decide (a < b) := fun a b => by
    simp [BitVec.ult, BitVec.lt_def]
  have hsh : (BitVec.ofNat 64 oldCap <<< 1#64) = (BitVec.ofNat 64 oldCap <<< (1 : Nat)) := rfl
  dsimp only []
  rw [hmin, hsh, hult, hult]
  exact h1

private theorem doReserve3std_wp_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {fgStackNeed : Nat} {fgSpec : BitVec 64 → ProofLib.V4.V4CallSpec SepProp}
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat)
    (extraPre : BitVec 64 → BitVec 64 → SepProp)
    (postOf : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hfgFn : ∀ outPtr : BitVec 64,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
          (AtomSep.ABI.V2.CallSig.c 6 1 fgStackNeed .sysv) (fgSpec outPtr)))
    (hCapPre : ∀ x1 x2 : BitVec 64,
      extraPre x1 x2 ⊢
        ⌜elemSize < 2 ^ 64 ∧ x1.toNat + x2.toNat < 2 ^ 64 ∧ 2 * oldCap < 2 ^ 64 ∧
          Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) < 2 ^ 64⌝ ∗ extraPre x1 x2)
    (hFgPre : ∀ (ab0 x1 x2 : BitVec 64),
      ab0.toNat + 24 ≤ 2 ^ 64 →
      elemSize < 2 ^ 64 →
      x1.toNat + x2.toNat < 2 ^ 64 →
      2 * oldCap < 2 ^ 64 →
      Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) < 2 ^ 64 →
      (ptsToUninit ab0 24 ∗ extraPre x1 x2) ⊢
        (fgSpec ab0).pre
          [.int .w64 ab0, .int .w64 (BitVec.ofNat 64 oldCap), .int .w64 oldPtr,
           .int .w64 (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat))),
           .int .w64 (BitVec.ofNat 64 elemAlign), .int .w64 (BitVec.ofNat 64 elemSize)])
    (hFgPost : ∀ (ab0 x1 x2 : BitVec 64) (rets : List ProofLib.V4.Val),
      elemSize < 2 ^ 64 →
      Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) < 2 ^ 64 →
      (fgSpec ab0).post
        [.int .w64 ab0, .int .w64 (BitVec.ofNat 64 oldCap), .int .w64 oldPtr,
         .int .w64 (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat))),
         .int .w64 (BitVec.ofNat 64 elemAlign), .int .w64 (BitVec.ofNat 64 elemSize)] rets ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 newPtr]⌝ ∗
          ptsToU64 ab0 .full 0#64 ∗
          ptsToU64 (ab0 + 8#64) .full newPtr ∗
          ptsToU64 (ab0 + 16#64) .full
            (BitVec.ofNat 64 (elemSize * Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat))) ∗
          postOf x1 x2 newPtr) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx
      { stackNeed := 64 + fgStackNeed
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
            rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          extraPre rb.x1 rb.x2
        post := fun rb _ =>
          let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
          ∃ₛ newPtr : BitVec 64,
            ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            postOf rb.x1 rb.x2 newPtr } := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  intro rb cap hsp hcap
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 6 1 ∧ ∃ outPtr, spec = fgSpec outPtr
      callsInd := fun _ _ _ => False }
  have hLower := doReserve3std_lower_l2 (envCtx := envCtx) fgStackNeed hcode hven_fg
    (fun spec ⟨_, _, outPtr, hspec⟩ => hspec ▸ hfgFn outPtr)
  let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  let newCapBv := BitVec.ofNat 64 newCap
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [] =>
      ∃ₛ newPtr : BitVec 64,
        ptsToU64 selfPtr .full newCapBv ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗
        postOf rb.x1 rb.x2 newPtr
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [allocaRes, allocaResAux, wpFnTerm]
    change ((⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraPre rb.x1 rb.x2) ∗
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } doReserve3std_l2 ab
        _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4]
    refine Entails.trans
      (by sep_perm : _ ⊢
        ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize⌝ ∗
        ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
        extraPre rb.x1 rb.x2 ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ ptsToUninit (ab 0) 24) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hself_bnd, hx3, hx4⟩ => ?_
    refine pure_sepConj_elim_left fun hab0_bnd => ?_
    refine Entails.trans (sepConj_mono_left _ (hCapPre rb.x1 rb.x2)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜elemSize < 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧ 2 * oldCap < 2 ^ 64 ∧
        newCap < 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ ptsToUninit (ab 0) 24 ∗ extraPre rb.x1 rb.x2) ?_
    refine pure_sepConj_elim_left fun ⟨hsz_lt, hsum_lt, hdbl_lt, hcap_lt⟩ => ?_
    -- Block 0: add x2 x1, ovf addU == false → br 1
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    subst hEnv0
    have hovf : decide (2 ^ 64 ≤ rb.x2.toNat + rb.x1.toNat) = false := by
      simp [decide_eq_false_iff_not]; omega
    simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalOvfPred, argAt,
      Val.asInt, Val.asBool, envGetList, envGet, List.reverse, List.reverseAux, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
      ↓reduceDIte, hovf, Bool.false_eq_true, ↓reduceIte, hx0, hx3, hx4]
    -- Block 1: load oldCap, load oldPtr, compute newCap, call finish_grow, load tag == 0 → br 2
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 3 _ _ _ _ selfPtr .full (leBytes64 (BitVec.ofNat 64 oldCap))
      (by simp [envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
    have hdec1 : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 oldCap)) =
        .int .w64 (BitVec.ofNat 64 oldCap) := by simp [Val.decodeLE]
    rw [hdec1]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1a hEnv1a => ?_
    have hpt0 : ptsTo selfPtr .full (leBytes64 (BitVec.ofNat 64 oldCap)) =
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) := rfl
    rw [hpt0]
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToUninit (ab 0) 24 ∗ extraPre rb.x1 rb.x2)) ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env1a _ _ (selfPtr + 8#64) .full
      (leBytes64 oldPtr)
      (by subst hEnv1a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp,
        argAt, Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64])
      (by simp [leBytes64]) ?_
    have hdec2 : Val.decodeLE .w64 (leBytes64 oldPtr) = .int .w64 oldPtr := by simp [Val.decodeLE]
    rw [hdec2]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1b hEnv1b => ?_
    have henv1b_all :
        envGetList env1b [32, 44, 41, 2, 35, 39] =
          [.int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 oldCap), .int .w64 oldPtr,
           .int .w64 newCapBv, .int .w64 (BitVec.ofNat 64 elemAlign),
           .int .w64 (BitVec.ofNat 64 elemSize)] ∧
        envGet env1b 33 = .int .w64 selfPtr ∧
        envGet env1b 2 = .int .w64 newCapBv := by
      subst hEnv1b; subst hEnv1a
      simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
        evalOvfPred, argAt, Val.asInt, Val.asBool, envGetList, envGet, List.reverse,
        List.reverseAux, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.map, ↓reduceDIte, BitVec.zero_or]
      have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
      have hsh : ((1#64 : BitVec 64).toNat % ProofLib.V4.W.w64.bits) = 1 := rfl
      have hsh2 : (BitVec.ofNat 64 oldCap <<< (1 : Nat)) = (BitVec.ofNat 64 oldCap <<< 1#64) := rfl
      have hgrow := v4_grow_cap_gen_eval hsz_lt hsum_lt hdbl_lt
      dsimp only [] at hgrow
      simp only [h0, BitVec.add_zero, hsh, hsh2]
      dsimp only [newCapBv, newCap]
      cases h1 : (BitVec.ofNat 64 oldCap <<< 1#64).ult (rb.x2 + rb.x1) <;>
        cases h2 : (BitVec.ofNat 64 elemSize == 1#64) <;>
        simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Val.ty, ↓reduceDIte] at hgrow ⊢ <;>
        (split at hgrow <;> simp_all)
    have hfgArgs := henv1b_all.1
    have hself_env1b := henv1b_all.2.1
    have hcap_env1b := henv1b_all.2.2
    have hfg_pre_step := hFgPre (ab 0) rb.x1 rb.x2 hab0_bnd hsz_lt hsum_lt hdbl_lt hcap_lt
    refine Entails.trans (Q := (fgSpec (ab 0)).pre (envGetList env1b [32, 44, 41, 2, 35, 39]) ∗
        (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr))
      (by
        rw [hfgArgs]
        have hpt1 : ptsTo (selfPtr + 8#64) .full (leBytes64 oldPtr) =
            ptsToU64 (selfPtr + 8#64) .full oldPtr := rfl
        rw [hpt1]
        refine Entails.trans
          (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 24 ∗ extraPre rb.x1 rb.x2) ∗
            (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr)) ?_
        exact sepConj_mono_left _ hfg_pre_step) ?_
    refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 6 1) [32, 44, 41, 2, 35, 39] _ env1b _
      (fgSpec (ab 0)) _ ⟨rfl, rfl, ab 0, rfl⟩ fun fgRets => ?_
    rw [hfgArgs]
    refine Entails.trans (sepConj_mono_right _ (hFgPost (ab 0) rb.x1 rb.x2 fgRets hsz_lt hcap_lt)) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
    refine sepExists_elim fun newPtr => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜fgRets = [.int .w64 newPtr]⌝ ∗
        (ptsToU64 (ab 0) .full 0#64 ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
          postOf rb.x1 rb.x2 newPtr)) ?_
    refine pure_sepConj_elim_left fun hfgRetsEq => ?_
    subst hfgRetsEq
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1c hEnv1c => ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env1c _ _ (ab 0) .full (leBytes64 0#64)
      (by subst hEnv1c; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet, List.getD, Val.as64])
      (by simp [leBytes64]) ?_
    have hdec3 : Val.decodeLE .w64 (leBytes64 0#64) = .int .w64 0#64 := by simp [Val.decodeLE]
    rw [hdec3]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1d hEnv1d => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hbrCond : (envGet env1d 0).asBool = false := by
      subst hEnv1d
      simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
        envGet, List.getD, Val.asBool]
    have hbrArgs : envGetList env1d [38, 7] = [.int .w64 selfPtr, .int .w64 newCapBv] := by
      subst hEnv1d; subst hEnv1c
      simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalCmpPred, argAt,
        Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
        List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte]
      change [envGet env1b 33, envGet env1b 2] = _
      rw [hself_env1b, hcap_env1b]
    simp only [hbrCond, Bool.false_eq_true, ↓reduceIte, hbrArgs]
    -- Block 2: load newPtr, store newCap & newPtr, ret []
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env2a hEnv2a => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
        (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsToU64 (ab 0) .full 0#64 ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
          postOf rb.x1 rb.x2 newPtr)) ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env2a _ _ (ab 0 + 8#64) .full (leBytes64 newPtr)
      (by subst hEnv2a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
        List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
    have hdec4 : Val.decodeLE .w64 (leBytes64 newPtr) = .int .w64 newPtr := by simp [Val.decodeLE]
    rw [hdec4]
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        (ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
          postOf rb.x1 rb.x2 newPtr)) ?_
    refine wpOps_cons_store_full_erased _ _ _ _ .w64 3 2 _ _ _ _ selfPtr
      (leBytes64 (BitVec.ofNat 64 oldCap))
      (by subst hEnv2a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
        List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
    have hsv1 : Val.encodeLE .w64 (envGet (.int .w64 newPtr :: env2a) 2) = leBytes64 newCapBv := by
      subst hEnv2a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGet,
        List.reverse, List.reverseAux, List.getD, Val.encodeLE]
    rw [hsv1]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env2b hEnv2b => ?_
    have hpt0' : ptsTo selfPtr .full (leBytes64 newCapBv) = ptsToU64 selfPtr .full newCapBv := rfl
    rw [hpt0']
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        (ptsToU64 selfPtr .full newCapBv ∗
          ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
          postOf rb.x1 rb.x2 newPtr)) ?_
    refine wpOps_cons_store_full_erased _ _ _ _ .w64 0 2 _ _ _ _ (selfPtr + 8#64) (leBytes64 oldPtr)
      (by subst hEnv2b; subst hEnv2a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp,
        evalBinOp, argAt, Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64])
      (by simp [leBytes64]) ?_
    have hsv2 : Val.encodeLE .w64 (envGet env2b 2) = leBytes64 newPtr := by
      subst hEnv2b; subst hEnv2a; simp [evalPureOps_step, evalPureOps_nil, evalCorePureOp,
        evalBinOp, argAt, Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.encodeLE]
    rw [hsv2]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hrecl := reclaim_out24 (ab 0) 0#64 newPtr (BitVec.ofNat 64 (elemSize * newCap))
    have hpt1 : ptsTo (selfPtr + 8#64) .full (leBytes64 newPtr) =
        ptsToU64 (selfPtr + 8#64) .full newPtr := rfl
    rw [hpt1]
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap))) ∗
        (ptsToU64 selfPtr .full newCapBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
          postOf rb.x1 rb.x2 newPtr)) ?_
    refine Entails.trans (sepConj_mono_left _ hrecl) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine sepConj_mono ?_ ?_
    · exact pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm)
    · dsimp only [postV4, envGetList, List.map]
      exact sepExists_intro (fun p => ptsToU64 selfPtr .full newCapBv ∗
        ptsToU64 (selfPtr + 8#64) .full p ∗ postOf rb.x1 rb.x2 p) newPtr
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::do_reserve_and_handle` (`140` B) on
    an empty `RawVecInner` (`oldCap = 0`) for any element layout `(elemAlign, elemSize)`. -/
theorem do_reserve_fresh_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveFreshPoolSpec heapIn heapOut block canAlloc selfPtr oldPtr
        elemAlign elemSize allocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let fgSpec : BitVec 64 → V4CallSpec SepProp := fun outPtr =>
    { cc := ccId_gpr 6 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3, v4, v5] =>
          match v0, v1, v2, v3, v4, v5 with
          | .int .w64 x0, .int .w64 x1, .int .w64 _, .int .w64 x3, .int .w64 x4, .int .w64 x5 =>
            let newReq := x5.toNat * x3.toNat
            let align := x4.toNat
            ⌜x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧
              1 ≤ newReq ∧ newReq ≤ 2 ^ 62 ∧ align ≤ 16 ∧ align ≤ newReq ∧
              canAlloc newReq align⌝ ∗
            ptsToUninit outPtr 24 ∗ heapIn
          | _, _, _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 x3, .int .w64 _, .int .w64 x5],
              .int .w64 newPtr =>
            let newReq := x5.toNat * x3.toNat
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsToU64 outPtr .full 0#64 ∗
            ptsToU64 (outPtr + 8#64) .full newPtr ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
            ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut newReq
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  have hcore := doReserve3std_wp_core (fgStackNeed := 48 + allocStackNeed) (fgSpec := fgSpec)
    selfPtr oldPtr elemAlign elemSize 0
    (fun x1 x2 =>
      let nc := Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)
      let nr := elemSize * nc
      ⌜1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
        nr ≤ 2 ^ 62 ∧ canAlloc nr elemAlign⌝ ∗ heapIn)
    (fun x1 x2 newPtr =>
      let nc := Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)
      let nr := elemSize * nc
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + nr ≤ USER_VA_LIMIT ∧ newPtr.toNat + nr ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr nr ∗ block newPtr nr ∗ heapOut nr)
    hcode hven_fg
    (fun outPtr =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := 48 + allocStackNeed)
        (callConvToCallSig?_cc6_1 (48 + allocStackNeed) .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (finish_grow_fresh_pool_atom_ok heapIn heapOut block canAlloc outPtr allocStackNeed
          hcode_fg hven_shim hven_alloc hshim halloc))
    (fun x1 x2 => by
      refine pure_sepConj_elim_left fun ⟨hsz1, hal16, hal_le, hreq62, hcan⟩ => ?_
      have hsum : x1.toNat + x2.toNat < 2 ^ 64 :=
        Pure.req_sum_lt_pow64_of_growCap (elemSize := elemSize) (oldCap := 0) hsz1 (by omega)
      have hsz_lt : elemSize < 2 ^ 64 := by
        have := Pure.elemSize_le_elemSize_mul (elemSize := elemSize) (oldCap := 0)
          (req := x1.toNat + x2.toNat); omega
      have hcap_lt : Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) < 2 ^ 64 := by
        have := Pure.newCap_le_elemSize_mul (elemSize := elemSize) (oldCap := 0)
          (req := x1.toNat + x2.toNat) hsz1; omega
      exact pure_sepConj_intro_left ⟨hsz_lt, hsum, by decide, hcap_lt⟩
        (pure_sepConj_intro_left ⟨hsz1, hal16, hal_le, hreq62, hcan⟩ Entails.rfl))
    (fun ab0 x1 x2 hab0 hsz_lt _ _ hcap_lt => by
      dsimp only [fgSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
          elemSize * Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) ≤ 2 ^ 62 ∧
          canAlloc (elemSize * Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)) elemAlign⌝ ∗
        ptsToUninit ab0 24 ∗ heapIn) ?_
      refine pure_sepConj_elim_left fun ⟨hsz1, hal16, hal_le, hreq62, hcan⟩ => ?_
      have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
      have hcap_tn : (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpos : 1 ≤ elemSize * Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) :=
        Nat.mul_pos hsz1 (Pure.rawVecGrowCapGen_pos _ _ _)
      have hal_req : elemAlign ≤ elemSize * Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) :=
        Nat.le_trans hal_le Pure.elemSize_le_elemSize_mul
      rw [hsz_tn, hcap_tn, hal_tn]
      exact pure_sepConj_intro_left ⟨rfl, hab0, rfl, hpos, hreq62, hal16, hal_req, hcan⟩ Entails.rfl)
    (fun ab0 x1 x2 rets hsz_lt hcap_lt => by
      have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
      have hcap_tn : (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      rcases rets with _ | ⟨r0, _ | _⟩
      · dsimp only [fgSpec]; exact false_elim _
      · cases r0 with
        | int rw newPtr => cases rw with
          | w64 =>
            dsimp only [fgSpec]
            rw [hsz_tn, hcap_tn]
            refine Entails.trans ?_ (sepExists_intro _ newPtr)
            refine pure_sepConj_intro_left rfl ?_
            sep_perm
          | _ => dsimp only [fgSpec]; exact false_elim _
        | _ => dsimp only [fgSpec]; exact false_elim _
      · dsimp only [fgSpec]; exact false_elim _)
  refine AbiCallOk.conseq (by dsimp only [doReserveFreshPoolSpec]; omega) (fun rb => ?_) (fun rb _ => ?_) hcore
  · dsimp only [doReserveFreshPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hself, hx3, hx4, hsz1, hal16, hal_le, h62, hcan⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hself, hx3, hx4⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    exact pure_sepConj_intro_left ⟨hsz1, hal16, hal_le, h62, hcan⟩ Entails.rfl
  · dsimp only [doReserveFreshPoolSpec]
    refine sepExists_mono fun newPtr => ?_
    sep_perm

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::do_reserve_and_handle` (`140` B) on
    a non-empty `RawVecInner` (`1 ≤ oldCap`) for any element layout `(elemAlign, elemSize)`. -/
theorem do_reserve_grow_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveGrowPoolSpec heapIn (heapOut (elemSize * oldCap)) block
        (canRealloc (elemSize * oldCap)) selfPtr oldPtr elemAlign elemSize oldCap bs
        reallocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let fgSpec : BitVec 64 → V4CallSpec SepProp := fun outPtr =>
    { cc := ccId_gpr 6 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3, v4, v5] =>
          match v0, v1, v2, v3, v4, v5 with
          | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5 =>
            let oldReq := x5.toNat * x1.toNat
            let newReq := x5.toNat * x3.toNat
            let align := x4.toNat
            ⌜x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ x1 ≠ 0#64 ∧
              x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧
              oldReq ≤ newReq ∧ newReq ≤ 2 ^ 62 ∧ align ≤ 16 ∧ align ≤ newReq ∧
              canRealloc oldReq newReq align⌝ ∗
            ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            block oldPtr oldReq ∗ heapIn
          | _, _, _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 _, .int .w64 x1, .int .w64 _, .int .w64 x3, .int .w64 _, .int .w64 x5],
              .int .w64 newPtr =>
            let oldReq := x5.toNat * x1.toNat
            let newReq := x5.toNat * x3.toNat
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsToU64 outPtr .full 0#64 ∗
            ptsToU64 (outPtr + 8#64) .full newPtr ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            block newPtr newReq ∗ heapOut oldReq newReq
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  have hcore := doReserve3std_wp_core (fgStackNeed := 48 + reallocStackNeed) (fgSpec := fgSpec)
    selfPtr oldPtr elemAlign elemSize oldCap
    (fun x1 x2 =>
      let oldReq := elemSize * oldCap
      let nc := Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)
      let nr := elemSize * nc
      ⌜1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
        1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
        nr ≤ 2 ^ 62 ∧ canRealloc oldReq nr elemAlign⌝ ∗
      ptsTo oldPtr .full bs ∗
      ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      block oldPtr oldReq ∗ heapIn)
    (fun x1 x2 newPtr =>
      let oldReq := elemSize * oldCap
      let nc := Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)
      let nr := elemSize * nc
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + nr ≤ USER_VA_LIMIT ∧ newPtr.toNat + nr ≤ 2 ^ 64⌝ ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (nr - bs.length) ∗
      block newPtr nr ∗ heapOut oldReq nr)
    hcode hven_fg
    (fun outPtr =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := 48 + reallocStackNeed)
        (callConvToCallSig?_cc6_1 (48 + reallocStackNeed) .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (finish_grow_realloc_pool_atom_ok heapIn heapOut block canRealloc outPtr oldPtr bs
          reallocStackNeed hcode_fg hven_realloc hrealloc))
    (fun x1 x2 => by
      refine pure_sepConj_elim_left fun ⟨hsz1, hal16, hal_le, hold1, hnz, hbs, hreq62, hcan⟩ => ?_
      have hsum : x1.toNat + x2.toNat < 2 ^ 64 :=
        Pure.req_sum_lt_pow64_of_growCap (elemSize := elemSize) (oldCap := oldCap) hsz1 (by omega)
      have hdbl : 2 * oldCap < 2 ^ 64 :=
        Pure.oldCap_dbl_lt_pow64_of_growCap (elemSize := elemSize) (oldCap := oldCap)
          (req := x1.toNat + x2.toNat) hsz1 (by omega)
      have hsz_lt : elemSize < 2 ^ 64 := by
        have := Pure.elemSize_le_elemSize_mul (elemSize := elemSize) (oldCap := oldCap)
          (req := x1.toNat + x2.toNat); omega
      have hcap_lt : Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) < 2 ^ 64 := by
        have := Pure.newCap_le_elemSize_mul (elemSize := elemSize) (oldCap := oldCap)
          (req := x1.toNat + x2.toNat) hsz1; omega
      exact pure_sepConj_intro_left ⟨hsz_lt, hsum, hdbl, hcap_lt⟩
        (pure_sepConj_intro_left ⟨hsz1, hal16, hal_le, hold1, hnz, hbs, hreq62, hcan⟩ Entails.rfl))
    (fun ab0 x1 x2 hab0 hsz_lt _ hdbl hcap_lt => by
      dsimp only [fgSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
          1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ elemSize * oldCap ∧
          elemSize * Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤ 2 ^ 62 ∧
          canRealloc (elemSize * oldCap)
            (elemSize * Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) elemAlign⌝ ∗
        ptsToUninit ab0 24 ∗ ptsTo oldPtr .full bs ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
        block oldPtr (elemSize * oldCap) ∗ heapIn) ?_
      refine pure_sepConj_elim_left fun ⟨hsz1, hal16, hal_le, hold1, hnz, hbs, hreq62, hcan⟩ => ?_
      have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
      have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcap_tn : (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hold_nz : BitVec.ofNat 64 oldCap ≠ 0#64 := fun h => by
        have hz : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [h]; rfl
        rw [hold_tn] at hz; omega
      have hold_le : elemSize * oldCap ≤
          elemSize * Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) :=
        Nat.mul_le_mul_left elemSize (Nat.le_of_lt (Pure.rawVecGrowCapGen_gt_old _ _ _))
      have hal_req : elemAlign ≤
          elemSize * Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) :=
        Nat.le_trans hal_le Pure.elemSize_le_elemSize_mul
      rw [hsz_tn, hold_tn, hcap_tn, hal_tn]
      exact pure_sepConj_intro_left
        ⟨rfl, hab0, hold_nz, rfl, hnz, hbs, Nat.mul_pos hsz1 hold1, hold_le, hreq62,
          hal16, hal_req, hcan⟩ Entails.rfl)
    (fun ab0 x1 x2 rets hsz_lt hcap_lt => by
      have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
      have hcap_tn : (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      have hold_lt : oldCap < 2 ^ 64 := by
        have := Pure.rawVecGrowCapGen_gt_old elemSize oldCap (x1.toNat + x2.toNat); omega
      have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt]
      rcases rets with _ | ⟨r0, _ | _⟩
      · dsimp only [fgSpec]; exact false_elim _
      · cases r0 with
        | int rw newPtr => cases rw with
          | w64 =>
            dsimp only [fgSpec]
            rw [hsz_tn, hold_tn, hcap_tn]
            refine Entails.trans ?_ (sepExists_intro _ newPtr)
            refine pure_sepConj_intro_left rfl ?_
            sep_perm
          | _ => dsimp only [fgSpec]; exact false_elim _
        | _ => dsimp only [fgSpec]; exact false_elim _
      · dsimp only [fgSpec]; exact false_elim _)
  refine AbiCallOk.conseq (by dsimp only [doReserveGrowPoolSpec]; omega) (fun rb => ?_) (fun rb _ => ?_) hcore
  · dsimp only [doReserveGrowPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hself, hx3, hx4, hsz1, hal16, hal_le, hold1, hnz, hbs, h62, hcan⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hself, hx3, hx4⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    exact pure_sepConj_intro_left ⟨hsz1, hal16, hal_le, hold1, hnz, hbs, h62, hcan⟩ Entails.rfl
  · dsimp only [doReserveGrowPoolSpec]
    refine sepExists_mono fun newPtr => ?_
    sep_perm

/-! ## 5. Unified `RustRawVecAt` Pool Contract & `RawVecPoolOps` Convenience Wrappers -/

/-- Unified pool-polymorphic `RawVecInner::do_reserve_and_handle` contract over `RustRawVecAt`
    handling both `oldCap = 0` (fresh allocation) and `1 ≤ oldCap` (reallocation growth) under a
    single specification for any `ops : RawVecPoolOps B onExit pl` and any `(elemAlign, elemSize)`. -/
@[expose] def doReservePoolSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 112 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanGrow b elemAlign elemSize oldCap newCap⌝ ∗
    RustRawVecAt ops.Block elemSize selfPtr oldCap oldPtr bs maxReq ∗
    ops.Heap b
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAt ops.Block elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)

#derive_abi_frames doReservePoolSpec

/-- Unified pool-polymorphic theorem for `libstd`'s `do_reserve_and_handle` (`140` B) over
    `RustRawVecAt`, dispatching cleanly to fresh (`oldCap = 0`) vs realloc (`1 ≤ oldCap`). -/
theorem do_reserve_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReservePoolSpec ops selfPtr oldPtr elemAlign elemSize oldCap bs b maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [doReservePoolSpec, RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow]
  refine reaches_pure_4th fun ⟨hx0, hx3, hx4, hsz1, hal16, hal_le, hmax, hreq62, hcan⟩ => ?_
  unfold RustRawVecAt
  refine Reaches.mono_pre
    (by sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
        (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwn ops.Block elemSize oldCap oldPtr bs maxReq) ∗
        ops.Heap b ⊢
      ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwn ops.Block elemSize oldCap oldPtr bs maxReq ∗
          ops.Heap b)) ?_
  refine Reaches.pure_left fun ⟨hself_nz, hself_al, hself_bnd⟩ => ?_
  let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  have hnew_pos : 0 < newCap := Pure.rawVecGrowCapGen_pos _ _ _
  by_cases hold_pos : 0 < oldCap
  · simp only [hold_pos, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.pos_eq hold_pos]
    refine Reaches.mono_pre
      (by sep_perm :
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          (⌜bs.length ≤ elemSize * oldCap ∧ elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
            oldPtr.toNat < 2 ^ 63 ∧
            (0 < oldCap → oldPtr.toNat % 16 = 0 ∧
              oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + elemSize * oldCap ≤ 2 ^ 64)⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
            ops.Block oldPtr (elemSize * oldCap)) ∗
          ops.Heap b ⊢
        ⌜bs.length ≤ elemSize * oldCap ∧ elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
          oldPtr.toNat < 2 ^ 63 ∧
          (0 < oldCap → oldPtr.toNat % 16 = 0 ∧
            oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + elemSize * oldCap ≤ 2 ^ 64)⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
            ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
            ops.Block oldPtr (elemSize * oldCap) ∗ ops.Heap b)) ?_
    refine Reaches.pure_left fun ⟨hbs_le, _, hold_nz, _, _⟩ => ?_
    have hcall := do_reserve_grow_pool_atom_ok (ops.Heap b)
      (fun oldReq newReq => ops.Heap (ops.afterRealloc b oldReq newReq))
      ops.Block (ops.CanRealloc b)
      selfPtr oldPtr elemAlign elemSize oldCap bs ops.reallocStackNeed
      hcode hcode_fg hven_fg hven_realloc
      (fun oldReq => AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs oldReq b))
      rb (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
      (Nat.add_le_add_left (Nat.le_max_right _ _) 112)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [doReserveGrowPoolSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
          1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
          1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ elemSize * oldCap ∧
          elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanRealloc b (elemSize * oldCap) (elemSize * newCap) elemAlign :=
        ⟨hx0, hself_bnd, hx3, hx4, hsz1, hal16, hal_le, hold_pos, hold_nz, hbs_le, hreq62, hcan⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      sep_perm
    · intro pc'
      dsimp only [doReserveGrowPoolSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun newPtr => ?_
      refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      have hbs_le_new : bs.length ≤ elemSize * newCap :=
        Nat.le_trans hbs_le (Nat.mul_le_mul_left elemSize
          (Nat.le_of_lt (Pure.rawVecGrowCapGen_gt_old _ _ _)))
      have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
      rw [RustVecBufOwn.pos_eq hnew_pos]
      refine Entails.trans
        (by sep_perm :
          ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗
            ops.Block newPtr (elemSize * newCap) ∗
            ops.Heap (ops.afterRealloc b (elemSize * oldCap) (elemSize * newCap)) ⊢
          (ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗
              ops.Block newPtr (elemSize * newCap))) ∗
            ops.Heap (ops.afterRealloc b (elemSize * oldCap) (elemSize * newCap))) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨hbs_le_new, hmax, hnew_nz, hnew_lt63, fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩⟩
            Entails.rfl))))
  · obtain rfl : oldCap = 0 := by omega
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.zero_eq]
    refine Reaches.mono_pre
      (by sep_perm :
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full 0#64 ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ ⌜bs = []⌝) ∗
          ops.Heap b ⊢
        ⌜bs = []⌝ ∗
          (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
              ptsToU64 selfPtr .full 0#64 ∗
              ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
              ops.Heap b))) ?_
    refine Reaches.pure_left fun hbs => Reaches.pure_left fun _ => ?_
    subst hbs
    have hcall := do_reserve_fresh_pool_atom_ok (ops.Heap b)
      (fun newReq => ops.Heap (ops.afterAlloc b newReq))
      ops.Block (ops.CanAlloc b)
      selfPtr oldPtr elemAlign elemSize ops.allocStackNeed
      hcode hcode_fg hven_fg hven_shim hven_alloc
      (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
      (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
      rb (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
      (Nat.add_le_add_left (Nat.le_max_left _ _) 112)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [doReserveFreshPoolSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
          1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
          elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanAlloc b (elemSize * newCap) elemAlign :=
        ⟨hx0, hself_bnd, hx3, hx4, hsz1, hal16, hal_le, hreq62, hcan⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      sep_perm
    · intro pc'
      dsimp only [doReserveFreshPoolSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun newPtr => ?_
      refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
      rw [RustVecBufOwn.pos_eq hnew_pos]
      simp only [List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero]
      refine Entails.trans
        (by sep_perm :
          ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr (elemSize * newCap) ∗
            ops.Block newPtr (elemSize * newCap) ∗
            ops.Heap (ops.afterAlloc b (elemSize * newCap)) ⊢
          (ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            (ptsToUninit newPtr (elemSize * newCap) ∗
              ops.Block newPtr (elemSize * newCap))) ∗
            ops.Heap (ops.afterAlloc b (elemSize * newCap))) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨Nat.zero_le _, hmax, hnew_nz, hnew_lt63, fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩⟩
            Entails.rfl))))

/-- Symbol-addressed wrapper for `finish_grow_fresh_pool_atom_ok`. -/
theorem finish_grow_fresh_pool_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (outPtr : BitVec 64) (allocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
      pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx (finishGrowFreshPoolSpec heapIn heapOut block canAlloc outPtr allocStackNeed) := by
  rw [hsym]
  exact finish_grow_fresh_pool_atom_ok heapIn heapOut block canAlloc outPtr allocStackNeed
    hcode hven_shim hven_alloc hshim halloc

/-- Symbol-addressed wrapper for `finish_grow_realloc_pool_atom_ok`. -/
theorem finish_grow_realloc_pool_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (reallocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
      pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx (finishGrowReallocPoolSpec heapIn heapOut block canRealloc outPtr oldPtr bs
        reallocStackNeed) := by
  rw [hsym]
  exact finish_grow_realloc_pool_atom_ok heapIn heapOut block canRealloc outPtr oldPtr bs
    reallocStackNeed hcode hven_realloc hrealloc

/-- Symbol-addressed wrapper for `do_reserve_pool_atom_ok`. -/
theorem do_reserve_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hsym : pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
      pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReservePoolSpec ops selfPtr oldPtr elemAlign elemSize oldCap bs b maxReq) := by
  rw [hsym]
  exact do_reserve_pool_atom_ok ops selfPtr oldPtr elemAlign elemSize oldCap bs b maxReq
    hops_ctx hcode hcode_fg hven_fg hven_realloc hven_shim hven_alloc

end VerifiedLibraries.RustStd

end
