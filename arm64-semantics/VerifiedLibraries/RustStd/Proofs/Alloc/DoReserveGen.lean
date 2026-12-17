/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool

/-!
# General-Layout `RawVecInner::do_reserve_and_handle` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveGen`)

Generalizes `VerifiedLibraries.RustStd.Proofs.Alloc.DoReserve` from `Vec<u8>` (`elemAlign = 1`,
`elemSize = 1`) to arbitrary element layouts `(elemAlign, elemSize)` satisfying `1 ≤ elemSize`,
`elemAlign ≤ 16`, and `elemAlign ≤ elemSize` for
`_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std`
(`140` B):
1. **Initial allocation** (`oldCap = 0`), allocating `newReq = elemSize * newCap` bytes
   (`newCap = rawVecGrowCapGen elemSize 0 (len + additional)`) via `RawVecInner::finish_grow`
   (`finish_grow_fresh_atom_ok`) and storing `(newCap, newPtr)` into `[selfPtr .. selfPtr + 16)`.
2. **Capacity growth** (`1 ≤ oldCap`), growing an existing `(oldPtr, oldCap)` block of
   `oldReq = elemSize * oldCap` bytes (with initialized prefix `bs`, `bs.length ≤ oldReq`) to
   `newReq = elemSize * newCap` bytes (`newCap = rawVecGrowCapGen elemSize oldCap (len + additional)`)
   via `RawVecInner::finish_grow` (`finish_grow_realloc_atom_ok`), storing `(newCap, newPtr)` into
   `[selfPtr .. selfPtr + 16)`, and refunding `freePhysRefund oldReq` to `m.Heap`.

### Disassembly Note on `rawVecMinNonZeroCap`
In the compiled `libstd` monomorphization `rINvNvMs2_..._do_reserve_and_handle..._3stdAtom`
(`+0x20`: `mov w10, #8`; `+0x3c..+0x44`: `cmp x5, #1; mov w9, #4; csel x9, x10, x9, eq`), LLVM IPSCCP
folded away the source-level `elem_size <= 1024` branch (as all internal `libstd` callers pass
`elem_size <= 1024`), so the machine code selects `if elemSize = 1 then 8 else 4` unconditionally
(agreeing with source-level `min_non_zero_cap` for all `elemSize ≤ 1024`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Pure Capacity-Growth Model -/

/-- Exact minimum non-zero capacity selected by the machine code of
    `_RINvNvMs2_..._do_reserve_and_handle..._3std` (`+0x3c..+0x44`: `if elem_size == 1 then 8 else 4`). -/
@[expose] def rawVecMinNonZeroCap (elemSize : Nat) : Nat :=
  if elemSize = 1 then 8 else 4

/-- Exact new element capacity selected by `RawVecInner::do_reserve_and_handle`:
    `max(max(reqCap, 2 * oldCap), rawVecMinNonZeroCap elemSize)`. -/
@[expose] def rawVecGrowCapGen (elemSize oldCap reqCap : Nat) : Nat :=
  Nat.max (Nat.max reqCap (2 * oldCap)) (rawVecMinNonZeroCap elemSize)

theorem rawVecMinNonZeroCap_ge_four (elemSize : Nat) : 4 ≤ rawVecMinNonZeroCap elemSize := by
  unfold rawVecMinNonZeroCap; split <;> omega

theorem rawVecGrowCapGen_ge_req (elemSize oldCap reqCap : Nat) :
    reqCap ≤ rawVecGrowCapGen elemSize oldCap reqCap :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem rawVecGrowCapGen_ge_double (elemSize oldCap reqCap : Nat) :
    2 * oldCap ≤ rawVecGrowCapGen elemSize oldCap reqCap :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem rawVecGrowCapGen_ge_min (elemSize oldCap reqCap : Nat) :
    rawVecMinNonZeroCap elemSize ≤ rawVecGrowCapGen elemSize oldCap reqCap :=
  Nat.le_max_right _ _

theorem rawVecGrowCapGen_pos (elemSize oldCap reqCap : Nat) :
    1 ≤ rawVecGrowCapGen elemSize oldCap reqCap := by
  have := rawVecMinNonZeroCap_ge_four elemSize
  have := rawVecGrowCapGen_ge_min elemSize oldCap reqCap
  omega

theorem rawVecGrowCapGen_gt_old (elemSize oldCap reqCap : Nat) :
    oldCap < rawVecGrowCapGen elemSize oldCap reqCap := by
  have := rawVecGrowCapGen_ge_double elemSize oldCap reqCap
  have := rawVecGrowCapGen_pos elemSize oldCap reqCap
  omega

theorem rawVecGrowCapGen_eq_u8 : rawVecGrowCapGen 1 = Pure.rawVecGrowCap := by
  funext oldCap reqCap; rfl

theorem rawVecGrowCapGen_le_of_bounds {elemSize oldCap reqCap bound : Nat}
    (hreq : reqCap ≤ bound) (hdbl : 2 * oldCap ≤ bound)
    (hmin : rawVecMinNonZeroCap elemSize ≤ bound) :
    rawVecGrowCapGen elemSize oldCap reqCap ≤ bound :=
  Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hreq, hdbl⟩, hmin⟩

/-! ## 2. General-Layout `AbiSpec` Contracts -/

/-- Non-OOM initial-allocation contract for `RawVecInner::do_reserve_and_handle` on an empty
    `RawVecInner` (`oldCap = 0`) with arbitrary element layout `(elemAlign, elemSize)` satisfying
    `1 ≤ elemSize`, `elemAlign ≤ 16`, and `elemAlign ≤ elemSize`. -/
@[expose] def doReserveFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize : Nat)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost newReq)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)

#derive_abi_frames doReserveFreshSpec

/-- Non-OOM growth contract for `RawVecInner::do_reserve_and_handle` on a non-empty `RawVecInner`
    (`1 ≤ oldCap`, `oldPtr ≠ 0#64`) with arbitrary element layout `(elemAlign, elemSize)` satisfying
    `1 ≤ elemSize`, `elemAlign ≤ 16`, and `elemAlign ≤ elemSize`. -/
@[expose] def doReserveGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun rb _rb' =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
        (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)

#derive_abi_frames doReserveGrowSpec

/-! ## 3. Machine-Code Verification Theorems -/

theorem do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail allocStackNeed) := by
  let canAlloc : Nat → Nat → Prop := fun req _ =>
    req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail
  have hallocPool : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec (m.Heap physAvail slotsAvail)
        (fun req => m.Heap (physAvail - Mallocng.Pure.mallocPhysCost req)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost req))
        m.Block canAlloc allocStackNeed) := by
    refine AbiCallOk.conseq (spec := rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) halloc
    dsimp only [rustAllocPoolSpec, rdlAllocSpec, canAlloc]
    refine pure_sepConj_elim_left fun ⟨h1, _, ha16, hale, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, hmax, ha16, hale, hp, hs⟩ Entails.rfl
  have hpool := do_reserve_fresh_pool_atom_ok (m.Heap physAvail slotsAvail)
    (fun req => m.Heap (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req))
    m.Block canAlloc selfPtr oldPtr elemAlign elemSize allocStackNeed
    hcode hcode_fg hven_fg hven_shim hven_alloc hshim hallocPool
  refine AbiCallOk.conseq
    (spec := doReserveFreshPoolSpec (m.Heap physAvail slotsAvail)
      (fun req => m.Heap (physAvail - Mallocng.Pure.mallocPhysCost req)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost req))
      m.Block canAlloc selfPtr oldPtr elemAlign elemSize allocStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hpool
  dsimp only [doReserveFreshSpec, doReserveFreshPoolSpec, canAlloc]
  refine pure_sepConj_elim_left fun ⟨hx0, hself, hx3, hx4, hsz1, hal16, halSz, hmax, hp, hs⟩ => ?_
  have h62 : elemSize * Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) ≤ 2 ^ 62 := by
    have hmax' : elemSize * Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) ≤
        Mallocng.Pure.MAX_MALLOC_REQ := hmax
    dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hmax'; omega
  exact pure_sepConj_intro_left ⟨hx0, hself, hx3, hx4, hsz1, hal16, halSz, h62, hmax, hp, hs⟩
    Entails.rfl

theorem do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
      ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail reallocStackNeed) := by
  let canRealloc : Nat → Nat → Nat → Prop := fun _ newReq _ =>
    newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
    Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail
  have hreallocPool : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec (m.Heap physAvail slotsAvail)
          (fun newReq => m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq +
            Mallocng.Pure.freePhysRefund oldReq) (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq))
          m.Block oldPtr bs oldReq (canRealloc oldReq) reallocStackNeed) := fun oldReq => by
    refine AbiCallOk.conseq
      (spec := rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) (hrealloc oldReq)
    dsimp only [rustReallocPoolSpec, rdlReallocGrowSpec, canRealloc]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hne, ha16, hanew, hbs, hold1, hold, _, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx0, hne, ha16, hanew, hbs, hold, by omega, hmax, hp, hs⟩
      Entails.rfl
  have hpool := do_reserve_grow_pool_atom_ok (m.Heap physAvail slotsAvail)
    (fun oldReq newReq => m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq +
      Mallocng.Pure.freePhysRefund oldReq) (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq))
    m.Block canRealloc selfPtr oldPtr elemAlign elemSize oldCap bs reallocStackNeed
    hcode hcode_fg hven_fg hven_realloc hreallocPool
  refine AbiCallOk.conseq
    (spec := doReserveGrowPoolSpec (m.Heap physAvail slotsAvail)
      (fun newReq => m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq +
        Mallocng.Pure.freePhysRefund (elemSize * oldCap))
        (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq))
      m.Block (canRealloc (elemSize * oldCap)) selfPtr oldPtr elemAlign elemSize oldCap bs
      reallocStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hpool
  dsimp only [doReserveGrowSpec, doReserveGrowPoolSpec, canRealloc]
  refine pure_sepConj_elim_left
    fun ⟨hx0, hself, hx3, hx4, hsz1, hal16, halSz, hold1, hne, hbs, hmax, hp, hs⟩ => ?_
  have h62 : elemSize * Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) ≤ 2 ^ 62 := by
    have hmax' : elemSize * Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) ≤
        Mallocng.Pure.MAX_MALLOC_REQ := hmax
    dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hmax'; omega
  exact pure_sepConj_intro_left
    ⟨hx0, hself, hx3, hx4, hsz1, hal16, halSz, hold1, hne, hbs, h62, hmax, hp, hs⟩ Entails.rfl

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
      pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact do_reserve_fresh_atom_ok m selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail allocStackNeed hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
      pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
      ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact do_reserve_grow_atom_ok m selfPtr oldPtr elemAlign elemSize oldCap bs
    physAvail slotsAvail reallocStackNeed hcode hcode_fg hven_fg hven_realloc hrealloc

end VerifiedLibraries.RustStd
end
