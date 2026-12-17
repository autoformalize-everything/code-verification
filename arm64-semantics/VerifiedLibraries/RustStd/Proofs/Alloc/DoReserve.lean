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
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveGen

/-!
# `RawVecInner::do_reserve_and_handle` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserve`)

Verifies `_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std`
(`140` B) for `Vec<u8>` (`elem_align = 1#64`, `elem_size = 1#64`) in both non-OOM regimes:
1. **Initial allocation** (`oldCap = 0`), allocating `newCap = Pure.rawVecGrowCap 0 (len + additional)`
   bytes via `RawVecInner::finish_grow` (`finish_grow_fresh_atom_ok`) and storing `(newCap, newPtr)`
   into `[selfPtr .. selfPtr + 16)`.
2. **Capacity doubling / growth** (`oldCap ≥ 1`), growing an existing `(oldPtr, oldCap)` block with
   initialized prefix `bs` (`bs.length ≤ oldCap`) to `newCap = Pure.rawVecGrowCap oldCap (len + additional)`
   bytes via `RawVecInner::finish_grow` (`finish_grow_realloc_atom_ok`), storing `(newCap, newPtr)`
   into `[selfPtr .. selfPtr + 16)`, and refunding `freePhysRefund oldCap` to `m.Heap`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Non-OOM initial-allocation contract for `RawVecInner::do_reserve_and_handle` on an empty
    `RawVecInner` (`oldCap = 0`, `elem_align = 1#64`, `elem_size = 1#64`). -/
@[expose] def doReserveFreshU8Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = 1#64 ∧
      rb.x4 = 1#64 ∧
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗
      block newPtr newCap ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)

#derive_abi_frames doReserveFreshU8Spec

/-- Non-OOM growth contract for `RawVecInner::do_reserve_and_handle` on a non-empty `RawVecInner`
    (`1 ≤ oldCap`, `oldPtr ≠ 0#64`, `elem_align = 1#64`, `elem_size = 1#64`). -/
@[expose] def doReserveGrowU8Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = 1#64 ∧
      rb.x4 = 1#64 ∧
      1 ≤ oldCap ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.reallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund oldCap)
        (slotsAvail - Mallocng.Pure.reallocSlotsCost newCap)

#derive_abi_frames doReserveGrowU8Spec

theorem do_reserve_fresh_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
    (hven_shim :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x68 = none)
    (hven_alloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x74 = none)
    (hshim :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        ctx rustNoAllocShimSpec)
    (halloc :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (doReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail allocStackNeed) := by
  have hgen := do_reserve_fresh_atom_ok m selfPtr oldPtr 1 1 physAvail slotsAvail allocStackNeed
    hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc
  refine AbiCallOk.conseq
    (spec := doReserveFreshSpec m.Heap m.Block selfPtr oldPtr 1 1 physAvail slotsAvail allocStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_) hgen
  · dsimp only [doReserveFreshU8Spec, doReserveFreshSpec]
    simp only [rawVecGrowCapGen_eq_u8, Nat.one_mul]
    refine pure_sepConj_elim_left fun ⟨hx0, hself, hx3, hx4, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx0, hself, hx3, hx4, by decide, by decide, by decide, hmax, hp, hs⟩
      Entails.rfl
  · dsimp only [doReserveFreshU8Spec, doReserveFreshSpec]
    simp only [rawVecGrowCapGen_eq_u8, Nat.one_mul]
    exact Entails.rfl

theorem do_reserve_grow_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (doReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed) := by
  have hgen := do_reserve_grow_atom_ok m selfPtr oldPtr 1 1 oldCap bs physAvail slotsAvail
    reallocStackNeed hcode hcode_fg hven_fg hven_realloc hrealloc
  refine AbiCallOk.conseq
    (spec := doReserveGrowSpec m.Heap m.Block selfPtr oldPtr 1 1 oldCap bs physAvail slotsAvail reallocStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_) hgen
  · dsimp only [doReserveGrowU8Spec, doReserveGrowSpec]
    simp only [rawVecGrowCapGen_eq_u8, Nat.one_mul]
    refine pure_sepConj_elim_left fun ⟨hx0, hself, hx3, hx4, hold1, hne, hbs, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨hx0, hself, hx3, hx4, by decide, by decide, by decide, hold1, hne, hbs, hmax, hp, hs⟩
      Entails.rfl
  · dsimp only [doReserveGrowU8Spec, doReserveGrowSpec]
    simp only [rawVecGrowCapGen_eq_u8, Nat.one_mul]
    exact Entails.rfl

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_fresh_u8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
    (hven_shim :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x68 = none)
    (hven_alloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x74 = none)
    (hshim :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        ctx rustNoAllocShimSpec)
    (halloc :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx
      (doReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact do_reserve_fresh_u8_atom_ok m selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_grow_u8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx
      (doReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact do_reserve_grow_u8_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed
    hcode hcode_fg hven_fg hven_realloc hrealloc

end VerifiedLibraries.RustStd
end
