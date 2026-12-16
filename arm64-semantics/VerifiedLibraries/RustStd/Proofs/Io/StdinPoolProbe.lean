/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.StdinPoolBase
public import VerifiedLibraries.RustStd.Proofs.Io.ProbeRead
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdinProbeReadV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinProbeReadWpV4

/-!
# Step-Indexed `RawVec` Fresh Reserve & `small_probe_read` (`VerifiedLibraries.RustStd.Proofs.Io.StdinPoolProbe`)

Generalizes `finish_grow` (both step-indexed fresh allocation `initHeap k → initHeap (k + 1)` and
generic-`heap` reallocation), `do_reserve_and_handle` (`u8` fresh step `initHeap k → initHeap (k + 1)`),
and `small_probe_read::<Stdin>` (`initHeap k → initHeap (k + 1)` on non-empty `stdin`) so
`Stdin::read_to_end` pool initialization can advance `initHeap 1 → initHeap 2` without duplicating
`MallocngIface`. All four atom theorems are backed by ProofLib V4 (`DoReservePool` and
`StdinProbeReadV4`/`StdinProbeReadWpV4`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-! ## 1. Step-Indexed `RawVecInner::finish_grow` (Fresh) & Generic-Heap Realloc -/

/-- Non-OOM fresh-allocation contract for `RawVecInner::finish_grow` when `old_cap = 0`,
    advancing `initHeap k` to `initHeap (k + 1)`. -/
def finishGrowFreshStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (k physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      Mallocng.Pure.mallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    initHeap k physAvail slotsAvail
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
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost newReq)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)

#derive_abi_frames finishGrowFreshStepSpec

private theorem max_malloc_req_le_pow62_step : Mallocng.Pure.MAX_MALLOC_REQ ≤ 2 ^ 62 := by
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ]; omega

private theorem halloc_pool_of_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail allocStackNeed : Nat)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec
        (initHeap k physAvail slotsAvail)
        (fun req => initHeap (k + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost req)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost req))
        block
        (fun req _ =>
          req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail)
        allocStackNeed) := by
  refine AbiCallOk.conseq
    (spec := rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [rustAllocPoolSpec, rdlAllocInitStepSpec]
      refine pure_sepConj_elim_left fun ⟨h1, _, hal16, halReq, hmax, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, hmax, hal16, halReq, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    halloc

theorem finish_grow_fresh_step_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr finishGrowAtom.id) ctx
      (finishGrowFreshStepSpec initHeap block outPtr k physAvail slotsAvail allocStackNeed) := by
  let heapOut := fun req =>
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
  let canAlloc := fun req (_align : Nat) =>
    req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail
  have hpool := finish_grow_fresh_pool_atom_ok
    (initHeap k physAvail slotsAvail) heapOut block canAlloc outPtr allocStackNeed
    hcode hven_shim hven_alloc hshim
    (halloc_pool_of_step initHeap block k physAvail slotsAvail allocStackNeed halloc)
  refine AbiCallOk.conseq
    (spec := finishGrowFreshPoolSpec (initHeap k physAvail slotsAvail) heapOut block canAlloc
      outPtr allocStackNeed)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [finishGrowFreshStepSpec, finishGrowFreshPoolSpec, canAlloc]
      refine pure_sepConj_elim_left fun ⟨hx0, ho24, hx1, h1, hmax, hal16, halNew, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨hx0, ho24, hx1, h1, Nat.le_trans hmax max_malloc_req_le_pow62_step,
          hal16, halNew, hmax, hp, hs⟩
        Entails.rfl)
    (fun _ _ => Entails.rfl)
    hpool

/-- Generic-`heap` reallocation growth for `RawVecInner::finish_grow` (`old_cap > 0`). -/
theorem finish_grow_realloc_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec heap block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr finishGrowAtom.id) ctx
      (finishGrowReallocSpec heap block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  let heapOut := fun oldReq newReq =>
    heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
      (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)
  let canRealloc := fun (_oldReq newReq _align : Nat) =>
    newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
    Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail
  have hrealloc_pool : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec (heap physAvail slotsAvail) (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed) := fun oldReq =>
    AbiCallOk.conseq
      (spec := rdlReallocGrowSpec heap block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [rustReallocPoolSpec, rdlReallocGrowSpec, canRealloc]
        refine pure_sepConj_elim_left
          fun ⟨hx0, _, holdNe, hal16, halNew, hbsOld, h1Old, holdNew, _, hmax, hp, hs⟩ => ?_
        exact pure_sepConj_intro_left
          ⟨hx0, holdNe, hal16, halNew, hbsOld, holdNew, Nat.le_trans h1Old holdNew,
            hmax, hp, hs⟩
          Entails.rfl)
      (fun _ _ => Entails.rfl)
      (hrealloc oldReq)
  have hpool := finish_grow_realloc_pool_atom_ok
    (heap physAvail slotsAvail) heapOut block canRealloc outPtr oldPtr bs reallocStackNeed
    hcode hven_realloc hrealloc_pool
  refine AbiCallOk.conseq
    (spec := finishGrowReallocPoolSpec (heap physAvail slotsAvail) heapOut block canRealloc
      outPtr oldPtr bs reallocStackNeed)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [finishGrowReallocSpec, finishGrowReallocPoolSpec, canRealloc]
      refine pure_sepConj_elim_left
        fun ⟨hx0, ho24, hx1Ne, hx2, holdNe, hbsOld, holdNew, h1New, hmax, hal16, halNew, hp, hs⟩ => ?_
      have hx1Pos : 1 ≤ rb.x1.toNat := by
        cases h0 : rb.x1.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hx1Ne
        | succ _ => omega
      have hx5Pos : 1 ≤ rb.x5.toNat := by
        cases h0 : rb.x5.toNat with
        | zero => rw [h0, Nat.zero_mul] at h1New; omega
        | succ _ => omega
      have h1Old : 1 ≤ rb.x5.toNat * rb.x1.toNat := Nat.mul_le_mul hx5Pos hx1Pos
      exact pure_sepConj_intro_left
        ⟨hx0, ho24, hx1Ne, hx2, holdNe, hbsOld, h1Old, holdNew,
          Nat.le_trans hmax max_malloc_req_le_pow62_step, hal16, halNew, hmax, hp, hs⟩
        Entails.rfl)
    (fun _ _ => Entails.rfl)
    hpool

/-! ## 2. Step-Indexed `RawVecInner::do_reserve_and_handle` (`u8` Fresh) -/

/-- Non-OOM initial-allocation contract for `RawVecInner::do_reserve_and_handle` (`oldCap = 0`,
    `elem_align = 1#64`, `elem_size = 1#64`), advancing `initHeap k` to `initHeap (k + 1)`. -/
def doReserveFreshU8StepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (k physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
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
    initHeap k physAvail slotsAvail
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
      initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost newCap)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)

#derive_abi_frames doReserveFreshU8StepSpec

theorem do_reserve_fresh_u8_step_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr doReserveU8Atom.id) ctx
      (doReserveFreshU8StepSpec initHeap block selfPtr oldPtr k physAvail slotsAvail allocStackNeed) := by
  let heapOut := fun req =>
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
  let canAlloc := fun req (_align : Nat) =>
    req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail
  have hpool := do_reserve_fresh_pool_atom_ok
    (initHeap k physAvail slotsAvail) heapOut block canAlloc selfPtr oldPtr 1 1 allocStackNeed
    hcode hcode_fg hven_fg hven_shim hven_alloc hshim
    (halloc_pool_of_step initHeap block k physAvail slotsAvail allocStackNeed halloc)
  refine AbiCallOk.conseq
    (spec := doReserveFreshPoolSpec (initHeap k physAvail slotsAvail) heapOut block canAlloc
      selfPtr oldPtr 1 1 allocStackNeed)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [doReserveFreshU8StepSpec, doReserveFreshPoolSpec, canAlloc]
      rw [Pure.rawVecGrowCapGen_eq_u8, Nat.one_mul]
      refine pure_sepConj_elim_left fun ⟨hx0, hs16, hx3, hx4, hmax, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨hx0, hs16, hx3, hx4, Nat.le_refl 1, by omega, Nat.le_refl 1,
          Nat.le_trans hmax max_malloc_req_le_pow62_step, hmax, hp, hs⟩
        Entails.rfl)
    (fun rb _ => by
      dsimp only [doReserveFreshU8StepSpec, doReserveFreshPoolSpec, heapOut]
      rw [Pure.rawVecGrowCapGen_eq_u8, Nat.one_mul]
      exact Entails.rfl)
    hpool

/-! ## 3. Step-Indexed `small_probe_read::<Stdin>` (`origStdin ≠ []`, `initHeap k → initHeap (k + 1)`) -/

def smallProbeReadNonEmptyStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (k physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 256 + allocStackNeed
  pre := fun rb =>
    let n0 := (origStdin.take 32).length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ⌜rb.x0 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin ≠ [] ∧
      Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap k physAvail slotsAvail
  post := fun _ rb' =>
    let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 n0 ∧
        newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧
        newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
      ptsTo newPtr .full chunk ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
      block newPtr cap0 ∗
      stdinStream (origStdin.drop 32) ∗
      initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost cap0)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)

#derive_abi_frames smallProbeReadNonEmptyStepSpec

private theorem abiCallOk_bupd_pre_probe {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s1 s2 : AbiSpec}
    (hstack : s1.stackNeed ≤ s2.stackNeed)
    (hpre : ∀ rb, s2.pre rb ⊢ |==> s1.pre rb)
    (hpost : ∀ rb rb', s1.post rb rb' ⊢ s2.post rb rb')
    (hok : AbiCallOk onExit entry ctx s1) :
    AbiCallOk onExit entry ctx s2 := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.bupd_left
    (Entails.trans (by sep_cancel : _ ⊢ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp s2.stackNeed) ∗ s2.pre rb)
      (Entails.trans (sepConj_mono_right (ctx ∗ regsOwn rb ∗ StackBelow rb.sp s2.stackNeed) (hpre rb))
        (bupd_frame_l _ _))) ?_
  have h1 := hok rb s2.stackNeed hsp hstack
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.mono_pre (by sep_cancel) h1)
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact Entails.trans (by sep_cancel) (hpost rb rb')

private theorem bupd_reclaim_probe48_step (addr : BitVec 64) (chunk : List (BitVec 8))
    (hle : chunk.length ≤ 32) :
    (ptsTo addr .full chunk ∗
     ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
     ptsToUninit (addr + 32#64) 16) ⊢
    |==> ptsToUninit addr 48 := by
  have h1 := ptsTo_uninit_of_full addr chunk
  have h2 : (ptsToUninit addr chunk.length ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length)) =
      ptsToUninit addr 32 := by
    have heq : 32 = chunk.length + (32 - chunk.length) := by omega
    conv => rhs; rw [heq]
    exact (ptsToUninit_add (by omega)).symm
  have h3 : (ptsToUninit addr 32 ∗ ptsToUninit (addr + 32#64) 16) = ptsToUninit addr 48 :=
    (ptsToUninit_add (addr := addr) (m := 32) (n := 16) (by decide)).symm
  refine Entails.trans (sepConj_mono_left _ h1) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  rw [← sepConj_assoc, h2, h3]
  exact Entails.rfl

private theorem take32_bounds_probe_step {bs : List (BitVec 8)} (hne : bs ≠ []) :
    1 ≤ (bs.take 32).length ∧ (bs.take 32).length ≤ 32 := by
  simp only [List.length_take]
  cases bs with
  | nil => exact absurd rfl hne
  | cons _ tl => simp only [List.length_cons]; omega

theorem small_probe_read_nonempty_step_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec origStdin))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadNonEmptyStepSpec initHeap block vecPtr oldPtr origStdin
        k physAvail slotsAvail allocStackNeed) := by
  by_cases horig_nil : origStdin = []
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [smallProbeReadNonEmptyStepSpec]
    refine Reaches.mono_pre
      (by sep_cancel : _ ⊢
        ⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin ≠ [] ∧
          Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (origStdin.take 32).length) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (origStdin.take 32).length) ≤ slotsAvail⌝ ∗ emp) ?_
    exact Reaches.pure_left fun ⟨_, _, hne, _, _⟩ => absurd horig_nil hne
  let chunk := origStdin.take 32
  let n0 := chunk.length
  let cap0 := Pure.rawVecGrowCap 0 n0
  have ⟨hn0_ge1, hn0_le32⟩ := take32_bounds_probe_step horig_nil
  have hchunk_ne : chunk ≠ [] := fun h => by
    have h0 : chunk.length = 0 := by simp [h]
    dsimp only [chunk] at h0
    omega
  have hcap0_max : cap0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    have hle : cap0 ≤ 32 := Pure.rawVecGrowCap_le_of_bounds hn0_le32 (by omega) (by omega)
    have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    omega
  have hva_le64 : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
  let heap1 := initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost cap0)
    (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)
  let readAbi : AbiSpec := {
    stackNeed := 32
    pre := fun rb =>
      ⌜rb.x0 = 0#64 ∧ rb.x2 = 32#64⌝ ∗
      ptsTo rb.x1 .full (List.replicate 32 0#8) ∗
      stdinStream origStdin
    post := fun rb rb' =>
      let m := min rb.x2.toNat MAX_RW_COUNT
      ⌜rb'.x0 = BitVec.ofNat 64 (origStdin.take m).length⌝ ∗
      ptsTo rb.x1 .full (origStdin.take m) ∗
      ptsToUninit (rb.x1 + BitVec.ofNat 64 (origStdin.take m).length)
        (rb.x2.toNat - (origStdin.take m).length) ∗
      stdinStream (origStdin.drop m)
  }
  have hread_abi : AbiCallOk onExit (pl.symAddr "read") ctx readAbi := by
    refine abiCallOk_bupd_pre_probe (s1 := muslStdinReadSpec origStdin) (Nat.le_refl _)
      (fun rb => by
        dsimp only [readAbi, muslStdinReadSpec]
        refine pure_sepConj_elim_left fun ⟨hx0, hx2⟩ => ?_
        have hlen32 : (List.replicate 32 (0#8 : BitVec 8)).length = 32 := by simp
        have hpre_pure : rb.x0.truncate 32 = 0#32 ∧ rb.x2 < syscallErrThreshold ∧
            (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT) := by
          rw [hx0, hx2]
          refine ⟨by decide, by decide, fun h => by cases h⟩
        have hto32 : rb.x2.toNat = 32 := by rw [hx2]; rfl
        rw [hto32]
        have hu : ptsTo rb.x1 .full (List.replicate 32 0#8) ⊢ |==> ptsToUninit rb.x1 32 := by
          simpa [hlen32] using ptsTo_uninit_of_full rb.x1 (List.replicate 32 0#8)
        refine Entails.trans (sepConj_mono_left _ hu) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine bupd_mono ?_
        exact pure_sepConj_intro_left hpre_pure Entails.rfl)
      (fun _ _ => Entails.rfl)
      hread
  let readV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args => match args with
      | [.int .w64 fd, .int .w64 buf, .int .w64 cnt] =>
        ⌜fd = 0#64 ∧ cnt = 32#64⌝ ∗
        ptsTo buf .full (List.replicate 32 0#8) ∗
        stdinStream origStdin
      | _ => ⌜False⌝
    post := fun args rv => match args with
      | [.int .w64 _, .int .w64 buf, .int .w64 cnt] =>
        let m := min cnt.toNat MAX_RW_COUNT
        ⌜rv = [.int .w64 (BitVec.ofNat 64 (origStdin.take m).length)]⌝ ∗
        ptsTo buf .full (origStdin.take m) ∗
        ptsToUninit (buf + BitVec.ofNat 64 (origStdin.take m).length)
          (cnt.toNat - (origStdin.take m).length) ∗
        stdinStream (origStdin.drop m)
      | _ => ⌜False⌝
  }
  let memcpyV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args => match args with
      | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜n.toNat = chunk.length⌝ ∗
        ptsToUninit dst chunk.length ∗
        ptsTo src .full chunk
      | _ => ⌜False⌝
    post := fun args rv => match args with
      | [.int .w64 dst, .int .w64 src, .int .w64 _] =>
        ⌜rv = [.int .w64 dst]⌝ ∗
        ptsTo dst .full chunk ∗
        ptsTo src .full chunk
      | _ => ⌜False⌝
  }
  let resV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 5 0
    pre := fun args =>
      ⌜args = [.int .w64 vecPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0),
               .int .w64 1#64, .int .w64 1#64] ∧
        vecPtr.toNat + 16 ≤ 2 ^ 64 ∧
        Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      initHeap k physAvail slotsAvail
    post := fun args rv => match args with
      | [.int .w64 _, .int .w64 x1, .int .w64 x2, .int .w64 _, .int .w64 _] =>
        let newCap := Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)
        ∃ₛ newPtr : BitVec 64,
          ⌜rv = [] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToUninit newPtr newCap ∗
          block newPtr newCap ∗
          initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost newCap)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)
      | _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = readV4) ∨
      (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ spec = memcpyV4) ∨
      (sym = 2 ∧ cc = ccId_gpr 5 0 ∧ spec = resV4)
    callsInd := fun _ _ _ => False
  }
  have hres_ok := do_reserve_fresh_u8_step_atom_ok initHeap block vecPtr oldPtr
    k physAvail slotsAvail allocStackNeed hcode_res hcode_fg hven_fg hven_shim hven_alloc hshim halloc
  have hLower := stdinSmallProbeRead_lower_l2 (onExit := onExit) (envCtx := envCtx)
    (112 + allocStackNeed) hcode hven_read hven_memcpy hven_res
    (fun spec hcall => by
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 32)
          (flavor := .sysv) rfl (Nat.le_refl _)
          (fun rb => by
            change readV4.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢ readAbi.pre rb
            exact Entails.rfl)
          (fun rb rb' => by
            change readAbi.post rb rb' ⊢
              readV4.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
            dsimp only [readV4, readAbi]
            refine pure_sepConj_elim_left fun hr => ?_
            exact pure_sepConj_intro_left (by rw [hr]) Entails.rfl)
          hread_abi⟩
      · cases h
      · cases h)
    (fun spec hcall => by
      rcases hcall with ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
      · cases h
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
          (flavor := .sysv) rfl (Nat.le_refl _)
          (fun rb => by
            change memcpyV4.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
              (memcpyUninitSpec .full chunk).pre rb
            dsimp only [memcpyV4, memcpyUninitSpec]
            refine pure_sepConj_elim_left fun hn => ?_
            refine Entails.trans
              (sepConj_mono
                (assert_pure_left (ptsToUninit_va_bound (addr := rb.x0) (len := chunk.length) hn0_ge1))
                (assert_pure_left (ptsTo_va_bound (addr := rb.x1) (dq := .full) hchunk_ne))) ?_
            refine Entails.trans (by sep_cancel : _ ⊢
              ⌜rb.x0.toNat + chunk.length ≤ USER_VA_LIMIT⌝ ∗
              ⌜rb.x1.toNat + chunk.length ≤ USER_VA_LIMIT⌝ ∗
              (ptsToUninit rb.x0 chunk.length ∗ ptsTo rb.x1 .full chunk)) ?_
            refine pure_sepConj_elim_left fun hdst => pure_sepConj_elim_left fun hsrc => ?_
            rw [← hn]
            exact pure_sepConj_intro_left
              ⟨rfl, by rw [hn]; exact Nat.le_trans hdst hva_le64,
                by rw [hn]; exact Nat.le_trans hsrc hva_le64⟩
              Entails.rfl)
          (fun rb rb' => by
            change (memcpyUninitSpec .full chunk).post rb rb' ⊢
              memcpyV4.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
            dsimp only [memcpyV4, memcpyUninitSpec]
            refine Entails.trans (by sep_cancel : _ ⊢
              ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full chunk ∗ ptsTo rb.x1 .full chunk)) ?_
            refine pure_sepConj_elim_left fun hr => ?_
            exact pure_sepConj_intro_left (by rw [hr]) Entails.rfl)
          hmemcpy⟩
      · cases h)
    (fun spec hcall => by
      rcases hcall with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · cases h
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc5_0) (stackNeed := 112 + allocStackNeed)
          (flavor := .sysv) rfl (Nat.le_refl _)
          (fun rb => by
            change (⌜([.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
                       .int .w64 rb.x3, .int .w64 rb.x4] : List Val) =
              [.int .w64 vecPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0),
               .int .w64 1#64, .int .w64 1#64] ∧ _⌝ ∗ _) ⊢ _
            refine pure_sepConj_elim_left fun ⟨hargs, hv16, hp, hs⟩ => ?_
            have hx0 : rb.x0 = vecPtr := by have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have hx1 : rb.x1 = 0#64 := by have h := congrArg (fun l => l[1]?) hargs; simpa using h
            have hx2 : rb.x2 = BitVec.ofNat 64 n0 := by
              have h := congrArg (fun l => l[2]?) hargs; simpa using h
            have hx3 : rb.x3 = 1#64 := by have h := congrArg (fun l => l[3]?) hargs; simpa using h
            have hx4 : rb.x4 = 1#64 := by have h := congrArg (fun l => l[4]?) hargs; simpa using h
            have hsum : rb.x1.toNat + rb.x2.toNat = n0 := by
              have hto : (BitVec.ofNat 64 n0).toNat = n0 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [n0, chunk]; omega)]
              rw [hx1, hx2, hto]; exact Nat.zero_add n0
            dsimp only [doReserveFreshU8StepSpec]
            rw [hsum]
            exact pure_sepConj_intro_left ⟨hx0, hv16, hx3, hx4, hcap0_max, hp, hs⟩ Entails.rfl)
          (fun rb rb' => by
            change (doReserveFreshU8StepSpec initHeap block vecPtr oldPtr
                k physAvail slotsAvail allocStackNeed).post rb rb' ⊢
              resV4.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
                .int .w64 rb.x3, .int .w64 rb.x4] []
            dsimp only [doReserveFreshU8StepSpec, resV4]
            refine sepExists_mono fun newPtr => ?_
            refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
            exact pure_sepConj_intro_left ⟨rfl, hne, hal, hva, h64⟩ Entails.rfl)
          hres_ok⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 2
    pre := fun args =>
      ⌜args = [.int .w64 vecPtr] ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      stdinStream origStdin ∗
      initHeap k physAvail slotsAvail
    post := fun _ rets =>
      ∃ₛ newPtr : BitVec 64,
        ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)] ∧
          newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧ newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
        ptsToU64 (vecPtr + 8#64) .full newPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
        ptsTo newPtr .full chunk ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
        block newPtr cap0 ∗
        stdinStream (origStdin.drop 32) ∗
        heap1
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    (v4Spec := v4Spec)
    (show 144 + Nat.max 32 (112 + allocStackNeed) ≤ 256 + allocStackNeed by
      simp only [Nat.max_def]; split <;> omega)
    (fun rb => by
      change (smallProbeReadNonEmptyStepSpec initHeap block vecPtr oldPtr origStdin
          k physAvail slotsAvail allocStackNeed).pre rb ⊢ v4Spec.pre [.int .w64 rb.x0]
      dsimp only [smallProbeReadNonEmptyStepSpec, v4Spec]
      refine pure_sepConj_elim_left fun ⟨hx0, hv24, _, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨by rw [hx0], hv24, hp, hs⟩ Entails.rfl)
    (fun rb rb' => by
      change v4Spec.post [.int .w64 rb.x0] [.int .w64 rb'.x0, .int .w64 rb'.x1] ⊢
        (smallProbeReadNonEmptyStepSpec initHeap block vecPtr oldPtr origStdin
          k physAvail slotsAvail allocStackNeed).post rb rb'
      dsimp only [smallProbeReadNonEmptyStepSpec, v4Spec, heap1, cap0, n0, chunk]
      refine sepExists_mono fun newPtr => ?_
      refine pure_sepConj_elim_left fun ⟨hrv, hne, hal, hva, h64⟩ => ?_
      have hr0 : rb'.x0 = 0#64 := by have h := congrArg (fun l => l[0]?) hrv; simpa using h
      have hr1 : rb'.x1 = BitVec.ofNat 64 (origStdin.take 32).length := by
        have h := congrArg (fun l => l[1]?) hrv; simpa using h
      exact pure_sepConj_intro_left ⟨hr0, hr1, hne, hal, hva, h64⟩ Entails.rfl)
    hLower
    (fun args ab _ => by
      change (v4Spec.pre args ∗ allocaRes stdinSmallProbeRead_l2.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdinSmallProbeRead_l2 ab
          (fun rets => |==> (allocaRes stdinSmallProbeRead_l2.allocas ab ∗ v4Spec.post args rets))
          _ _ args
      dsimp only [v4Spec]
      have halloca : allocaRes stdinSmallProbeRead_l2.allocas ab =
          (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) := rfl
      rw [halloca]
      refine Entails.trans (by sep_cancel :
        ((⌜args = [.int .w64 vecPtr] ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
            Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
          initHeap k physAvail slotsAvail) ∗
         (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp)) ⊢
        ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
        ⌜args = [.int .w64 vecPtr] ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
          Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
        (ptsToUninit (ab 0) 48 ∗ ptsToU64 vecPtr .full 0#64 ∗
         ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
         stdinStream origStdin ∗ initHeap k physAvail slotsAvail ∗ emp)) ?_
      refine pure_sepConj_elim_left fun hab48 => pure_sepConj_elim_left fun ⟨hargs, hv24, hp, hs⟩ => ?_
      subst hargs
      refine stdinSmallProbeRead_nonempty_wp envCtx { tlsBase := 0#64 } ab _ vecPtr oldPtr
        origStdin (initHeap k physAvail slotsAvail) heap1 block emp readV4 memcpyV4 resV4 _ _
        horig_nil
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (by
          change _ ⊢ ⌜(0#64 : BitVec 64) = 0#64 ∧ (32#64 : BitVec 64) = 32#64⌝ ∗ _
          exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl)
        (fun rv => by
          change (⌜rv = [.int .w64 (BitVec.ofNat 64 (origStdin.take (min (32#64 : BitVec 64).toNat MAX_RW_COUNT)).length)]⌝ ∗
            ptsTo (ab 0) .full (origStdin.take (min (32#64 : BitVec 64).toNat MAX_RW_COUNT)) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (origStdin.take (min (32#64 : BitVec 64).toNat MAX_RW_COUNT)).length)
              ((32#64 : BitVec 64).toNat - (origStdin.take (min (32#64 : BitVec 64).toNat MAX_RW_COUNT)).length) ∗
            stdinStream (origStdin.drop (min (32#64 : BitVec 64).toNat MAX_RW_COUNT))) ⊢ _
          have hmin32 : min (32#64 : BitVec 64).toNat MAX_RW_COUNT = 32 := by decide
          have hto32 : (32#64 : BitVec 64).toNat = 32 := rfl
          rw [hmin32, hto32]
          exact Entails.rfl)
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        (by
          dsimp only [resV4]
          exact pure_sepConj_intro_left ⟨rfl, by omega, hp, hs⟩ Entails.rfl)
        (fun rv => by
          have hsum : (0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat =
              (origStdin.take 32).length := by
            have hto : (BitVec.ofNat 64 (origStdin.take 32).length).toNat = (origStdin.take 32).length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hto]; exact Nat.zero_add _
          change (∃ₛ newPtr : BitVec 64,
            ⌜rv = [] ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + Pure.rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat) ≤ USER_VA_LIMIT ∧
              newPtr.toNat + Pure.rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat) ≤ 2 ^ 64⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 (Pure.rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat))) ∗
            ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr (Pure.rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat)) ∗
            block newPtr (Pure.rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat)) ∗
            initHeap (k + 1)
              (physAvail - Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat)))
              (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 (origStdin.take 32).length).toNat)))) ⊢ _
          rw [hsum]
          exact Entails.rfl)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (fun newPtr => by
          change _ ⊢ ⌜(BitVec.ofNat 64 (origStdin.take 32).length).toNat = chunk.length⌝ ∗ _
          have hto : (BitVec.ofNat 64 (origStdin.take 32).length).toNat = (origStdin.take 32).length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact pure_sepConj_intro_left hto Entails.rfl)
        (fun newPtr rv => by
          change (⌜rv = [.int .w64 newPtr]⌝ ∗ ptsTo newPtr .full chunk ∗ ptsTo (ab 0) .full chunk) ⊢ _
          exact Entails.rfl)
        (fun newPtr hne hal hva h64 => by
          change _ ⊢ |==> ((⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) ∗ _)
          have hrec := bupd_reclaim_probe48_step (ab 0) chunk hn0_le32
          let restPost : SepProp :=
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
            ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
            ptsTo newPtr .full chunk ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
            block newPtr cap0 ∗
            stdinStream (origStdin.drop 32) ∗
            heap1
          refine Entails.trans (by dsimp only [restPost]; sep_cancel : _ ⊢
            (ptsTo (ab 0) .full chunk ∗
             ptsToUninit (ab 0 + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
             ptsToUninit (ab 0 + 32#64) 16) ∗ restPost) ?_
          refine Entails.trans (sepConj_mono_left restPost hrec) ?_
          refine Entails.trans (bupd_frame_r _ restPost) ?_
          refine bupd_mono ?_
          have hex : restPost ⊢
              (∃ₛ p : BitVec 64,
                ⌜[Val.int .w64 0#64, Val.int .w64 (BitVec.ofNat 64 n0)] =
                  [Val.int .w64 0#64, Val.int .w64 (BitVec.ofNat 64 n0)] ∧
                  p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
                  p.toNat + cap0 ≤ USER_VA_LIMIT ∧ p.toNat + cap0 ≤ 2 ^ 64⌝ ∗
                ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
                ptsToU64 (vecPtr + 8#64) .full p ∗
                ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
                ptsTo p .full chunk ∗
                ptsToUninit (p + BitVec.ofNat 64 n0) (cap0 - n0) ∗
                block p cap0 ∗
                stdinStream (origStdin.drop 32) ∗
                heap1) := by
            refine Entails.trans ?_ (sepExists_intro _ newPtr)
            exact pure_sepConj_intro_left ⟨rfl, hne, hal, hva, h64⟩ Entails.rfl
          refine Entails.trans (sepConj_mono_right (ptsToUninit (ab 0) 48) hex) ?_
          refine Entails.trans (pure_sepConj_intro_left hab48 Entails.rfl) ?_
          sep_cancel))

end VerifiedLibraries.RustStd

end