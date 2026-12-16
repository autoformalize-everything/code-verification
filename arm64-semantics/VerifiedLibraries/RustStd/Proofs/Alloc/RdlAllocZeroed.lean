/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroedV4

/-!
# Zeroed Default Allocator Shim & Crate-Local Shim Lifters (`VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed`)

Verifies `_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed` (`__rdl_alloc_zeroed`) and exports
reusable crate-local allocator-shim lifting helpers:
1. Standard zeroed-allocation `AbiSpec`s (`callocCustomSpec`, `callocNonOomSpec`,
   `posixMemalignCustomSpec`, `posixMemalignNonOomSpec`, `rdlAllocZeroedSpec`,
   `rdlAllocZeroedAnyAlign16Spec`) with `FrameX16` and `FrameX30` proofs,
2. Generic `calloc` -> `__rdl_alloc_zeroed` lifting (`rdl_alloc_zeroed_lift_atom_ok`,
   `rdl_alloc_zeroed_lift_sym_ok`, `rdl_alloc_zeroed_of_callocCustom_ok`), standard
   `@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed"]` (`rdl_alloc_zeroed_sym_ok`),
   and full `align ∈ {1, 2, 4, 8, 16}` verification across both the `0x00..0x38` `calloc` fast path
   and the `0x3c..0x8c` `posix_memalign` + `memset` path (`rdl_alloc_zeroed_any_align16_sym_ok`),
3. Crate-local 4-byte allocator-shim lifters (`alloc_shim_tail_jump26_ok`,
   `rust_no_alloc_shim_atom_ok`, `rust_alloc_zeroed_shim_ok`, `rust_alloc_shim_ok`,
   `rust_dealloc_shim_ok`, `rust_dealloc_block_shim_ok`, `rust_realloc_shim_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Standard Symbol Abbreviations & Zeroed-Allocation `AbiSpec`s -/

/-- Mangled symbol name for `__rdl_alloc`. -/
abbrev rdlAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc"

/-- Mangled symbol name for `__rdl_dealloc`. -/
abbrev rdlDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc"

/-- Mangled symbol name for `__rdl_realloc`. -/
abbrev rdlReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc"

/-- Mangled symbol name for `__rdl_alloc_zeroed`. -/
abbrev rdlAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed"

/-- Mangled symbol name for crate-generated `___rust_alloc`. -/
abbrev rustAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"

/-- Mangled symbol name for crate-generated `___rust_dealloc`. -/
abbrev rustDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"

/-- Mangled symbol name for crate-generated `___rust_realloc`. -/
abbrev rustReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"

/-- Mangled symbol name for crate-generated `___rust_alloc_zeroed`. -/
abbrev rustAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"

/-- Mangled symbol name for crate-generated `___rust_no_alloc_shim_is_unstable_v2`. -/
abbrev rustNoAllocShimSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"

/-- Custom AAPCS64 `calloc(nmemb, sz)` contract parameterized by arbitrary `heapPre`
    (reading `nmemb := rb.x0.toNat`, `sz := rb.x1.toNat`) and `heapPost`
    (reading `nmemb := rb.x0.toNat`, `sz := rb.x1.toNat`, `ptr := rb'.x0`). -/
@[expose] def callocCustomSpec (stackNeed : Nat)
    (heapPre : Nat → Nat → SepProp)
    (heapPost : Nat → Nat → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => heapPre rb.x0.toNat rb.x1.toNat
  post := fun rb rb' => heapPost rb.x0.toNat rb.x1.toNat rb'.x0

#derive_abi_frames callocCustomSpec

/-- Non-OOM AAPCS64 `calloc(nmemb, sz)` contract returning a 16-byte-aligned zero-filled buffer
    of `total := nmemb * sz` bytes (`1 ≤ total ≤ maxReq`). -/
@[expose] def callocNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧
      total ≤ maxReq ∧
      Mallocng.Pure.mallocPhysCost total ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + total ≤ USER_VA_LIMIT ∧
      ptr.toNat + total ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate total 0#8) ∗
    block ptr total ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost total)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost total)

#derive_abi_frames callocNonOomSpec

/-- Custom non-OOM `posix_memalign(memptr, align, req)` contract writing a non-null pointer `ptr`
    (`ptr.toNat + req ≤ 2 ^ 64`) into `*memptr` (`rb.x0`) and returning `0#32` in `w0`. -/
@[expose] def posixMemalignCustomSpec (stackNeed : Nat)
    (heapPre : Nat → Nat → SepProp)
    (heapPost : Nat → Nat → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 rb.x0 .full 0#64 ∗
    heapPre rb.x1.toNat rb.x2.toNat
  post := fun rb rb' =>
    let align := rb.x1.toNat
    let req := rb.x2.toNat
    ∃ₛ ptr : BitVec 64,
      ⌜rb'.x0.truncate 32 = 0#32 ∧ ptr ≠ 0#64 ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 rb.x0 .full ptr ∗
      ptsToUninit ptr req ∗
      heapPost align req ptr

#derive_abi_frames posixMemalignCustomSpec

/-- Non-OOM AAPCS64 `posix_memalign(memptr, align, req)` contract for `align ∈ {8, 16}`, writing a
    16-byte-aligned fresh buffer of `req` uninitialized bytes into `*memptr` and returning `0`. -/
@[expose] def posixMemalignNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec :=
  posixMemalignCustomSpec stackNeed
    (fun align req =>
      ⌜(align = 8 ∨ align = 16) ∧
        1 ≤ req ∧
        req ≤ maxReq ∧
        Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (fun _align req ptr =>
      ⌜ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT⌝ ∗
      block ptr req ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost req)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost req))

#derive_abi_frames posixMemalignNonOomSpec

/-- Non-OOM contract for `__rdl_alloc_zeroed(size, align)` / `__rust_alloc_zeroed(size, align)`
    on the `align ≤ 16 ∧ align ≤ size` fast path delegating to `calloc(size, 1)`. -/
@[expose] def rdlAllocZeroedSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ req ∧
      Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate req 0#8) ∗
    block ptr req ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames rdlAllocZeroedSpec

/-- Non-OOM contract for `__rdl_alloc_zeroed(size, align)` / `__rust_alloc_zeroed(size, align)`
    across all power-of-two alignments `align ∈ {1, 2, 4, 8, 16}`, covering both `align ≤ size`
    (`calloc`) and `1 ≤ size < align` (`posix_memalign` + `memset`). -/
@[expose] def rdlAllocZeroedAnyAlign16Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ maxReq ∧
      (align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
      Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate req 0#8) ∗
    block ptr req ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames rdlAllocZeroedAnyAlign16Spec

/-! ## 2. `_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed` Verification -/

attribute [local simp]
  posixMemalignCustomSpec_frameX16 posixMemalignCustomSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30

/-- Lift any `AbiCallOk` on `pl.symAddr "calloc"` whose `pre`/`post` depend on entry registers
    only through `(rb.x0, rb.x1)` across `rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom`
    on the `align ≤ 16 ∧ align ≤ req` fast path (`0x00..0x38`, `48`-byte prologue frame). -/
theorem rdl_alloc_zeroed_lift_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {callocSpec rustSpec : AbiSpec}
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hneed48 : 48 ≤ rustSpec.stackNeed)
    (hneedCalloc : callocSpec.stackNeed ≤ rustSpec.stackNeed)
    (hcalloc_pre_x01 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 →
      callocSpec.pre rb1 = callocSpec.pre rb2)
    (hcalloc_post_x01 : ∀ rb1 rb2 rb' : MachineRegs, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 →
      callocSpec.post rb1 rb' = callocSpec.post rb2 rb')
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢
        ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗
        callocSpec.pre { rb with x1 := 1#64 })
    (hpost : ∀ rb rb' : MachineRegs,
      callocSpec.post { rb with x1 := 1#64 } rb' ⊢ rustSpec.post rb rb')
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx callocSpec) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
      ctx rustSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
  apply Reaches.assert_pure (φ := rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat) (by sep_frame)
  rintro ⟨halign16, halignReq⟩
  have hpure_drop :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp rustSpec.stackNeed ∗
        (⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗
          callocSpec.pre { rb with x1 := 1#64 })) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp rustSpec.stackNeed ∗
        callocSpec.pre { rb with x1 := 1#64 }) := by
    sep_cancel
  refine Reaches.mono_pre hpure_drop ?_
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      sym_stack_free
      have hrel :
          relocSiteAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.relocs 0x38 =
            some { offset := 0x38, kind := .jump26, target := .sym "calloc" false, addend := 0 } := by
        decide
      have htgt :
          pl.callTarget rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38
              (.sym "calloc" false) =
            pl.symAddr "calloc" := by
        rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]; rfl
      let rbMid : MachineRegs :=
        { rb with
          x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)
          pstate := subPState rb.x1 rb.x0
          simd :=
            { v0 := rb.simd.v0, v1 := rb.simd.v1, v2 := rb.simd.v2, v3 := rb.simd.v3
              v4 := rb.simd.v4, v5 := rb.simd.v5, v6 := rb.simd.v6, v7 := rb.simd.v7
              v8 := rb.simd.v8, v9 := rb.simd.v9, v10 := rb.simd.v10, v11 := rb.simd.v11
              v12 := rb.simd.v12, v13 := rb.simd.v13, v14 := rb.simd.v14, v15 := rb.simd.v15
              v16 := rb.simd.v16, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19
              v20 := rb.simd.v20, v21 := rb.simd.v21, v22 := rb.simd.v22, v23 := rb.simd.v23
              v24 := rb.simd.v24, v25 := rb.simd.v25, v26 := rb.simd.v26, v27 := rb.simd.v27
              v28 := rb.simd.v28, v29 := rb.simd.v29, v30 := rb.simd.v30, v31 := rb.simd.v31 } }
      have hpre_eq : callocSpec.pre { rb with x1 := 1#64 } = callocSpec.pre rbMid :=
        hcalloc_pre_x01 { rb with x1 := 1#64 } rbMid rfl rfl
      have hcs0 : CalleeSavedPreserved rb rbMid := by
        constructor <;> rfl
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbMid ∗ StackBelow rbMid.sp rustSpec.stackNeed ∗
          callocSpec.pre rbMid ∗ emp)
        (by
          rw [← hpre_eq]
          change _ ⊢
            ctx ∗ regsOwn rbMid ∗ StackBelow rb.sp rustSpec.stackNeed ∗
              callocSpec.pre { rb with x1 := 1#64 } ∗ emp
          sep_cancel) ?_
      refine step_atom_tail_jump26_conseq hrdl hrel (by decide) (by decide) (by rfl)
        (by decide) (by decide) rfl hcs0 hsp hneedCalloc (by rw [htgt]; exact hcalloc) ?_
      intro rb' _hcs'
      rw [← hcalloc_post_x01 { rb with x1 := 1#64 } rbMid rb' rfl rfl]
      change (StackBelow rb.sp rustSpec.stackNeed ∗
          callocSpec.post { rb with x1 := 1#64 } rb' ∗ emp) ⊢
        (StackBelow rb.sp rustSpec.stackNeed ∗ rustSpec.post rb rb')
      refine Entails.trans ?_ (sepConj_mono_right _ (hpost rb rb'))
      sep_cancel

/-- Symbol-addressed companion to `rdl_alloc_zeroed_lift_atom_ok`. -/
theorem rdl_alloc_zeroed_lift_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {callocSpec rustSpec : AbiSpec}
    (hsym : pl.symAddr rdlAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hneed48 : 48 ≤ rustSpec.stackNeed)
    (hneedCalloc : callocSpec.stackNeed ≤ rustSpec.stackNeed)
    (hcalloc_pre_x01 : ∀ rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 →
      callocSpec.pre rb1 = callocSpec.pre rb2)
    (hcalloc_post_x01 : ∀ rb1 rb2 rb' : MachineRegs, rb1.x0 = rb2.x0 → rb1.x1 = rb2.x1 →
      callocSpec.post rb1 rb' = callocSpec.post rb2 rb')
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢
        ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗
        callocSpec.pre { rb with x1 := 1#64 })
    (hpost : ∀ rb rb' : MachineRegs,
      callocSpec.post { rb with x1 := 1#64 } rb' ⊢ rustSpec.post rb rb')
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx callocSpec) :
    AbiCallOk onExit (pl.symAddr rdlAllocZeroedSym) ctx rustSpec := by
  rw [hsym]
  exact rdl_alloc_zeroed_lift_atom_ok hrdl hven hneed48 hneedCalloc
    hcalloc_pre_x01 hcalloc_post_x01 hpre hpost hcalloc

/-- Private V4 fast-path lifter (`align ≤ 16 ∧ align ≤ req`) for `__rdl_alloc_zeroed` via
    `rdlAllocZeroedFast_lower_l2` (`NoTpidr` + `WithTailBounds`). -/
private theorem rdl_alloc_zeroed_fast_v4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {callocStack : Nat} {heapPre : Nat → Nat → SepProp}
    {heapPost : Nat → Nat → BitVec 64 → SepProp}
    {rustSpec : AbiSpec}
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hneed : Nat.max 48 callocStack ≤ rustSpec.stackNeed)
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢ ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ heapPre rb.x0.toNat 1)
    (hpost : ∀ rb rb' : MachineRegs, heapPost rb.x0.toNat 1 rb'.x0 ⊢ rustSpec.post rb rb')
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocCustomSpec callocStack heapPre heapPost)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
      ctx rustSpec := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.V4.Tactics VerifiedLibraries.RustStd.AllocV4 in
  let callocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [v0, v1] =>
          match v0, v1 with
          | .int .w64 nmemb, .int .w64 sz => heapPre nmemb.toNat sz.toNat
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 nmemb, .int .w64 sz], [.int .w64 ptr] =>
            heapPost nmemb.toNat sz.toNat ptr
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 2 1 ∧ spec = callocV4
      callsInd := fun _ _ _ => False }
  have hCallocFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "calloc")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 callocStack .sysv) callocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := callocStack)
      (callConvToCallSig?_cc2_1 callocStack .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hcalloc
  have hLower := rdlAllocZeroedFast_lower_l2 (envCtx := envCtx) callocStack hrdl hven
    (fun spec ⟨_, _, hEq⟩ => hEq ▸ hCallocFn)
  intro rb cap hsp hcap
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [.int .w64 ptr] => heapPost rb.x0.toNat 1 ptr
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp (Nat.le_trans hneed hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    refine Entails.trans (sepConj_mono_left _ (hpre rb)) ?_
    dsimp only [allocaRes, rdlAllocZeroedFast_l2, wpFnTerm]
    change ((⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ heapPre rb.x0.toNat 1) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } rdlAllocZeroedFast_l2 ab _ _ _ 0
        [.int .w64 rb.x0, .int .w64 rb.x1]
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    refine pure_sepConj_elim_left fun ⟨halign16, halignReq⟩ => ?_
    have h16 : (16#64 : BitVec 64).ult rb.x1 = false := by rw [BitVec.ult]; simp; omega
    have hReq : rb.x0.ult rb.x1 = false := by rw [BitVec.ult]; simp; omega
    wp_erased_steps
    simp only [BitVec.zero_or]
    wp_erased_steps
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := callocV4) (F := emp)
      ⟨rfl, rfl, rfl⟩ ?_ ?_
    · simp only [callocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or]
      exact Entails.of_eq (sepConj_emp _).symm
    · intro retVals
      rcases retVals with _ | ⟨r0, _ | _⟩
      · simp only [callocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map]
        exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      · cases r0 with
        | int rw ptr => cases rw with
          | w64 =>
            simp only [callocV4, postV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or]
            refine Entails.trans (sepConj_elim_left _ _) ?_
            exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
          | _ =>
            simp only [callocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, List.map]
            exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        | _ =>
          simp only [callocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, List.map]
          exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      · simp only [callocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map]
        exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact hpost rb rb'

/-- Turnkey specialization of `rdl_alloc_zeroed_lift_atom_ok` for `callocCustomSpec`. -/
theorem rdl_alloc_zeroed_of_callocCustom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {callocStack : Nat} {heapPre : Nat → Nat → SepProp}
    {heapPost : Nat → Nat → BitVec 64 → SepProp}
    {rustSpec : AbiSpec}
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hneed : Nat.max 48 callocStack ≤ rustSpec.stackNeed)
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢ ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ heapPre rb.x0.toNat 1)
    (hpost : ∀ rb rb' : MachineRegs, heapPost rb.x0.toNat 1 rb'.x0 ⊢ rustSpec.post rb rb')
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocCustomSpec callocStack heapPre heapPost)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
      ctx rustSpec :=
  rdl_alloc_zeroed_fast_v4_ok hrdl hven hneed hpre hpost hcalloc

/-- Atom-level verification of `rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom` against
    `rdlAllocZeroedSpec` over any `callocNonOomSpec` provider. -/
theorem rdl_alloc_zeroed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)) := by
  refine rdl_alloc_zeroed_fast_v4_ok (callocStack := callocStack)
    (heapPre := fun nmemb sz =>
      let total := nmemb * sz
      ⌜1 ≤ total ∧ total ≤ maxReq ∧
        Mallocng.Pure.mallocPhysCost total ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (heapPost := fun nmemb sz ptr =>
      let total := nmemb * sz
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      block ptr total ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost total)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost total))
    hrdl hven (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hcalloc
  · dsimp only [rdlAllocZeroedSpec]
    simp only [Nat.mul_one]
    refine pure_sepConj_elim_left fun ⟨h1, hmax, hal16, halReq, hphys, hslots⟩ => ?_
    exact pure_sepConj_intro_left ⟨hal16, halReq⟩
      (pure_sepConj_intro_left ⟨h1, hmax, hphys, hslots⟩ Entails.rfl)
  · dsimp only [rdlAllocZeroedSpec]
    simp only [Nat.mul_one]
    exact Entails.rfl

/-- `@[fn_spec]` contract for `_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed`. -/
@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed"]
theorem rdl_alloc_zeroed_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed") ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)) := by
  rw [hsym]
  exact rdl_alloc_zeroed_atom_ok heap block maxReq physAvail slotsAvail callocStack
    hrdl hven hcalloc

/-- Private V4 slow-path proof (`req < align`, `align ∈ {1, 2, 4, 8, 16}`) of `__rdl_alloc_zeroed`
    via `rdlAllocZeroedSlow_lower_l2` (`posix_memalign` + `memset`, `NoTpidr` + `LiveVeneers`). -/
private theorem rdl_alloc_zeroed_slow_v4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail posixStack : Nat)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven54 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x54 = none)
    (hven78 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x78 = none)
    (hposix : AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec heap block maxReq physAvail slotsAvail posixStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id) ctx
      { stackNeed := 48 + posixStack
        pre := fun rb =>
          let req := rb.x0.toNat
          let align := rb.x1.toNat
          ⌜1 ≤ req ∧ req ≤ maxReq ∧
            (align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
            req < align ∧
            Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
        post := (rdlAllocZeroedAnyAlign16Spec heap block maxReq physAvail slotsAvail 0).post } := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.V4.Tactics VerifiedLibraries.RustStd.AllocV4 in
  let pmV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [v0, v1, v2] =>
          match v0, v1, v2 with
          | .int .w64 memptr, .int .w64 alignBv, .int .w64 reqBv =>
            let align := alignBv.toNat
            let req := reqBv.toNat
            ⌜memptr ≠ 0#64 ∧ memptr.toNat % 8 = 0 ∧ memptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsToU64 memptr .full 0#64 ∗
            ⌜(align = 8 ∨ align = 16) ∧ 1 ≤ req ∧ req ≤ maxReq ∧
              Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
            heap physAvail slotsAvail
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 memptr, .int .w64 _, .int .w64 reqBv], .int .w64 retBv =>
            let req := reqBv.toNat
            ∃ₛ ptr : BitVec 64,
              ⌜retBv.truncate 32 = 0#32 ∧ ptr ≠ 0#64 ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
              ptsToU64 memptr .full ptr ∗
              ptsToUninit ptr req ∗
              ⌜ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT⌝ ∗
              block ptr req ∗
              heap (physAvail - Mallocng.Pure.mallocPhysCost req)
                (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let msV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [v0, v1, v2] =>
          match v0, v1, v2 with
          | .int .w64 dst, .int .w64 _, .int .w64 nBv =>
            ⌜dst.toNat + nBv.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst nBv.toNat
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 dst, .int .w64 val, .int .w64 nBv], .int .w64 retBv =>
            ⌜retBv = dst⌝ ∗ ptsTo dst .full (List.replicate nBv.toNat (val.truncate 8))
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let slowV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [v0, v1] =>
          match v0, v1 with
          | .int .w64 reqBv, .int .w64 alignBv =>
            let req := reqBv.toNat
            let align := alignBv.toNat
            ⌜1 ≤ req ∧ req ≤ maxReq ∧
              (align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
              req < align ∧
              Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
            heap physAvail slotsAvail
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 reqBv, .int .w64 _], [.int .w64 ptr] =>
            let req := reqBv.toNat
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
            ptsTo ptr .full (List.replicate req 0#8) ∗
            block ptr req ∗
            heap (physAvail - Mallocng.Pure.mallocPhysCost req)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 3 1 ∧ spec = pmV4) ∨
        (sym = 1 ∧ ccId = ccId_gpr 3 1 ∧ spec = msV4)
      callsInd := fun _ _ _ => False }
  have hPmFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "posix_memalign")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 posixStack .sysv) pmV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := posixStack)
      (callConvToCallSig?_cc3_1 posixStack .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hposix
  have hMsFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "memset")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) msV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
      (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl)
      (fun rb rb' => by
        change memsetUninitSpec.post rb rb' ⊢
          ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8))
        dsimp only [memsetUninitSpec]
        sep_perm) hmemset
  have hLower := rdlAllocZeroedSlow_lower_l2 (envCtx := envCtx) posixStack 0 hrdl hven54 hven78
    (fun spec h => by rcases h with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩; exact hPmFn; cases h0)
    (fun spec h => by rcases h with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩; cases h0; exact hMsFn)
  have hStackEq : 48 + Nat.max posixStack 0 = 48 + posixStack := by simp
  refine abiCallOk_of_v4_noTpidrWith (v4Spec := slowV4)
    (by rw [hStackEq]; exact Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun args ab hAb => ?_)
  have hAlloca : allocaRes rdlAllocZeroedSlow_l2.allocas ab = allocaResAux 0 [{ size := 8 }] ab := rfl
  have hEntry : rdlAllocZeroedSlow_l2.entry = 0 := rfl
  dsimp only [wpFnTerm]
  rw [hAlloca, hEntry]
  dsimp only [slowV4, allocaResAux]
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · cases v0 with
    | int w0 reqBv => cases w0 with
      | w64 =>
        cases v1 with
        | int w1 alignBv => cases w1 with
          | w64 =>
            obtain ⟨sp0, hsp0, rfl⟩ := hAb
            have hab0_eq :
                frameChunksAb sp0 48 rdlAllocZeroedSlow_chunks 0 = sp0 + BitVec.ofInt 64 (-40) := by
              rfl
            have hab0_mod16 : (frameChunksAb sp0 48 rdlAllocZeroedSlow_chunks 0).toNat % 16 = 8 := by
              have h40 : (BitVec.ofInt 64 (-40)).toNat = 2 ^ 64 - 40 := by decide
              rw [hab0_eq, BitVec.toNat_add, h40]
              omega
            have hab0_nz : frameChunksAb sp0 48 rdlAllocZeroedSlow_chunks 0 ≠ 0#64 := by
              intro h0
              have := congrArg BitVec.toNat h0
              rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at this
              omega
            have hab0_mod8 : (frameChunksAb sp0 48 rdlAllocZeroedSlow_chunks 0).toNat % 8 = 0 := by
              omega
            let ab0 := frameChunksAb sp0 48 rdlAllocZeroedSlow_chunks 0
            dsimp only []
            refine Entails.trans
              (by sep_perm : _ ⊢
                ⌜1 ≤ reqBv.toNat ∧ reqBv.toNat ≤ maxReq ∧
                  (alignBv.toNat = 1 ∨ alignBv.toNat = 2 ∨ alignBv.toNat = 4 ∨
                    alignBv.toNat = 8 ∨ alignBv.toNat = 16) ∧
                  reqBv.toNat < alignBv.toNat ∧
                  Mallocng.Pure.mallocPhysCost reqBv.toNat ≤ physAvail ∧
                  Mallocng.Pure.mallocSlotsCost reqBv.toNat ≤ slotsAvail⌝ ∗
                ⌜ab0.toNat + 8 ≤ 2 ^ 64⌝ ∗
                ptsToUninit ab0 8 ∗ heap physAvail slotsAvail) ?_
            refine pure_sepConj_elim_left fun ⟨hreq1, hreqMax, halignMem, hlt, hphys, hslots⟩ => ?_
            refine pure_sepConj_elim_left fun hab0_bnd => ?_
            have h16 : (16#64 : BitVec 64).ult alignBv = false := by
              rw [BitVec.ult]; simp; omega
            have hltBv : reqBv.ult alignBv = true := by
              rw [BitVec.ult]; simp; omega
            -- Block 0 -> Block 1 -> Block 3
            wp_erased_enter; wp_erased_pure
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
            simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
              BitVec.zero_or, h16, Bool.false_eq_true, ↓reduceIte]
            wp_erased_enter; wp_erased_pure
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
            simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
              hltBv, ↓reduceIte]
            wp_erased_enter
            wp_erased_pure
            -- Store 0#64 into ab0
            change (ptsToUninit ab0 MemW.w64.bytes ∗ heap physAvail slotsAvail) ⊢ _
            refine wpOps_store_uninit_erased (A := arm64V4Arch)
              (by simp [envGet, ab0]) ?_
            have halign8or16 :
                (if (8#64 : BitVec 64).ult alignBv then alignBv else 8#64).toNat = 8 ∨
                (if (8#64 : BitVec 64).ult alignBv then alignBv else 8#64).toNat = 16 := by
              by_cases h8 : (8#64 : BitVec 64).ult alignBv = true
              · simp only [h8, ↓reduceIte]
                rw [BitVec.ult] at h8; simp at h8; exact Or.inr (by omega)
              · simp only [Bool.not_eq_true] at h8
                simp only [h8, Bool.false_eq_true, ↓reduceIte]
                exact Or.inl rfl
            simp only [BitVec.zero_or]
            refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } _
              (fun out _ => onExit out) (spec := pmV4) (F := emp)
              (Or.inl ⟨rfl, rfl, rfl⟩) ?_ fun retVals => ?_
            · simp only [pmV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map]
              refine Entails.trans ?_ (Entails.of_eq (sepConj_emp _).symm)
              refine pure_sepConj_intro_left ⟨hab0_nz, hab0_mod8, hab0_bnd⟩ ?_
              change ptsToU64 (frameChunksAb sp0 48 rdlAllocZeroedSlow_chunks 0) .full 0#64 ∗
                heap physAvail slotsAvail ⊢ _
              exact sepConj_mono_right _
                (pure_sepConj_intro_left ⟨halign8or16, hreq1, hreqMax, hphys, hslots⟩ Entails.rfl)
            rcases retVals with _ | ⟨r0, _ | _⟩
            · dsimp only [pmV4]
              exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            · cases r0 with
              | int rw retBv => cases rw with
                | w64 =>
                  simp only [pmV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, List.map, List.reverse_cons,
                    List.reverse_nil, List.nil_append, List.cons_append]
                  refine Entails.trans (sepConj_elim_left _ _) ?_
                  refine sepExists_elim fun ptr => ?_
                  refine pure_sepConj_elim_left fun ⟨hret0, hptr_nz, hptr_64⟩ => ?_
                  refine Entails.trans (by sep_perm : _ ⊢
                    ⌜ptr.toNat % 16 = 0 ∧ ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT⌝ ∗
                    ptsToU64 ab0 .full ptr ∗ ptsToUninit ptr reqBv.toNat ∗
                    block ptr reqBv.toNat ∗
                    heap (physAvail - Mallocng.Pure.mallocPhysCost reqBv.toNat)
                      (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBv.toNat)) ?_
                  refine pure_sepConj_elim_left fun ⟨hptr_al, hptr_va⟩ => ?_
                  have hret_ne : (retBv.truncate 32 != 0#32) = false := by rw [hret0]; rfl
                  have hptr_eq0 : (ptr == 0#64) = false := beq_eq_false_iff_ne.mpr hptr_nz
                  wp_erased_pure
                  refine wpOps_nil_erased (A := arm64V4Arch) ?_
                  refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
                  simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
                    hret_ne, Bool.false_eq_true, ↓reduceIte]
                  -- Block 4: load ptr from ab0 via Shallow `MemState`
                  wp_erased_enter
                  wp_erased_pure
                  let stSlot := memStateSingleMut ab0 (leBytes64 ptr)
                  have hStSlot : (ptsToU64 ab0 .full ptr ∗ ptsToUninit ptr reqBv.toNat ∗
                      block ptr reqBv.toNat ∗
                      heap (physAvail - Mallocng.Pure.mallocPhysCost reqBv.toNat)
                        (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBv.toNat)) =
                      Shallow.interp (L := arm64V4Arch.logic) stSlot ∗
                        (ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗
                          heap (physAvail - Mallocng.Pure.mallocPhysCost reqBv.toNat)
                            (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBv.toNat)) := by
                    rw [memStateSingleMut_interp_eq]; rfl
                  rw [hStSlot]
                  refine wpOps_cons_load_shallow_off_erased (st := stSlot) (oid := 0) (off := 0)
                    rfl (by simpa [Extent.NoWrap, leBytes64] using hab0_bnd)
                    (memStateSingleMut_wellSized ab0 (leBytes64 ptr))
                    (by simp [envGet, ab0]) (by simp [MemW.bytes, leBytes64]) ?_
                  rw [loadVal_w64_eq (v := ptr) (by simp [stSlot, MemState.readSlice, memStateSingleMut, memStateOfEntries, MemW.bytes, leBytes64])]
                  rw [← hStSlot]
                  wp_erased_pure
                  refine wpOps_nil_erased (A := arm64V4Arch) ?_
                  refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
                  simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
                    hptr_eq0, Bool.false_eq_true, ↓reduceIte]
                  -- Block 5: call memset(ptr, 0, reqBv), br 6 [ptr]
                  wp_erased_enter
                  wp_erased_pure
                  simp only [BitVec.zero_or]
                  refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } _
                    (fun out _ => onExit out) (spec := msV4)
                    (F := ptsToU64 ab0 .full ptr ∗ block ptr reqBv.toNat ∗
                      heap (physAvail - Mallocng.Pure.mallocPhysCost reqBv.toNat)
                        (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBv.toNat))
                    (Or.inr ⟨rfl, rfl, rfl⟩) ?_ fun msRets => ?_
                  · simp only [msV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                      List.getElem?_cons_succ, Option.getD_some, List.map]
                    refine Entails.trans
                      (by sep_perm : _ ⊢ ptsToUninit ptr reqBv.toNat ∗
                        (ptsToU64 ab0 .full ptr ∗ block ptr reqBv.toNat ∗
                          heap (physAvail - Mallocng.Pure.mallocPhysCost reqBv.toNat)
                            (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBv.toNat))) ?_
                    exact sepConj_mono_left _ (pure_sepConj_intro_left hptr_64 Entails.rfl)
                  rcases msRets with _ | ⟨mr0, _ | _⟩
                  · dsimp only [msV4]
                    exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                  · cases mr0 with
                    | int mrw mrPtr => cases mrw with
                      | w64 =>
                        simp only [msV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                          List.getElem?_cons_succ, Option.getD_some, List.map, List.reverse_cons,
                          List.reverse_nil, List.nil_append, List.cons_append]
                        change ((⌜mrPtr = ptr⌝ ∗ _) ∗ _) ⊢ _
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun _ => ?_
                        wp_erased_pure
                        refine wpOps_nil_erased (A := arm64V4Arch) ?_
                        refine wpTerm_br_erased (A := arm64V4Arch) ?_
                        wp_erased_enter
                        refine wpOps_nil_erased (A := arm64V4Arch) ?_
                        refine wpTerm_ret_erased (A := arm64V4Arch) ?_
                        simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
                          Option.getD_some, List.map, BitVec.zero_or]
                        have htr0 : BitVec.truncate 8 (0#64 : BitVec 64) = 0#8 := rfl
                        rw [htr0]
                        have hReclaim : ptsToU64 ab0 .full ptr ⊢ |==> ptsToUninit ab0 8 := by
                          simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full ab0 (leBytes64 ptr)
                        refine Entails.trans
                          (by sep_perm : _ ⊢ ptsToU64 ab0 .full ptr ∗
                            (ptsTo ptr .full (List.replicate reqBv.toNat 0#8) ∗
                              block ptr reqBv.toNat ∗
                              heap (physAvail - Mallocng.Pure.mallocPhysCost reqBv.toNat)
                                (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBv.toNat))) ?_
                        refine Entails.trans (sepConj_mono_left _ hReclaim) ?_
                        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                        refine Entails.trans ?_
                          (sepConj_mono_left _
                            (pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm)))
                        refine sepConj_mono_right _ ?_
                        exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ Entails.rfl
                      | _ => dsimp only [msV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                    | _ => dsimp only [msV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                  · dsimp only [msV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                | _ => dsimp only [pmV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
              | _ => dsimp only [pmV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            · dsimp only [pmV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

/-- Full `align ∈ {1, 2, 4, 8, 16}` atom verification of `__rdl_alloc_zeroed`, covering both
    the `0x00..0x38` `calloc` fast path (`align ≤ req`) and the `0x3c..0x8c`
    `posix_memalign(&sp[8], max(align, 8), req)` + `memset(ptr, 0, req)` path (`req < align`). -/
theorem rdl_alloc_zeroed_any_align16_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack posixStack : Nat)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven38 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hven54 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x54 = none)
    (hven78 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x78 = none)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack))
    (hposix : AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec heap block maxReq physAvail slotsAvail posixStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id) ctx
      (rdlAllocZeroedAnyAlign16Spec heap block maxReq physAvail slotsAvail
        (Nat.max callocStack (48 + posixStack))) := by
  intro rb cap hsp hcap
  by_cases hle : rb.x1.toNat ≤ rb.x0.toNat
  · have hfast := rdl_alloc_zeroed_atom_ok heap block maxReq physAvail slotsAvail callocStack
      hrdl hven38 hcalloc rb cap hsp (by
        have : Nat.max 48 callocStack ≤ Nat.max callocStack (48 + posixStack) := by
          dsimp [Nat.max]; omega
        exact Nat.le_trans this hcap)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfast)
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [rdlAllocZeroedAnyAlign16Spec, rdlAllocZeroedSpec]
      refine pure_sepConj_elim_left fun ⟨h1, hmax, halMem, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, hmax, by omega, hle, hp, hs⟩ Entails.rfl
    · intro _; exact Entails.rfl
  · have hslow := rdl_alloc_zeroed_slow_v4_ok heap block maxReq physAvail slotsAvail posixStack
      hrdl hven54 hven78 hposix hmemset rb cap hsp (by
        have : 48 + posixStack ≤ Nat.max callocStack (48 + posixStack) := Nat.le_max_right _ _
        exact Nat.le_trans this hcap)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hslow)
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [rdlAllocZeroedAnyAlign16Spec]
      refine pure_sepConj_elim_left fun ⟨h1, hmax, halMem, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, hmax, halMem, by omega, hp, hs⟩ Entails.rfl
    · intro _; exact Entails.rfl

/-- Symbol-addressed companion to `rdl_alloc_zeroed_any_align16_atom_ok`. -/
theorem rdl_alloc_zeroed_any_align16_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack posixStack : Nat)
    (hsym : pl.symAddr rdlAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven38 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hven54 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x54 = none)
    (hven78 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x78 = none)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack))
    (hposix : AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec heap block maxReq physAvail slotsAvail posixStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr rdlAllocZeroedSym) ctx
      (rdlAllocZeroedAnyAlign16Spec heap block maxReq physAvail slotsAvail
        (Nat.max callocStack (48 + posixStack))) := by
  rw [hsym]
  exact rdl_alloc_zeroed_any_align16_atom_ok heap block maxReq physAvail slotsAvail
    callocStack posixStack hrdl hven38 hven54 hven78 hcalloc hposix hmemset

/-! ## 3. Reusable Crate-Local Allocator-Shim Lifting Helpers -/

/-- Generic 1-instruction `.jump26` tail-call wrapper for a 4-byte `b targetSym` shim atom
    (such as crate-generated `___rust_alloc`, `___rust_dealloc`, `___rust_realloc`, and
    `___rust_alloc_zeroed`). -/
theorem alloc_shim_tail_jump26_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  have htgt : pl.callTarget atom.id 0 (.sym targetSym false) = pl.symAddr targetSym := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]; rfl
  rw [hpc]
  refine step_atom_tail_jump26 hcode hrel (by rfl) (by rfl) (by rfl) hw0 halign
    hsp (Nat.le_refl _) ?_
  rw [htgt]
  exact hcallee

/-- Symbol-addressed companion to `alloc_shim_tail_jump26_ok`. -/
theorem rust_alloc_shim_tail_jump26_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {shimSym targetSym : String}
    {spec : AbiSpec}
    (hsym : pl.symAddr shimSym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr shimSym) ctx spec := by
  rw [hsym]
  exact alloc_shim_tail_jump26_ok hcode hrel hw0 halign hven hcallee

/-- Generic 1-instruction `ret` (`0xd65f03c0`) verification for any crate-generated
    `___rust_no_alloc_shim_is_unstable_v2` `CodeAtom` against `rustNoAllocShimSpec`. -/
theorem rust_no_alloc_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_bound : 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs 0 = none := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw0 : word32OfBytesLE atom.bytes 0 = 0xd65f03c0#32 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx rustNoAllocShimSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [rustNoAllocShimSpec]
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc]
  refine step_atom_pure_noReloc (R := StackBelow rb.sp 0 ∗ emp)
    hcode (by decide) hoff_bound hnone halign
    (rb' := rb) (nextPc := rb.x30)
    (by rw [hw0]; rfl) rfl ?_
  refine Reaches.mono_post ?_ (Reaches.refl _ _ _)
  intro pc'
  refine pure_sepConj_elim_left fun hpc' => ?_
  refine pure_sepConj_intro_left hpc' ?_
  refine Entails.trans ?_ (sepExists_intro _ rb)
  have hcs_refl : CalleeSavedPreserved rb rb := by constructor <;> rfl
  refine pure_sepConj_intro_left hcs_refl ?_
  sep_cancel

/-- Symbol-addressed companion to `rust_no_alloc_shim_atom_ok`. -/
theorem rust_no_alloc_shim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr rustNoAllocShimSym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_bound : 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs 0 = none := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw0 : word32OfBytesLE atom.bytes 0 = 0xd65f03c0#32 := by decide) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec := by
  rw [hsym]
  exact rust_no_alloc_shim_atom_ok hcode hoff_bound hnone halign hw0

/-- Turnkey composition of `alloc_shim_tail_jump26_ok` with `rdl_alloc_zeroed_sym_ok` lifting
    `callocNonOomSpec` all the way to crate-local `___rust_alloc_zeroed`. -/
theorem rust_alloc_zeroed_shim_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {shimAtom : CodeAtom}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hsym_shim : pl.symAddr rustAllocZeroedSym = pl.atomAddr shimAtom.id)
    (hsym_rdl : pl.symAddr rdlAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded shimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hrel : relocSiteAt shimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlAllocZeroedSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE shimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max shimAtom.align 4 % 4 = 0 := by decide)
    (hven_shim : pl.veneerAt shimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)) :=
  rust_alloc_shim_tail_jump26_sym_ok hsym_shim hshim hrel hw0 halign hven_shim
    (rdl_alloc_zeroed_sym_ok heap block maxReq physAvail slotsAvail callocStack
      hsym_rdl hrdl hven_rdl hcalloc)

/-- Turnkey composition of `alloc_shim_tail_jump26_ok` with `rdl_alloc_zeroed_of_callocCustom_ok`
    lifting any custom `callocCustomSpec` to crate-local `___rust_alloc_zeroed`. -/
theorem rust_alloc_zeroed_of_callocCustom_shim_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {shimAtom : CodeAtom}
    {callocStack : Nat} {heapPre : Nat → Nat → SepProp}
    {heapPost : Nat → Nat → BitVec 64 → SepProp}
    {rustSpec : AbiSpec}
    (hsym_shim : pl.symAddr rustAllocZeroedSym = pl.atomAddr shimAtom.id)
    (hsym_rdl : pl.symAddr rdlAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded shimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hrel : relocSiteAt shimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlAllocZeroedSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE shimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max shimAtom.align 4 % 4 = 0 := by decide)
    (hven_shim : pl.veneerAt shimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hneed : Nat.max 48 callocStack ≤ rustSpec.stackNeed)
    (hpre : ∀ rb : MachineRegs,
      rustSpec.pre rb ⊢ ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat⌝ ∗ heapPre rb.x0.toNat 1)
    (hpost : ∀ rb rb' : MachineRegs, heapPost rb.x0.toNat 1 rb'.x0 ⊢ rustSpec.post rb rb')
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocCustomSpec callocStack heapPre heapPost)) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx rustSpec := by
  refine rust_alloc_shim_tail_jump26_sym_ok hsym_shim hshim hrel hw0 halign hven_shim ?_
  rw [hsym_rdl]
  exact rdl_alloc_zeroed_of_callocCustom_ok hrdl hven_rdl hneed hpre hpost hcalloc

/-- Turnkey composition of `alloc_shim_tail_jump26_ok` with `rdl_alloc_sym_ok` for `___rust_alloc`. -/
theorem rust_alloc_shim_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {shimAtom : CodeAtom}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustAllocSym = pl.atomAddr shimAtom.id)
    (hsym_rdl : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded shimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hrel : relocSiteAt shimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlAllocSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE shimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max shimAtom.align 4 % 4 = 0 := by decide)
    (hven_shim : pl.veneerAt shimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) := by
  have hctx_rdl : ctx ⊢ rdlAllocCtx pl m := by
    unfold rdlAllocCtx
    have hd : ctx = (ctx ∗ ctx) := pers_dup ctx
    conv => lhs; rw [hd]
    exact sepConj_mono hrdl hm
  exact rust_alloc_shim_tail_jump26_sym_ok hsym_shim hshim hrel hw0 halign hven_shim
    (AbiCallOk.mono_ctx hctx_rdl (rdl_alloc_sym_ok m physAvail slotsAvail hsym_rdl hven_rdl))

/-- Turnkey composition of `alloc_shim_tail_jump26_ok` with `rdl_dealloc_sym_ok` for `___rust_dealloc`. -/
theorem rust_dealloc_shim_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {shimAtom : CodeAtom}
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustDeallocSym = pl.atomAddr shimAtom.id)
    (hsym_rdl : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded shimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hrel : relocSiteAt shimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlDeallocSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE shimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max shimAtom.align 4 % 4 = 0 := by decide)
    (hven_shim : pl.veneerAt shimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) := by
  have hctx_rdl : ctx ⊢ rdlDeallocCtx pl m := by
    unfold rdlDeallocCtx
    have hd : ctx = (ctx ∗ ctx) := pers_dup ctx
    conv => lhs; rw [hd]
    exact sepConj_mono hrdl hm
  exact rust_alloc_shim_tail_jump26_sym_ok hsym_shim hshim hrel hw0 halign hven_shim
    (AbiCallOk.mono_ctx hctx_rdl (rdl_dealloc_sym_ok m refund physAvail slotsAvail hsym_rdl hven_rdl))

/-- Turnkey composition of `alloc_shim_tail_jump26_ok` with `rdl_dealloc_block_sym_ok` for `___rust_dealloc`. -/
theorem rust_dealloc_block_shim_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {shimAtom : CodeAtom}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustDeallocSym = pl.atomAddr shimAtom.id)
    (hsym_rdl : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded shimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hrel : relocSiteAt shimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlDeallocSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE shimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max shimAtom.align 4 % 4 = 0 := by decide)
    (hven_shim : pl.veneerAt shimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) := by
  have hctx_rdl : ctx ⊢ rdlDeallocCtx pl m := by
    unfold rdlDeallocCtx
    have hd : ctx = (ctx ∗ ctx) := pers_dup ctx
    conv => lhs; rw [hd]
    exact sepConj_mono hrdl hm
  exact rust_alloc_shim_tail_jump26_sym_ok hsym_shim hshim hrel hw0 halign hven_shim
    (AbiCallOk.mono_ctx hctx_rdl
      (rdl_dealloc_block_sym_ok m ptr req physAvail slotsAvail hsym_rdl hven_rdl))

/-- Turnkey composition of `alloc_shim_tail_jump26_ok` with `rdl_realloc_sym_ok` for `___rust_realloc`. -/
theorem rust_realloc_shim_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {shimAtom : CodeAtom}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustReallocSym = pl.atomAddr shimAtom.id)
    (hsym_rdl : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded shimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hrel : relocSiteAt shimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlReallocSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE shimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max shimAtom.align 4 % 4 = 0 := by decide)
    (hven_shim : pl.veneerAt shimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  have hctx_rdl : ctx ⊢ rdlReallocCtx pl m := by
    unfold rdlReallocCtx
    have hd : ctx = (ctx ∗ ctx) := pers_dup ctx
    conv => lhs; rw [hd]
    exact sepConj_mono hrdl hm
  exact rust_alloc_shim_tail_jump26_sym_ok hsym_shim hshim hrel hw0 halign hven_shim
    (AbiCallOk.mono_ctx hctx_rdl
      (rdl_realloc_sym_ok m ptr bs oldReq physAvail slotsAvail hsym_rdl hven_rdl))

end VerifiedLibraries.RustStd
end
