/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra

/-!
# Canonical Byte-Matched `alloc::boxed::box_new_uninit` Proofs (`VerifiedLibraries.RustStd.Proofs.Alloc.BoxNewUninit`)

Placement-generic, pool-polymorphic `AbiCallOk` proofs over `AllocOnlyPoolOps` for the compiled
AArch64 `alloc::boxed::box_new_uninit` (`_RNvNtCshlmZ2E5RoO1_5alloc5boxed14box_new_uninit`)
code-atom variants:
1. **`48` B (`12` insns)**: 0-argument constant `(align = 1, size = 1)` specialization
   (`BoxNewUninit48AtomOk`, `boxNewUninitConst1PoolSpec`, `box_new_uninit_48_atom_ok`);
2. **`60` B (`15` insns)**: 1-argument `(size = x0, align = 1)` specialization
   (`BoxNewUninit60AtomOk`, `boxNewUninitSizePoolSpec`, `box_new_uninit_60_atom_ok`);
3. **`64` B (`16` insns)**: 2-argument `(align = x0, size = x1)` non-zero allocation variant
   (`BoxNewUninit64AtomOk`, `boxNewUninitLayoutPoolSpec`, `box_new_uninit_64_atom_ok`);
4. **`72` B (`18` insns)**: 2-argument `(align = x0, size = x1)` ZST-aware variant with shared
   epilogue (`BoxNewUninit72AtomOk`, `boxNewUninitLayoutZstPoolSpec`, `box_new_uninit_72_atom_ok`,
   plus `box_new_uninit_72_nonzero_atom_ok` and `box_new_uninit_72_zero_atom_ok`);
5. **`84` B (`21` insns)**: 2-argument `(align = x0, size = x1)` ZST-aware variant with split
   epilogue (`BoxNewUninit84AtomOk`, `box_new_uninit_84_atom_ok`,
   `box_new_uninit_84_nonzero_atom_ok`, and `box_new_uninit_84_zero_atom_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Shared Relocation Shape, `AbiSpec`s, & Branch26 Lifting Helpers -/

/-- Canonical 3-relocation table shared by all `alloc::boxed::box_new_uninit` variants:
    `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc`, and `handle_alloc_error`. -/
@[expose] def boxNewUninitRelocs (shimOff allocOff oomOff : Nat) : List RelocSite :=
  [ { offset := shimOff, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := allocOff, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := oomOff, kind := .call26,
      target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" false,
      addend := 0 } ]

/-- Pool-polymorphic `AbiSpec` for 0-argument constant `(align = 1, size = 1)`
    `alloc::boxed::box_new_uninit` (`48` B). -/
@[expose] def boxNewUninitConst1PoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl) (b : B) : AbiSpec where
  stackNeed := 16 + ops.allocStackNeed
  pre := fun _ =>
    ⌜ops.CanAlloc b 1 1⌝ ∗ ops.Heap b
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + 1 ≤ USER_VA_LIMIT ∧
      ptr.toNat + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr 1 ∗
    ops.Block ptr 1 ∗
    ops.Heap (ops.afterAlloc b 1)

#derive_abi_frames boxNewUninitConst1PoolSpec

/-- Pool-polymorphic `AbiSpec` for 1-argument `(size = x0, align = 1)`
    `alloc::boxed::box_new_uninit` (`60` B). -/
@[expose] def boxNewUninitSizePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl) (b : B) : AbiSpec where
  stackNeed := 32 + ops.allocStackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧
      req ≤ 2 ^ 62 ∧
      ops.CanAlloc b req 1⌝ ∗
    ops.Heap b
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    ops.Block ptr req ∗
    ops.Heap (ops.afterAlloc b req)

#derive_abi_frames boxNewUninitSizePoolSpec

/-- Pool-polymorphic `AbiSpec` for 2-argument `(align = x0, size = x1)` non-zero
    `alloc::boxed::box_new_uninit` (`64` B, or non-zero calls to `72` B / `84` B). -/
@[expose] def boxNewUninitLayoutPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl) (b : B) : AbiSpec where
  stackNeed := 32 + ops.allocStackNeed
  pre := fun rb =>
    let align := rb.x0.toNat
    let req := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ 2 ^ 62 ∧
      align ≤ 16 ∧
      align ≤ req ∧
      ops.CanAlloc b req align⌝ ∗
    ops.Heap b
  post := fun rb rb' =>
    let req := rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    ops.Block ptr req ∗
    ops.Heap (ops.afterAlloc b req)

#derive_abi_frames boxNewUninitLayoutPoolSpec

/-- Unified pool-polymorphic `AbiSpec` for ZST-aware 2-argument `(align = x0, size = x1)`
    `alloc::boxed::box_new_uninit` (`72` B / `84` B), covering both `size = 0` (returns `x0 = align`
    without touching the heap) and `1 ≤ size` (allocates via `__rust_alloc(size, align)`). -/
@[expose] def boxNewUninitLayoutZstPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl) (b : B) : AbiSpec where
  stackNeed := 32 + ops.allocStackNeed
  pre := fun rb =>
    let align := rb.x0.toNat
    let req := rb.x1.toNat
    ⌜req = 0 ∨
      (1 ≤ req ∧
        req ≤ 2 ^ 62 ∧
        align ≤ 16 ∧
        align ≤ req ∧
        ops.CanAlloc b req align)⌝ ∗
    ops.Heap b
  post := fun rb rb' =>
    let req := rb.x1.toNat
    let ptr := rb'.x0
    if req = 0 then
      ⌜ptr = rb.x0⌝ ∗ ops.Heap b
    else
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗
      ops.Block ptr req ∗
      ops.Heap (ops.afterAlloc b req)

#derive_abi_frames boxNewUninitLayoutZstPoolSpec

/-- Heap-free `AbiSpec` for zero-sized (`size = 0`) calls to ZST-aware 2-argument
    `alloc::boxed::box_new_uninit` (`72` B / `84` B), returning `x0 = rb.x0` (`align`). -/
@[expose] def boxNewUninitZeroSpec : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x1 = 0#64⌝
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames boxNewUninitZeroSpec

private def boxNewUninitTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId) :
    LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private def boxNewUninitTplOps {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AllocOnlyPoolOps B onExit pl) (canonId actualId : AtomId) :
    AllocOnlyPoolOps B onExit (boxNewUninitTplPlacement pl canonId actualId) where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  Heap := ops.Heap
  Block := ops.Block
  allocStackNeed := ops.allocStackNeed
  CanAlloc := ops.CanAlloc
  afterAlloc := ops.afterAlloc
  no_alloc_shim_ok := ops.no_alloc_shim_ok
  rust_alloc_ok := ops.rust_alloc_ok

private theorem box_new_uninit_loaded_eq (pl : LinkPlacement) (atom canonAtom : CodeAtom)
    (shimOff allocOff oomOff : Nat)
    (halign : atom.align = canonAtom.align)
    (hbytes : atom.bytes = canonAtom.bytes)
    (hrel_a : atom.relocs = boxNewUninitRelocs shimOff allocOff oomOff)
    (hrel_c : canonAtom.relocs = boxNewUninitRelocs shimOff allocOff oomOff)
    (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded canonAtom (boxNewUninitTplPlacement pl canonAtom.id atom.id) := by
  refine codeAtomLoaded_branch26_map_eq atom canonAtom pl
    (boxNewUninitTplPlacement pl canonAtom.id atom.id) id halign hbytes ?_ ?_ ?_ ?_ hven
    (fun _ => rfl)
  · simp [boxNewUninitTplPlacement]
  · simp [hrel_a, hrel_c]
  · intro r hr
    rw [hrel_a] at hr
    simp [boxNewUninitRelocs] at hr
    rcases hr with rfl | rfl | rfl <;> exact Or.inl rfl
  · intro r hr
    rw [hrel_a] at hr
    simp [boxNewUninitRelocs] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem reaches_pure_4th_box {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_pure_4th_box_emp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem bv64_eq_zero_iff_toNat {x : BitVec 64} : x = 0#64 ↔ x.toNat = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact BitVec.eq_of_toNat_eq (by simpa using h)

private theorem abiCallOk_layout_of_zst {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64}
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (h : AbiCallOk onExit entry ctx (boxNewUninitLayoutZstPoolSpec ops b)) :
    AbiCallOk onExit entry ctx (boxNewUninitLayoutPoolSpec ops b) := by
  intro rb cap hsp hcap
  dsimp only [boxNewUninitLayoutPoolSpec]
  apply reaches_pure_4th_box; intro hp
  have hnz : rb.x1.toNat ≠ 0 := by omega
  have hcall := h rb cap hsp hcap
  dsimp only [boxNewUninitLayoutZstPoolSpec] at hcall
  refine Reaches.conseq ?_ (fun pc' => ?_) hcall
  · have hor : rb.x1.toNat = 0 ∨
        (1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ 2 ^ 62 ∧
          rb.x0.toNat ≤ 16 ∧ rb.x0.toNat ≤ rb.x1.toNat ∧
          ops.CanAlloc b rb.x1.toNat rb.x0.toNat) := Or.inr hp
    exact Entails.trans
      (pure_sepConj_intro_left hor
        (Entails.refl (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ops.Heap b)))
      (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    simp only [hnz, ↓reduceIte]
    exact Entails.rfl

/-! ## 2. Variant 1: `48` B (`12` insns, 0-arg const `align = 1, size = 1`) -/

/-- Canonical 12-word `48` B `alloc::boxed::box_new_uninit` (`align = 1, size = 1`). -/
@[expose] def boxNewUninit48Words : List (BitVec 32) :=
  [ 0xa9bf7bfd#32, 0x910003fd#32, 0x94000000#32, 0x52800020#32,
    0x52800021#32, 0x94000000#32, 0xb4000060#32, 0xa8c17bfd#32,
    0xd65f03c0#32, 0x52800020#32, 0x52800021#32, 0x94000000#32 ]

/-- Byte representation of `boxNewUninit48Words`. -/
@[expose] def boxNewUninit48Bytes : List (BitVec 8) :=
  wordsToBytes boxNewUninit48Words

/-- Relocation table for the `48` B `alloc::boxed::box_new_uninit` atom. -/
@[expose] def boxNewUninit48Relocs : List RelocSite :=
  boxNewUninitRelocs 0x08 0x14 0x2c

/-- Shape-matching predicate for a carved `48` B (`12`-insn, `align = 1, size = 1`)
    `alloc::boxed::box_new_uninit` atom. -/
structure BoxNewUninit48AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = boxNewUninit48Bytes := by decide
  relocs_ok : atom.relocs = boxNewUninit48Relocs := by rfl

private def boxNewUninit48CanonId : AtomId := ⟨"__ruststd_box_new_uninit_tpl", 0⟩

private def boxNewUninit48CanonAtom : CodeAtom where
  id := boxNewUninit48CanonId
  debugName := ".text.box_new_uninit_48"
  align := 4
  bytes := boxNewUninit48Bytes
  relocs := boxNewUninit48Relocs

private theorem box_new_uninit_48_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (hven : ∀ off, pl.veneerAt boxNewUninit48CanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded boxNewUninit48CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr boxNewUninit48CanonAtom.id) ctx
      (boxNewUninitConst1PoolSpec ops b) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [boxNewUninitConst1PoolSpec]
  apply reaches_pure_4th_box; intro hcan
  sym_stack_alloc 16
  norm_regs
  sym_steps to 0x08
  have hven0 : pl.veneerAt boxNewUninit48CanonAtom.id 0x08 = none := hven 0x08
  sym_call (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
  sym_steps to 0x14
  have hven1 : pl.veneerAt boxNewUninit48CanonAtom.id 0x14 = none := hven 0x14
  sym_call (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
  sym_open_inv as ⟨hptr_nz, hptr_al, hptr_va, hptr_bnd⟩
  have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  simp only [h1] at hptr_va hptr_bnd ⊢
  sym_branch hbr
  · exact absurd (beq_iff_eq.mp hbr) hptr_nz
  · sym_steps to 0x20
    sym_stack_free
    sym_ret
    exact ⟨hptr_nz, hptr_al, hptr_va, by omega⟩

/-- Pool-polymorphic verification of any carved `48` B (`12`-insn, `align = 1, size = 1`)
    `alloc::boxed::box_new_uninit` atom. -/
theorem box_new_uninit_48_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : BoxNewUninit48AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (boxNewUninitConst1PoolSpec ops b) := by
  let pl' := boxNewUninitTplPlacement pl boxNewUninit48CanonId atom.id
  let ops' := boxNewUninitTplOps ops boxNewUninit48CanonId atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded boxNewUninit48CanonAtom pl' :=
    (box_new_uninit_loaded_eq pl atom boxNewUninit48CanonAtom 0x08 0x14 0x2c
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hven) ▸ hcode
  have haddr : pl'.atomAddr boxNewUninit48CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', boxNewUninitTplPlacement, boxNewUninit48CanonAtom]
  rw [← haddr]
  exact box_new_uninit_48_canon_ok ops' b (fun _ => rfl) hops_ctx hcode'

/-! ## 3. Variant 2: `60` B (`15` insns, 1-arg `size = x0`, `align = 1`) -/

/-- Canonical 15-word `60` B `alloc::boxed::box_new_uninit` (`size = x0, align = 1`). -/
@[expose] def boxNewUninit60Words : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xaa0003f3#32,
    0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x94000000#32,
    0xb4000080#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32,
    0x52800020#32, 0xaa1303e1#32, 0x94000000#32 ]

/-- Byte representation of `boxNewUninit60Words`. -/
@[expose] def boxNewUninit60Bytes : List (BitVec 8) :=
  wordsToBytes boxNewUninit60Words

/-- Relocation table for the `60` B `alloc::boxed::box_new_uninit` atom. -/
@[expose] def boxNewUninit60Relocs : List RelocSite :=
  boxNewUninitRelocs 0x10 0x1c 0x38

/-- Shape-matching predicate for a carved `60` B (`15`-insn, `size = x0, align = 1`)
    `alloc::boxed::box_new_uninit` atom. -/
structure BoxNewUninit60AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = boxNewUninit60Bytes := by decide
  relocs_ok : atom.relocs = boxNewUninit60Relocs := by rfl

private def boxNewUninit60CanonId : AtomId := ⟨"__ruststd_box_new_uninit_tpl", 1⟩

private def boxNewUninit60CanonAtom : CodeAtom where
  id := boxNewUninit60CanonId
  debugName := ".text.box_new_uninit_60"
  align := 4
  bytes := boxNewUninit60Bytes
  relocs := boxNewUninit60Relocs

private theorem box_new_uninit_60_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (hven : ∀ off, pl.veneerAt boxNewUninit60CanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded boxNewUninit60CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr boxNewUninit60CanonAtom.id) ctx
      (boxNewUninitSizePoolSpec ops b) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [boxNewUninitSizePoolSpec]
  apply reaches_pure_4th_box; intro ⟨hreq1, hreqMax, hcan⟩
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x10
  have hven0 : pl.veneerAt boxNewUninit60CanonAtom.id 0x10 = none := hven 0x10
  sym_call (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
  sym_steps to 0x1c
  have hven1 : pl.veneerAt boxNewUninit60CanonAtom.id 0x1c = none := hven 0x1c
  sym_call (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
  sym_open_inv as ⟨hptr_nz, hptr_al, hptr_va, hptr_bnd⟩
  sym_branch hbr
  · exact absurd (beq_iff_eq.mp hbr) hptr_nz
  · sym_steps to 0x2c
    sym_stack_free
    sym_ret

/-- Pool-polymorphic verification of any carved `60` B (`15`-insn, `size = x0, align = 1`)
    `alloc::boxed::box_new_uninit` atom. -/
theorem box_new_uninit_60_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : BoxNewUninit60AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (boxNewUninitSizePoolSpec ops b) := by
  let pl' := boxNewUninitTplPlacement pl boxNewUninit60CanonId atom.id
  let ops' := boxNewUninitTplOps ops boxNewUninit60CanonId atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded boxNewUninit60CanonAtom pl' :=
    (box_new_uninit_loaded_eq pl atom boxNewUninit60CanonAtom 0x10 0x1c 0x38
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hven) ▸ hcode
  have haddr : pl'.atomAddr boxNewUninit60CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', boxNewUninitTplPlacement, boxNewUninit60CanonAtom]
  rw [← haddr]
  exact box_new_uninit_60_canon_ok ops' b (fun _ => rfl) hops_ctx hcode'

/-! ## 4. Variant 3: `64` B (`16` insns, 2-arg `align = x0, size = x1`) -/

/-- Canonical 16-word `64` B `alloc::boxed::box_new_uninit` (`align = x0, size = x1`). -/
@[expose] def boxNewUninit64Words : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xaa0103f3#32,
    0xaa0003f4#32, 0x94000000#32, 0xaa1303e0#32, 0xaa1403e1#32,
    0x94000000#32, 0xb4000080#32, 0xa9414ff4#32, 0xa8c27bfd#32,
    0xd65f03c0#32, 0xaa1403e0#32, 0xaa1303e1#32, 0x94000000#32 ]

/-- Byte representation of `boxNewUninit64Words`. -/
@[expose] def boxNewUninit64Bytes : List (BitVec 8) :=
  wordsToBytes boxNewUninit64Words

/-- Relocation table for the `64` B `alloc::boxed::box_new_uninit` atom. -/
@[expose] def boxNewUninit64Relocs : List RelocSite :=
  boxNewUninitRelocs 0x14 0x20 0x3c

/-- Shape-matching predicate for a carved `64` B (`16`-insn, `align = x0, size = x1`)
    `alloc::boxed::box_new_uninit` atom. -/
structure BoxNewUninit64AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = boxNewUninit64Bytes := by decide
  relocs_ok : atom.relocs = boxNewUninit64Relocs := by rfl

private def boxNewUninit64CanonId : AtomId := ⟨"__ruststd_box_new_uninit_tpl", 2⟩

private def boxNewUninit64CanonAtom : CodeAtom where
  id := boxNewUninit64CanonId
  debugName := ".text.box_new_uninit_64"
  align := 4
  bytes := boxNewUninit64Bytes
  relocs := boxNewUninit64Relocs

private theorem box_new_uninit_64_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (hven : ∀ off, pl.veneerAt boxNewUninit64CanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded boxNewUninit64CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr boxNewUninit64CanonAtom.id) ctx
      (boxNewUninitLayoutPoolSpec ops b) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [boxNewUninitLayoutPoolSpec]
  apply reaches_pure_4th_box; intro ⟨hreq1, hreqMax, hal16, halLe, hcan⟩
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x14
  have hven0 : pl.veneerAt boxNewUninit64CanonAtom.id 0x14 = none := hven 0x14
  sym_call (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
  sym_steps to 0x20
  have hven1 : pl.veneerAt boxNewUninit64CanonAtom.id 0x20 = none := hven 0x20
  sym_call (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
  sym_open_inv as ⟨hptr_nz, hptr_al, hptr_va, hptr_bnd⟩
  sym_branch hbr
  · exact absurd (beq_iff_eq.mp hbr) hptr_nz
  · sym_steps to 0x30
    sym_stack_free
    sym_ret

/-- Pool-polymorphic verification of any carved `64` B (`16`-insn, `align = x0, size = x1`)
    `alloc::boxed::box_new_uninit` atom. -/
theorem box_new_uninit_64_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : BoxNewUninit64AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (boxNewUninitLayoutPoolSpec ops b) := by
  let pl' := boxNewUninitTplPlacement pl boxNewUninit64CanonId atom.id
  let ops' := boxNewUninitTplOps ops boxNewUninit64CanonId atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded boxNewUninit64CanonAtom pl' :=
    (box_new_uninit_loaded_eq pl atom boxNewUninit64CanonAtom 0x14 0x20 0x3c
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hven) ▸ hcode
  have haddr : pl'.atomAddr boxNewUninit64CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', boxNewUninitTplPlacement, boxNewUninit64CanonAtom]
  rw [← haddr]
  exact box_new_uninit_64_canon_ok ops' b (fun _ => rfl) hops_ctx hcode'

/-! ## 5. Variant 4: `72` B (`18` insns, 2-arg `align = x0, size = x1`, ZST-aware) -/

/-- Canonical 18-word `72` B ZST-aware `alloc::boxed::box_new_uninit` (`align = x0, size = x1`). -/
@[expose] def boxNewUninit72Words : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xaa0003f3#32,
    0xb4000141#32, 0xaa0103f4#32, 0x94000000#32, 0xaa1403e0#32,
    0xaa1303e1#32, 0x94000000#32, 0xb50000a0#32, 0xaa1303e0#32,
    0xaa1403e1#32, 0x94000000#32, 0xaa1303e0#32, 0xa9414ff4#32,
    0xa8c27bfd#32, 0xd65f03c0#32 ]

/-- Byte representation of `boxNewUninit72Words`. -/
@[expose] def boxNewUninit72Bytes : List (BitVec 8) :=
  wordsToBytes boxNewUninit72Words

/-- Relocation table for the `72` B `alloc::boxed::box_new_uninit` atom. -/
@[expose] def boxNewUninit72Relocs : List RelocSite :=
  boxNewUninitRelocs 0x18 0x24 0x34

/-- Shape-matching predicate for a carved `72` B (`18`-insn, ZST-aware `align = x0, size = x1`)
    `alloc::boxed::box_new_uninit` atom. -/
structure BoxNewUninit72AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = boxNewUninit72Bytes := by decide
  relocs_ok : atom.relocs = boxNewUninit72Relocs := by rfl

private def boxNewUninit72CanonId : AtomId := ⟨"__ruststd_box_new_uninit_tpl", 3⟩

private def boxNewUninit72CanonAtom : CodeAtom where
  id := boxNewUninit72CanonId
  debugName := ".text.box_new_uninit_72"
  align := 4
  bytes := boxNewUninit72Bytes
  relocs := boxNewUninit72Relocs

private theorem box_new_uninit_72_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (hven : ∀ off, pl.veneerAt boxNewUninit72CanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded boxNewUninit72CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr boxNewUninit72CanonAtom.id) ctx
      (boxNewUninitLayoutZstPoolSpec ops b) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [boxNewUninitLayoutZstPoolSpec]
  apply reaches_pure_4th_box; intro hpre
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x10
  sym_branch hzero
  · have hx1z : rb0.x1.toNat = 0 := bv64_eq_zero_iff_toNat.mp (beq_iff_eq.mp hzero)
    simp only [hx1z, ↓reduceIte]
    sym_steps to 0x44
    sym_stack_free
    sym_ret
  · have hx1nz : rb0.x1.toNat ≠ 0 := by
      intro h0
      exact absurd (bv64_eq_zero_iff_toNat.mpr h0) (beq_eq_false_iff_ne.mp hzero)
    rcases hpre with h0 | ⟨hreq1, hreqMax, hal16, halLe, hcan⟩
    · exact absurd h0 hx1nz
    · simp only [hx1nz, ↓reduceIte]
      sym_steps to 0x18
      have hven0 : pl.veneerAt boxNewUninit72CanonAtom.id 0x18 = none := hven 0x18
      sym_call (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
      sym_steps to 0x24
      have hven1 : pl.veneerAt boxNewUninit72CanonAtom.id 0x24 = none := hven 0x24
      sym_call (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
      sym_open_inv as ⟨hptr_nz, hptr_al, hptr_va, hptr_bnd⟩
      sym_branch hbr
      · sym_steps to 0x44
        sym_stack_free
        sym_ret
      · exact absurd (bne_eq_false_iff_eq.mp hbr) hptr_nz

private theorem box_new_uninit_72_zero_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded boxNewUninit72CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr boxNewUninit72CanonAtom.id) ctx boxNewUninitZeroSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [boxNewUninitZeroSpec]
  apply reaches_pure_4th_box_emp; intro hx1
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x10
  sym_branch hzero
  · sym_steps to 0x44
    sym_stack_free
    sym_ret
  · exact absurd hx1 (beq_eq_false_iff_ne.mp hzero)

/-- Unified pool-polymorphic verification of any carved `72` B (`18`-insn, ZST-aware
    `align = x0, size = x1`) `alloc::boxed::box_new_uninit` atom. -/
theorem box_new_uninit_72_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : BoxNewUninit72AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (boxNewUninitLayoutZstPoolSpec ops b) := by
  let pl' := boxNewUninitTplPlacement pl boxNewUninit72CanonId atom.id
  let ops' := boxNewUninitTplOps ops boxNewUninit72CanonId atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded boxNewUninit72CanonAtom pl' :=
    (box_new_uninit_loaded_eq pl atom boxNewUninit72CanonAtom 0x18 0x24 0x34
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hven) ▸ hcode
  have haddr : pl'.atomAddr boxNewUninit72CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', boxNewUninitTplPlacement, boxNewUninit72CanonAtom]
  rw [← haddr]
  exact box_new_uninit_72_canon_ok ops' b (fun _ => rfl) hops_ctx hcode'

/-- Non-zero specialization of `box_new_uninit_72_atom_ok` matching `boxNewUninitLayoutPoolSpec`. -/
theorem box_new_uninit_72_nonzero_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : BoxNewUninit72AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (boxNewUninitLayoutPoolSpec ops b) :=
  abiCallOk_layout_of_zst ops b (box_new_uninit_72_atom_ok ops atom hok hven b hops_ctx hcode)

/-- Heap-free zero-sized (`size = 0`) verification of any carved `72` B
    `alloc::boxed::box_new_uninit` atom. -/
theorem box_new_uninit_72_zero_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hok : BoxNewUninit72AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx boxNewUninitZeroSpec := by
  let pl' := boxNewUninitTplPlacement pl boxNewUninit72CanonId atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded boxNewUninit72CanonAtom pl' :=
    (box_new_uninit_loaded_eq pl atom boxNewUninit72CanonAtom 0x18 0x24 0x34
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hven) ▸ hcode
  have haddr : pl'.atomAddr boxNewUninit72CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', boxNewUninitTplPlacement, boxNewUninit72CanonAtom]
  rw [← haddr]
  exact box_new_uninit_72_zero_canon_ok hcode'

/-! ## 6. Variant 5: `84` B (`21` insns, 2-arg `align = x0, size = x1`, ZST-aware split epilogue) -/

/-- Canonical 21-word `84` B ZST-aware `alloc::boxed::box_new_uninit` (`align = x0, size = x1`). -/
@[expose] def boxNewUninit84Words : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xaa0003f3#32,
    0xb4000141#32, 0xaa0103f4#32, 0x94000000#32, 0xaa1403e0#32,
    0xaa1303e1#32, 0x94000000#32, 0xb4000100#32, 0xa9414ff4#32,
    0xa8c27bfd#32, 0xd65f03c0#32, 0xaa1303e0#32, 0xa9414ff4#32,
    0xa8c27bfd#32, 0xd65f03c0#32, 0xaa1303e0#32, 0xaa1403e1#32,
    0x94000000#32 ]

/-- Byte representation of `boxNewUninit84Words`. -/
@[expose] def boxNewUninit84Bytes : List (BitVec 8) :=
  wordsToBytes boxNewUninit84Words

/-- Relocation table for the `84` B `alloc::boxed::box_new_uninit` atom. -/
@[expose] def boxNewUninit84Relocs : List RelocSite :=
  boxNewUninitRelocs 0x18 0x24 0x50

/-- Shape-matching predicate for a carved `84` B (`21`-insn, ZST-aware `align = x0, size = x1`)
    `alloc::boxed::box_new_uninit` atom. -/
structure BoxNewUninit84AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = boxNewUninit84Bytes := by decide
  relocs_ok : atom.relocs = boxNewUninit84Relocs := by rfl

private def boxNewUninit84CanonId : AtomId := ⟨"__ruststd_box_new_uninit_tpl", 4⟩

private def boxNewUninit84CanonAtom : CodeAtom where
  id := boxNewUninit84CanonId
  debugName := ".text.box_new_uninit_84"
  align := 4
  bytes := boxNewUninit84Bytes
  relocs := boxNewUninit84Relocs

private theorem box_new_uninit_84_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (hven : ∀ off, pl.veneerAt boxNewUninit84CanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded boxNewUninit84CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr boxNewUninit84CanonAtom.id) ctx
      (boxNewUninitLayoutZstPoolSpec ops b) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [boxNewUninitLayoutZstPoolSpec]
  apply reaches_pure_4th_box; intro hpre
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x10
  sym_branch hzero
  · have hx1z : rb0.x1.toNat = 0 := bv64_eq_zero_iff_toNat.mp (beq_iff_eq.mp hzero)
    simp only [hx1z, ↓reduceIte]
    sym_steps to 0x44
    sym_stack_free
    sym_ret
  · have hx1nz : rb0.x1.toNat ≠ 0 := by
      intro h0
      exact absurd (bv64_eq_zero_iff_toNat.mpr h0) (beq_eq_false_iff_ne.mp hzero)
    rcases hpre with h0 | ⟨hreq1, hreqMax, hal16, halLe, hcan⟩
    · exact absurd h0 hx1nz
    · simp only [hx1nz, ↓reduceIte]
      sym_steps to 0x18
      have hven0 : pl.veneerAt boxNewUninit84CanonAtom.id 0x18 = none := hven 0x18
      sym_call (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
      sym_steps to 0x24
      have hven1 : pl.veneerAt boxNewUninit84CanonAtom.id 0x24 = none := hven 0x24
      sym_call (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
      sym_open_inv as ⟨hptr_nz, hptr_al, hptr_va, hptr_bnd⟩
      sym_branch hbr
      · exact absurd (beq_iff_eq.mp hbr) hptr_nz
      · sym_steps to 0x34
        sym_stack_free
        sym_ret

private theorem box_new_uninit_84_zero_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded boxNewUninit84CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr boxNewUninit84CanonAtom.id) ctx boxNewUninitZeroSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [boxNewUninitZeroSpec]
  apply reaches_pure_4th_box_emp; intro hx1
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x10
  sym_branch hzero
  · sym_steps to 0x44
    sym_stack_free
    sym_ret
  · exact absurd hx1 (beq_eq_false_iff_ne.mp hzero)

/-- Unified pool-polymorphic verification of any carved `84` B (`21`-insn, ZST-aware
    `align = x0, size = x1`) `alloc::boxed::box_new_uninit` atom. -/
theorem box_new_uninit_84_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : BoxNewUninit84AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (boxNewUninitLayoutZstPoolSpec ops b) := by
  let pl' := boxNewUninitTplPlacement pl boxNewUninit84CanonId atom.id
  let ops' := boxNewUninitTplOps ops boxNewUninit84CanonId atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded boxNewUninit84CanonAtom pl' :=
    (box_new_uninit_loaded_eq pl atom boxNewUninit84CanonAtom 0x18 0x24 0x50
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hven) ▸ hcode
  have haddr : pl'.atomAddr boxNewUninit84CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', boxNewUninitTplPlacement, boxNewUninit84CanonAtom]
  rw [← haddr]
  exact box_new_uninit_84_canon_ok ops' b (fun _ => rfl) hops_ctx hcode'

/-- Non-zero specialization of `box_new_uninit_84_atom_ok` matching `boxNewUninitLayoutPoolSpec`. -/
theorem box_new_uninit_84_nonzero_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : BoxNewUninit84AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (boxNewUninitLayoutPoolSpec ops b) :=
  abiCallOk_layout_of_zst ops b (box_new_uninit_84_atom_ok ops atom hok hven b hops_ctx hcode)

/-- Heap-free zero-sized (`size = 0`) verification of any carved `84` B
    `alloc::boxed::box_new_uninit` atom. -/
theorem box_new_uninit_84_zero_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hok : BoxNewUninit84AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx boxNewUninitZeroSpec := by
  let pl' := boxNewUninitTplPlacement pl boxNewUninit84CanonId atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded boxNewUninit84CanonAtom pl' :=
    (box_new_uninit_loaded_eq pl atom boxNewUninit84CanonAtom 0x18 0x24 0x50
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hven) ▸ hcode
  have haddr : pl'.atomAddr boxNewUninit84CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', boxNewUninitTplPlacement, boxNewUninit84CanonAtom]
  rw [← haddr]
  exact box_new_uninit_84_zero_canon_ok hcode'

end VerifiedLibraries.RustStd

end
