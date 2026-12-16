/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates

/-!
# Canonical Byte-Matched `<Vec<u8>>::resize` (`value = 0u8`) Templates (`VerifiedLibraries.RustStd.Proofs.Alloc.VecU8Resize`)

Pool-polymorphic, byte-matched `AbiCallOk` proofs for both canonical AArch64 codegen shapes of
`alloc::vec::Vec::<u8>::resize` specialized to `value = 0u8`:
1. **`160` B (`40` insns)**: `memset` (`+0x54`) + 3-argument `RawVecInner::do_reserve_and_handle`
   (`+0x90`, `crateDoReserveU8PoolSpec`);
2. **`168` B (`42` insns)**: `memset` (`+0x54`) + 5-argument `RawVecInner::do_reserve_and_handle`
   (`+0x98`, `doReservePoolSpec` with `align = 1, size = 1`).

Each unified contract covers all three runtime behaviors in a single `AbiSpec`:
- **Truncate** (`newLen ≤ bs.length`): shrinks `len` in place to `bs.take newLen` via
  `RustVecBufOwn.truncate` without calling `memset` or growing capacity;
- **In-capacity zero-extend** (`bs.length < newLen ≤ oldCap`): zero-fills `[bs.length, newLen)`
  via `memsetUninitSpec` (when `2 ≤ newLen - bs.length`) and the trailing byte store;
- **Reserve + zero-extend** (`oldCap < newLen`): grows backing storage to
  `Pure.rawVecGrowCap oldCap newLen` via `do_reserve_and_handle`, then zero-fills `[bs.length, newLen)`.

We also provide an allocation-free in-capacity/truncate specialization (`vecU8ResizeZeroFastSpec`,
`stackNeed := 64`, arbitrary `block : BitVec 64 → Nat → SepProp`, requiring only `memsetUninitSpec`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

attribute [local simp]
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  crateDoReserveU8PoolSpec_frameX16 crateDoReserveU8PoolSpec_frameX30
  doReservePoolSpec_frameX16 doReservePoolSpec_frameX30

/-! ## 1. Canonical Instruction Templates & Atom-Matching Predicates -/

/-- Canonical 40-word (`160` B) `Vec<u8>::resize(_, 0)` template (3-arg reserve). -/
@[expose] def vecU8Resize160TemplateWords : List (BitVec 32) :=
  [ 0xd10103ff#32, 0xa9017bfd#32, 0xa90257f6#32, 0xa9034ff4#32,
    0x910043fd#32, 0xf9400813#32, 0xeb130034#32, 0x54000289#32,
    0xf9400008#32, 0xcb130108#32, 0xeb08029f#32, 0x540002c8#32,
    0xf9400415#32, 0xf1000a9f#32, 0x8b1302a8#32, 0x54000143#32,
    0xd1000694#32, 0xaa0003f6#32, 0x8b1302a0#32, 0x2a1f03e1#32,
    0xaa1403e2#32, 0x94000000#32, 0x8b130293#32, 0xaa1603e0#32,
    0x8b1302a8#32, 0x91000661#32, 0x3900011f#32, 0xf9000801#32,
    0xa9434ff4#32, 0xa94257f6#32, 0xa9417bfd#32, 0x910103ff#32,
    0xd65f03c0#32, 0xaa1303e1#32, 0xaa1403e2#32, 0xf90007e0#32,
    0x94000000#32, 0xf94007e0#32, 0xf9400813#32, 0x17ffffe5#32 ]

/-- Byte representation of `vecU8Resize160TemplateWords`. -/
@[expose] def vecU8Resize160TemplateBytes : List (BitVec 8) :=
  wordsToBytes vecU8Resize160TemplateWords

/-- Shape-matching predicate for a `160` B `Vec<u8>::resize(_, 0)` atom. -/
structure VecU8Resize160AtomOk (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memsetTarget : TargetRef := .sym "memset" false) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = vecU8Resize160TemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x54, kind := .call26, target := memsetTarget, addend := 0 },
      { offset := 0x90, kind := .call26, target := doReserveTarget, addend := 0 } ] := by rfl

/-- Canonical 42-word (`168` B) `Vec<u8>::resize(_, 0)` template (5-arg reserve). -/
@[expose] def vecU8Resize168TemplateWords : List (BitVec 32) :=
  [ 0xd10103ff#32, 0xa9017bfd#32, 0xa90257f6#32, 0xa9034ff4#32,
    0x910043fd#32, 0xf9400813#32, 0xeb130034#32, 0x54000289#32,
    0xf9400008#32, 0xcb130108#32, 0xeb08029f#32, 0x540002c8#32,
    0xf9400415#32, 0xf1000a9f#32, 0x8b1302a8#32, 0x54000143#32,
    0xd1000694#32, 0xaa0003f6#32, 0x8b1302a0#32, 0x2a1f03e1#32,
    0xaa1403e2#32, 0x94000000#32, 0x8b130293#32, 0xaa1603e0#32,
    0x8b1302a8#32, 0x91000661#32, 0x3900011f#32, 0xf9000801#32,
    0xa9434ff4#32, 0xa94257f6#32, 0xa9417bfd#32, 0x910103ff#32,
    0xd65f03c0#32, 0xaa1303e1#32, 0xaa1403e2#32, 0x52800023#32,
    0x52800024#32, 0xf90007e0#32, 0x94000000#32, 0xf94007e0#32,
    0xf9400813#32, 0x17ffffe3#32 ]

/-- Byte representation of `vecU8Resize168TemplateWords`. -/
@[expose] def vecU8Resize168TemplateBytes : List (BitVec 8) :=
  wordsToBytes vecU8Resize168TemplateWords

/-- Shape-matching predicate for a `168` B `Vec<u8>::resize(_, 0)` atom. -/
structure VecU8Resize168AtomOk (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memsetTarget : TargetRef := .sym "memset" false) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = vecU8Resize168TemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x54, kind := .call26, target := memsetTarget, addend := 0 },
      { offset := 0x98, kind := .call26, target := doReserveTarget, addend := 0 } ] := by rfl

/-! ## 2. Pure Output Helpers & Unified `AbiSpec`s -/

/-- Post-call logical byte contents of `Vec<u8>::resize(newLen, 0)`: truncates when
    `newLen ≤ bs.length` and zero-extends otherwise. -/
@[expose] def vecU8ResizeZeroBytes (bs : List (BitVec 8)) (newLen : Nat) : List (BitVec 8) :=
  if newLen ≤ bs.length then bs.take newLen
  else bs ++ List.replicate (newLen - bs.length) 0#8

theorem vecU8ResizeZeroBytes_length (bs : List (BitVec 8)) (newLen : Nat) :
    (vecU8ResizeZeroBytes bs newLen).length = newLen := by
  unfold vecU8ResizeZeroBytes
  split <;> simp <;> omega

/-- Exact post-call capacity of `Vec<u8>::resize(newLen, 0)`. -/
@[expose] def vecU8ResizeNewCap (oldCap newLen : Nat) : Nat :=
  if newLen ≤ oldCap then oldCap
  else Pure.rawVecGrowCap oldCap newLen

/-- Post-call pool budget state for `Vec<u8>::resize(newLen, 0)`. -/
@[expose] def vecU8ResizeAfterBudget {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (oldCap newLen : Nat) : B :=
  if newLen ≤ oldCap then b
  else ops.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap newLen)

/-- Allocation-free (truncate or in-capacity zero-extend) `AbiSpec` for `Vec<u8>::resize(newLen, 0)`
    over `RustVecU8AtPtr` with an arbitrary `block : BitVec 64 → Nat → SepProp` (`stackNeed := 64`). -/
@[expose] def vecU8ResizeZeroFastSpec (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (cap newLen : Nat) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 newLen ∧ newLen ≤ cap⌝ ∗
    RustVecU8AtPtr block vecPtr cap oldPtr bs maxReq
  post := fun _ _ =>
    RustVecU8AtPtr block vecPtr cap oldPtr (vecU8ResizeZeroBytes bs newLen) maxReq

#derive_abi_frames vecU8ResizeZeroFastSpec

/-- Unified pool-polymorphic `AbiSpec` for `Vec<u8>::resize(newLen, 0)` covering all three cases
    (truncate `newLen ≤ bs.length`, in-capacity zero-extend `bs.length < newLen ≤ oldCap`, and
    reserve-and-grow `oldCap < newLen`) over any `ops : RawVecPoolOps B onExit pl`. -/
@[expose] def vecU8ResizeZeroPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (vecPtr oldPtr : BitVec 64) (oldCap newLen : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 176 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap newLen
    ⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 newLen ∧
      (oldCap < newLen →
        newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧
        ops.CanGrow b 1 1 oldCap newCap)⌝ ∗
    RustVecU8AtPtr ops.Block vecPtr oldCap oldPtr bs maxReq ∗
    ops.Heap b
  post := fun _ _ =>
    let newCap := vecU8ResizeNewCap oldCap newLen
    let b' := vecU8ResizeAfterBudget ops b oldCap newLen
    (∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block vecPtr newCap newPtr (vecU8ResizeZeroBytes bs newLen) maxReq) ∗
    ops.Heap b'

#derive_abi_frames vecU8ResizeZeroPoolSpec

/-! ## 3. Canonical Atoms, Placement Remapping, & Private Helpers -/

private def resizeMemsetSym : String := "__ruststd_vec_resize_memset"
private def resizeDoReserveSym : String := "__ruststd_vec_resize_do_reserve"

private def resize160CanonAtomId : AtomId := ⟨"__ruststd_vec_resize_tpl", 0⟩

private def resize160CanonAtom : CodeAtom where
  id := resize160CanonAtomId
  debugName := ".text.vec_u8_resize_160_template"
  align := 4
  bytes := vecU8Resize160TemplateBytes
  relocs :=
    [ { offset := 0x54, kind := .call26, target := .sym resizeMemsetSym false, addend := 0 },
      { offset := 0x90, kind := .call26, target := .sym resizeDoReserveSym false, addend := 0 } ]

private def resize168CanonAtom : CodeAtom where
  id := resize160CanonAtomId
  debugName := ".text.vec_u8_resize_168_template"
  align := 4
  bytes := vecU8Resize168TemplateBytes
  relocs :=
    [ { offset := 0x54, kind := .call26, target := .sym resizeMemsetSym false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym resizeDoReserveSym false, addend := 0 } ]

private def resizeZeroFillSubAtom : CodeAtom where
  id := resize160CanonAtomId
  debugName := ".text.vec_u8_resize_zero_fill"
  align := 4
  bytes := wordsToBytes ((vecU8Resize160TemplateWords.drop 12).take 21)
  relocs :=
    [ { offset := 0x54, kind := .call26, target := .sym resizeMemsetSym false, addend := 0 } ]

private theorem resize160_slice_zero_fill (pl : LinkPlacement) :
    CodeAtomLoaded resize160CanonAtom pl ⊢
      CodeAtomRangeLoaded resizeZeroFillSubAtom pl 0x30 0x84 :=
  CodeAtomLoaded.sliceRangeLoaded (by decide +kernel)

private theorem resize168_slice_zero_fill (pl : LinkPlacement) :
    CodeAtomLoaded resize168CanonAtom pl ⊢
      CodeAtomRangeLoaded resizeZeroFillSubAtom pl 0x30 0x84 :=
  CodeAtomLoaded.sliceRangeLoaded (by decide +kernel)

private def resizeTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId)
    (memsetTarget doReserveTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == resizeMemsetSym then pl.targetBase memsetTarget
    else if nm == resizeDoReserveSym then pl.targetBase doReserveTarget
    else pl.symAddr nm
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem resize_syms_ne : resizeDoReserveSym ≠ resizeMemsetSym := by decide

private theorem resize_branch26_loaded_eq (pl : LinkPlacement) (atom canonAtom : CodeAtom)
    (memsetTarget doReserveTarget : TargetRef) (drOff : Nat)
    (hdiff : (0x54 : Nat) ≠ drOff)
    (halign : atom.align = canonAtom.align) (hbytes : atom.bytes = canonAtom.bytes)
    (hrel_a : atom.relocs =
      [ { offset := 0x54, kind := .call26, target := memsetTarget, addend := 0 },
        { offset := drOff, kind := .call26, target := doReserveTarget, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := 0x54, kind := .call26, target := .sym resizeMemsetSym false, addend := 0 },
        { offset := drOff, kind := .call26, target := .sym resizeDoReserveSym false, addend := 0 } ])
    (hndef_ms : pl.isUndefWeakTarget memsetTarget = false)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded canonAtom
        (resizeTplPlacement pl canonAtom.id atom.id memsetTarget doReserveTarget) := by
  let f : RelocSite → RelocSite := fun r =>
    if r.offset == 0x54 then { r with target := .sym resizeMemsetSym false }
    else { r with target := .sym resizeDoReserveSym false }
  refine codeAtomLoaded_branch26_map_eq atom canonAtom pl
    (resizeTplPlacement pl canonAtom.id atom.id memsetTarget doReserveTarget)
    f halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [resizeTplPlacement]
  · rw [hrel_a, hrel_c]; simp [f, beq_iff_eq, Ne.symm hdiff]
  · rw [hrel_a]; intro r hr
    rcases List.mem_cons.mp hr with rfl | hr2
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hr2 with rfl | hnil
      · exact Or.inl rfl
      · cases hnil
  · rw [hrel_a]; intro r hr
    rcases List.mem_cons.mp hr with rfl | hr2
    · refine ⟨by simp [f], by simp [f], ?_, ?_⟩
      · simp [f, resizeTplPlacement, LinkPlacement.resolveTarget_zero]
      · dsimp only [f]; rw [beq_self_eq_true]; exact hndef_ms
    · rcases List.mem_cons.mp hr2 with rfl | hnil
      · refine ⟨by simp [f, Ne.symm hdiff], by simp [f, Ne.symm hdiff], ?_, ?_⟩
        · simp [f, Ne.symm hdiff, resizeTplPlacement, LinkPlacement.resolveTarget_zero, resize_syms_ne]
        · dsimp only [f]; rw [beq_eq_false_iff_ne.mpr (Ne.symm hdiff)]; exact hndef_dr
      · cases hnil

private def resizeDoReserve3CoreSpec (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) : AbiSpec where
  stackNeed := drStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ canGrow newCap⌝ ∗
    RustRawVecAt block 1 selfPtr oldCap oldPtr bs maxReq ∗ heapIn
  post := fun rb _ =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64, RustRawVecAt block 1 selfPtr newCap newPtr bs maxReq ∗ heapOut newCap

private def resizeDoReserve5CoreSpec (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) : AbiSpec where
  stackNeed := drStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := 1 * newCap
    ⌜rb.x0 = selfPtr ∧ rb.x3 = BitVec.ofNat 64 1 ∧ rb.x4 = BitVec.ofNat 64 1 ∧
      1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧ canGrow newCap⌝ ∗
    RustRawVecAt block 1 selfPtr oldCap oldPtr bs maxReq ∗ heapIn
  post := fun rb _ =>
    let newCap := Pure.rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64, RustRawVecAt block 1 selfPtr newCap newPtr bs maxReq ∗ heapOut newCap

private theorem resizeDoReserve3CoreSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (resizeDoReserve3CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem resizeDoReserve3CoreSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (resizeDoReserve3CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem resizeDoReserve5CoreSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (resizeDoReserve5CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem resizeDoReserve5CoreSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (resizeDoReserve5CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp]
  resizeDoReserve3CoreSpec_frameX16 resizeDoReserve3CoreSpec_frameX30
  resizeDoReserve5CoreSpec_frameX16 resizeDoReserve5CoreSpec_frameX30

private def vecU8ResizeCoreSpec (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (vecPtr oldPtr : BitVec 64) (oldCap newLen : Nat) (bs : List (BitVec 8)) (maxReq : Nat) : AbiSpec where
  stackNeed := 64 + drStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap newLen
    ⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 newLen ∧
      (oldCap < newLen → newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ canGrow newCap)⌝ ∗
    RustVecU8AtPtr block vecPtr oldCap oldPtr bs maxReq ∗ heapIn
  post := fun _ _ =>
    if newLen ≤ oldCap then
      RustVecU8AtPtr block vecPtr oldCap oldPtr (vecU8ResizeZeroBytes bs newLen) maxReq ∗ heapIn
    else
      let newCap := Pure.rawVecGrowCap oldCap newLen
      (∃ₛ newPtr : BitVec 64,
        RustVecU8AtPtr block vecPtr newCap newPtr (vecU8ResizeZeroBytes bs newLen) maxReq) ∗
      heapOut newCap

private theorem resize_core_to_fast {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {block : BitVec 64 → Nat → SepProp}
    {vecPtr oldPtr : BitVec 64} {cap newLen : Nat} {bs : List (BitVec 8)} {maxReq : Nat}
    (hcore : AbiCallOk onExit entry ctx
      (vecU8ResizeCoreSpec block emp (fun _ => emp) (fun _ => False) 0 vecPtr oldPtr cap newLen bs maxReq)) :
    AbiCallOk onExit entry ctx
      (vecU8ResizeZeroFastSpec block vecPtr oldPtr cap newLen bs maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecU8ResizeZeroFastSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 newLen ∧ newLen ≤ cap⌝ ∗ _) (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hle⟩ => ?_
  have hcall := hcore rb 64 hsp (by dsimp [vecU8ResizeCoreSpec]; omega)
  dsimp only [vecU8ResizeCoreSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · have hp : rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 newLen ∧
        (cap < newLen → Pure.rawVecGrowCap cap newLen ≤ maxReq ∧
          Pure.rawVecGrowCap cap newLen ≤ 2 ^ 62 ∧ False) :=
      ⟨hx0, hx1, fun h => by omega⟩
    refine Entails.trans ?_ (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 newLen ∧
          (cap < newLen → Pure.rawVecGrowCap cap newLen ≤ maxReq ∧
            Pure.rawVecGrowCap cap newLen ≤ 2 ^ 62 ∧ False)⌝ ∗
          RustVecU8AtPtr block vecPtr cap oldPtr bs maxReq ∗ emp)) ⊢ _)
    rw [eq_true hp, pure_true, emp_sepConj, sepConj_emp]; sep_perm
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    simp only [hle, ↓reduceIte, sepConj_emp]; sep_perm

private theorem resize_core_to_pool {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    (ops : RawVecPoolOps B onExit pl)
    {vecPtr oldPtr : BitVec 64} {oldCap newLen : Nat} {bs : List (BitVec 8)} {b : B} {maxReq : Nat}
    (hcore : AbiCallOk onExit entry ctx
      (vecU8ResizeCoreSpec ops.Block (ops.Heap b)
        (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
        (fun nc => ops.CanGrow b 1 1 oldCap nc)
        (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        vecPtr oldPtr oldCap newLen bs maxReq)) :
    AbiCallOk onExit entry ctx
      (vecU8ResizeZeroPoolSpec ops vecPtr oldPtr oldCap newLen bs b maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hcall := hcore rb (176 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
    (by dsimp [vecU8ResizeCoreSpec]; omega)
  dsimp only [vecU8ResizeZeroPoolSpec, vecU8ResizeCoreSpec] at hcall ⊢
  refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hcall)
  intro pc'
  refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
  dsimp only [vecU8ResizeNewCap, vecU8ResizeAfterBudget]
  by_cases hle : newLen ≤ oldCap
  · simp only [hle, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      RustVecU8AtPtr ops.Block vecPtr oldCap oldPtr (vecU8ResizeZeroBytes bs newLen) maxReq ∗ _) ?_
    refine Entails.trans
      (sepConj_mono_left _ (sepExists_intro
        (fun p => RustVecU8AtPtr ops.Block vecPtr oldCap p (vecU8ResizeZeroBytes bs newLen) maxReq) oldPtr)) ?_
    sep_perm
  · simp only [hle, ↓reduceIte]; sep_perm

private theorem reaches_pure_4th_res {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem toNat_ofNat64_res {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem sub_ofNat64_res {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, toNat_ofNat64_res (by omega), toNat_ofNat64_res ha]; exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, toNat_ofNat64_res ha, toNat_ofNat64_res (by omega),
    toNat_ofNat64_res (by omega)]

private theorem add_ofNat64_res {a b : Nat} (hsum : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat64_res (by omega : a < 2 ^ 64),
    toNat_ofNat64_res (by omega : b < 2 ^ 64), toNat_ofNat64_res hsum, Nat.mod_eq_of_lt hsum]

private theorem cap_lt64_res {cap : Nat} {ptr : BitVec 64} (hnz : ptr ≠ 0#64)
    (hpos : 0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
      ptr.toNat + 1 * cap ≤ 2 ^ 64) : cap < 2 ^ 64 := by
  by_cases hc : 0 < cap
  · have := AtomSep.ABI.Rust.ptr_pos_of_ne_zero hnz; obtain ⟨_, _, hbnd⟩ := hpos hc; omega
  · omega

private theorem newLen_lt64_res {oldCap newLen maxReq : Nat} {P : Nat → Prop}
    (hcap64 : oldCap < 2 ^ 64)
    (hgrow : oldCap < newLen → Pure.rawVecGrowCap oldCap newLen ≤ maxReq ∧
      Pure.rawVecGrowCap oldCap newLen ≤ 2 ^ 62 ∧ P (Pure.rawVecGrowCap oldCap newLen)) :
    newLen < 2 ^ 64 := by
  by_cases hle : newLen ≤ oldCap
  · omega
  · obtain ⟨_, h62, _⟩ := hgrow (by omega)
    have := Pure.rawVecGrowCap_ge_req oldCap newLen; omega

private theorem pack_raw_vec_res (block : BitVec 64 → Nat → SepProp)
    {vecPtr ptr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} {maxReq : Nat}
    (hnz : vecPtr ≠ 0#64) (hal : vecPtr.toNat % 8 = 0) (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
      RustVecBufOwn block 1 cap ptr bs maxReq) ⊢
      RustRawVecAt block 1 vecPtr cap ptr bs maxReq := by
  unfold RustRawVecAt
  exact pure_sepConj_intro_left ⟨hnz, hal, by omega⟩ Entails.rfl

private theorem uninit_split1_res {ptr : BitVec 64} {cap len : Nat}
    (hfit : len + 1 ≤ cap) (hcap64 : cap < 2 ^ 64) :
    ptsToUninit (ptr + BitVec.ofNat 64 len) (1 * cap - len) =
      (ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) (1 * cap - (len + 1))) := by
  rw [show 1 * cap - len = 1 + (1 * cap - (len + 1)) by omega,
      ptsToUninit_add (by omega), BitVec.add_assoc, add_ofNat64_res (by omega)]

private theorem uninit_split_ms_res {ptr : BitVec 64} {cap len newLen : Nat}
    (hge2 : 2 ≤ newLen - len) (hle : newLen ≤ cap) (hcap64 : cap < 2 ^ 64) :
    ptsToUninit (ptr + BitVec.ofNat 64 len) (1 * cap - len) =
      (ptsToUninit (ptr + BitVec.ofNat 64 len) (newLen - len - 1) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (newLen - 1)) 1 ∗
        ptsToUninit (ptr + BitVec.ofNat 64 newLen) (1 * cap - newLen)) := by
  have h1 := ptsToUninit_add (addr := ptr + BitVec.ofNat 64 len)
    (m := newLen - len - 1) (n := 1 + (1 * cap - newLen)) (by omega)
  have h2 := ptsToUninit_add (addr := ptr + BitVec.ofNat 64 (newLen - 1))
    (m := 1) (n := 1 * cap - newLen) (by omega)
  rw [show newLen - len - 1 + (1 + (1 * cap - newLen)) = 1 * cap - len by omega,
      BitVec.add_assoc, add_ofNat64_res (by omega),
      show len + (newLen - len - 1) = newLen - 1 by omega] at h1
  rw [BitVec.add_assoc, add_ofNat64_res (by omega),
      show newLen - 1 + 1 = newLen by omega] at h2
  rw [h1, h2]

private theorem pack_buf_zero_ext1 (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (hpos : 0 < cap) (hfit : bs.length + 1 ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hreq : 1 * cap ≤ maxReq) (hnz : ptr ≠ 0#64) (hlt : ptr.toNat < 2 ^ 63)
    (hal : ptr.toNat % 16 = 0) (hva : ptr.toNat + 1 * cap ≤ USER_VA_LIMIT)
    (hbnd : ptr.toNat + 1 * cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full [BitVec.truncate 8 (0#64 : BitVec 64)] ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + 1)) (1 * cap - (bs.length + 1)) ∗
      block ptr (1 * cap)) ⊢
      RustVecBufOwn block 1 cap ptr (bs ++ List.replicate 1 0#8) maxReq := by
  have hjoin : (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full [BitVec.truncate 8 (0#64 : BitVec 64)]) =
      ptsTo ptr .full (bs ++ [0#8]) := by
    change (ptsTo ptr .full bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full [0#8]) = _
    exact (ptsTo_append (by simp; omega)).symm
  rw [RustVecBufOwn.pos_eq hpos ptr (bs ++ List.replicate 1 0#8)]
  simp only [List.replicate_one, List.length_append, List.length_singleton]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full [BitVec.truncate 8 (0#64 : BitVec 64)]) ∗ _) ?_
  rw [hjoin]
  exact pure_sepConj_intro_left ⟨by omega, hreq, hnz, hlt, fun _ => ⟨hal, hva, hbnd⟩⟩ Entails.rfl

private theorem pack_buf_zero_ext_ms (block : BitVec 64 → Nat → SepProp)
    {cap newLen : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (hpos : 0 < cap) (hge2 : 2 ≤ newLen - bs.length) (hle : newLen ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hreq : 1 * cap ≤ maxReq) (hnz : ptr ≠ 0#64) (hlt : ptr.toNat < 2 ^ 63)
    (hal : ptr.toNat % 16 = 0) (hva : ptr.toNat + 1 * cap ≤ USER_VA_LIMIT)
    (hbnd : ptr.toNat + 1 * cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full (List.replicate (newLen - bs.length - 1) 0#8) ∗
      ptsTo (ptr + BitVec.ofNat 64 (newLen - 1)) .full [BitVec.truncate 8 (0#64 : BitVec 64)] ∗
      ptsToUninit (ptr + BitVec.ofNat 64 newLen) (1 * cap - newLen) ∗
      block ptr (1 * cap)) ⊢
      RustVecBufOwn block 1 cap ptr (bs ++ List.replicate (newLen - bs.length) 0#8) maxReq := by
  let dm1 := newLen - bs.length - 1
  have hrep : List.replicate dm1 (0#8 : BitVec 8) ++ [0#8] =
      List.replicate (newLen - bs.length) 0#8 := by
    rw [show newLen - bs.length = dm1 + 1 by omega, List.replicate_succ']
  have haddr : ptr + BitVec.ofNat 64 (newLen - 1) =
      (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (List.replicate dm1 (0#8 : BitVec 8)).length := by
    rw [List.length_replicate, BitVec.add_assoc, add_ofNat64_res (by omega),
      show bs.length + dm1 = newLen - 1 by omega]
  have hjoin : (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full (List.replicate dm1 0#8) ∗
      ptsTo (ptr + BitVec.ofNat 64 (newLen - 1)) .full [BitVec.truncate 8 (0#64 : BitVec 64)]) =
      ptsTo ptr .full (bs ++ List.replicate (newLen - bs.length) 0#8) := by
    change (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full (List.replicate dm1 0#8) ∗
      ptsTo (ptr + BitVec.ofNat 64 (newLen - 1)) .full [0#8]) = _
    rw [haddr, ← ptsTo_append (addr := ptr + BitVec.ofNat 64 bs.length) (dq := .full)
      (bs1 := List.replicate dm1 0#8) (bs2 := [0#8]) (by simp; omega),
      hrep, ← ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := bs) (bs2 := List.replicate (newLen - bs.length) 0#8) (by simp; omega)]
  have hlenOut : (bs ++ List.replicate (newLen - bs.length) 0#8).length = newLen := by simp; omega
  rw [RustVecBufOwn.pos_eq hpos ptr (bs ++ List.replicate (newLen - bs.length) 0#8), hlenOut]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full (List.replicate dm1 0#8) ∗
      ptsTo (ptr + BitVec.ofNat 64 (newLen - 1)) .full [BitVec.truncate 8 (0#64 : BitVec 64)]) ∗ _) ?_
  rw [hjoin]
  exact pure_sepConj_intro_left ⟨by omega, hreq, hnz, hlt, fun _ => ⟨hal, hva, hbnd⟩⟩ Entails.rfl

private theorem zero8_or_wzr :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64))))) = 0#8 := rfl

private theorem ms_bnd_res {ptr : BitVec 64} {cap len newLen : Nat}
    (hge2 : 2 ≤ newLen - len) (hle : newLen ≤ cap)
    (hbnd : ptr.toNat + 1 * cap ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 len).toNat + (BitVec.ofNat 64 (newLen - len - 1)).toNat ≤ 2 ^ 64 := by
  rw [toNat_ofNat64_res (by omega), BitVec.toNat_add, toNat_ofNat64_res (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem ptsToU64_uninit_res (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  ptsTo_uninit_of_full addr (leBytes64 v)

private theorem reaches_ret_vec_u8 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {rb0 rb' : MachineRegs} {drStackNeed cap maxReq : Nat}
    {vecPtr ptr : BitVec 64} {bs : List (BitVec 8)}
    {block : BitVec 64 → Nat → SepProp} {frame : SepProp}
    (hcs : CalleeSavedPreserved rb0 rb')
    (hvec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length = 1 * bs.length) :
    Reaches onExit rb0.x30
      (ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp (64 + drStackNeed) ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        RustVecBufOwn block 1 cap ptr bs maxReq ∗ frame)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreservedFor .sysv rb0 rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow rb0.sp (64 + drStackNeed) ∗
          RustVecU8AtPtr block vecPtr cap ptr bs maxReq ∗ frame) := by
  refine Reaches.mono_pre ?_ (Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs ?_
  unfold RustVecU8AtPtr RustVecAtPtr
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full ptr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      RustVecBufOwn block 1 cap ptr bs maxReq) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hvec Entails.rfl)) ?_
  sep_frame

/-! ## 4. Shared `[0x30, 0x84)` Zero-Fill & Epilogue Continuation -/

private theorem vec_u8_resize_zero_fill_tail {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven_ms : pl.veneerAt resizeZeroFillSubAtom.id 0x54 = none)
    (hcode_zf : ctx ⊢ CodeAtomRangeLoaded resizeZeroFillSubAtom pl 0x30 0x84)
    (hmemset : AbiCallOk onExit (pl.symAddr resizeMemsetSym) ctx memsetUninitSpec)
    (block : BitVec 64 → Nat → SepProp) (frame : SepProp)
    (drStackNeed : Nat) (rb0 : MachineRegs) {rbCur : MachineRegs}
    {vecPtr ptr : BitVec 64} {cap newLen : Nat} {bs : List (BitVec 8)} {maxReq : Nat}
    (hsp : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 64 ≤ rb0.sp.toNat)
    (hcur_sp : rbCur.sp = rb0.sp - 64#64)
    (hcur_x0 : rbCur.x0 = vecPtr)
    (hcur_x19 : rbCur.x19 = BitVec.ofNat 64 bs.length)
    (hcur_x20 : rbCur.x20 = BitVec.ofNat 64 (newLen - bs.length))
    (hcur_cs : CalleeSavedPreserved
      { rb0 with x19 := rbCur.x19, x20 := rbCur.x20, x21 := rbCur.x21,
                 x22 := rbCur.x22, x29 := rbCur.x29, sp := rbCur.sp } rbCur)
    (hv_nz : vecPtr ≠ 0#64) (hv_al : vecPtr.toNat % 8 = 0) (hv_bnd : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hcap_pos : 0 < cap) (hlt_len : bs.length < newLen) (hle_cap : newLen ≤ cap)
    (hcap64 : cap < 2 ^ 64)
    (hcap_max : 1 * cap ≤ maxReq) (hptr_nz : ptr ≠ 0#64) (hptr_lt63 : ptr.toNat < 2 ^ 63)
    (hptr_al : ptr.toNat % 16 = 0) (hptr_va : ptr.toNat + 1 * cap ≤ USER_VA_LIMIT)
    (hptr_bnd : ptr.toNat + 1 * cap ≤ 2 ^ 64) :
    Reaches onExit (pl.atomAddr resize160CanonAtomId + 0x30#64)
      (ctx ∗ regsOwn rbCur ∗ StackBelow (rb0.sp - 64#64) (64 + drStackNeed - 64) ∗
        ptsToUninit (rb0.sp - 64#64) 8 ∗ ptsToUninit (rb0.sp - 64#64 + 8#64) 8 ∗
        ptsTo (rb0.sp - 64#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 64#64 + 32#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 64#64 + 48#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (1 * cap - bs.length) ∗
        block ptr (1 * cap) ∗ frame)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (64 + drStackNeed) ∗
          RustVecU8AtPtr block vecPtr cap ptr (vecU8ResizeZeroBytes bs newLen) maxReq ∗ frame) := by
  have hnot_le_len : ¬ (newLen ≤ bs.length) := by omega
  have hcur_sp_align : (rb0.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 64 + rb0.sp.toNat) % 2 ^ 64 % 16 = 0; omega
  rw [← hcur_sp] at hcur_sp_align ⊢
  sym_steps to 0x3c
  rw [hcur_x0, hcur_x19, hcur_x20]
  sym_branch hbr_lt2
  · have hnew1 : newLen = bs.length + 1 := by
      simp only [decide_eq_true_eq, BitVec.lt_def,
        toNat_ofNat64_res (by omega : newLen - bs.length < 2 ^ 64)] at hbr_lt2
      change newLen - bs.length < 2 at hbr_lt2; omega
    subst hnew1
    sep_rw [uninit_split1_res hle_cap hcap64]
    sym_steps
    rw [hcur_sp]
    stack_frame join (rb0.sp - 64#64)
    sym_stack_free
    rw [add_ofNat64_res (a := bs.length) (b := 1) (by omega)]
    sep_apply (pack_buf_zero_ext1 block hcap_pos hle_cap hcap64 hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd)
    have hlen1 : (bs ++ [0#8]).length = bs.length + 1 := by simp
    simp only [vecU8ResizeZeroBytes, hnot_le_len, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [← hlen1]
    refine Reaches.mono_pre ?_
      (reaches_ret_vec_u8 (ctx := ctx) (rb' := ?_) ?_ ⟨hv_nz, hv_al, hv_bnd, by omega⟩)
    · sep_frame; exact sepConj_elim_right _ _
    · exact { hcur_cs with
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl,
        sp_eq := BitVec.sub_add_cancel rb0.sp 64#64 }
  · have hge2 : 2 ≤ newLen - bs.length := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def,
        toNat_ofNat64_res (by omega : newLen - bs.length < 2 ^ 64)] at hbr_lt2
      change ¬ (newLen - bs.length < 2) at hbr_lt2; omega
    sep_rw [uninit_split_ms_res hge2 hle_cap hcap64]
    sym_steps to 0x54
    have hdm1_eq := sub_ofNat64_res (a := newLen - bs.length) (b := 1) (by omega) (by omega)
    rw [hdm1_eq]
    have hdm1_toNat := toNat_ofNat64_res (n := newLen - bs.length - 1) (by omega)
    have hms_bnd := ms_bnd_res hge2 hle_cap hptr_bnd
    sym_call hmemset
    rw [hdm1_toNat, zero8_or_wzr]
    have hadd_m1 : BitVec.ofNat 64 (newLen - bs.length - 1) + BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (newLen - 1) := by
      rw [add_ofNat64_res (by omega), show newLen - bs.length - 1 + bs.length = newLen - 1 by omega]
    have hadd_1 : BitVec.ofNat 64 (newLen - 1) + 1#64 = BitVec.ofNat 64 newLen := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_ofNat64_res (by omega),
        show newLen - 1 + 1 = newLen by omega]
    sym_steps to 0x64
    rw [hadd_m1]
    sym_steps
    rw [hcur_sp]
    stack_frame join (rb0.sp - 64#64)
    sym_stack_free
    rw [hadd_1]
    sep_apply (pack_buf_zero_ext_ms block hcap_pos hge2 hle_cap hcap64 hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd)
    have hlen_res : (bs ++ List.replicate (newLen - bs.length) 0#8).length = newLen := by simp; omega
    simp only [vecU8ResizeZeroBytes, hnot_le_len, ↓reduceIte]
    rw [← hlen_res]
    refine Reaches.mono_pre ?_
      (reaches_ret_vec_u8 (ctx := ctx) (rb' := ?_) ?_ ⟨hv_nz, hv_al, hv_bnd, by omega⟩)
    · sep_frame; exact sepConj_elim_right _ _
    · exact { hcur_cs with
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl,
        sp_eq := BitVec.sub_add_cancel rb0.sp 64#64,
        d8_eq := hcs.toSysv.d8_eq.trans hcur_cs.d8_eq,
        d9_eq := hcs.toSysv.d9_eq.trans hcur_cs.d9_eq,
        d10_eq := hcs.toSysv.d10_eq.trans hcur_cs.d10_eq,
        d11_eq := hcs.toSysv.d11_eq.trans hcur_cs.d11_eq,
        d12_eq := hcs.toSysv.d12_eq.trans hcur_cs.d12_eq,
        d13_eq := hcs.toSysv.d13_eq.trans hcur_cs.d13_eq,
        d14_eq := hcs.toSysv.d14_eq.trans hcur_cs.d14_eq,
        d15_eq := hcs.toSysv.d15_eq.trans hcur_cs.d15_eq }

/-! ## 5. Canonical `160` B Variant (`memset` + 3-Arg `do_reserve_and_handle`) -/

private theorem vec_u8_resize_160_core_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : ∀ off, pl.veneerAt resize160CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded resize160CanonAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr resizeMemsetSym) ctx memsetUninitSpec)
    (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (vecPtr oldPtr : BitVec 64) (oldCap newLen : Nat) (bs : List (BitVec 8)) (maxReq : Nat)
    (hdoReserve : oldCap < newLen →
      AbiCallOk onExit (pl.symAddr resizeDoReserveSym) ctx
        (resizeDoReserve3CoreSpec block heapIn heapOut canGrow drStackNeed vecPtr oldPtr oldCap bs maxReq)) :
    AbiCallOk onExit (pl.atomAddr resize160CanonAtom.id) ctx
      (vecU8ResizeCoreSpec block heapIn heapOut canGrow drStackNeed vecPtr oldPtr oldCap newLen bs maxReq) := by
  have hven_ms := hven 0x54
  have hven_dr := hven 0x90
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecU8ResizeCoreSpec]
  refine reaches_pure_4th_res fun ⟨hx0, hx1, hgrow_pre⟩ => ?_
  subst hx0
  refine Reaches.assert_pure
    (φ := rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ bs.length = 1 * bs.length)
    (by unfold RustVecU8AtPtr RustVecAtPtr; sep_frame)
    fun ⟨hv_nz, hv_al, hv_bnd, _⟩ => ?_
  refine Reaches.assert_pure
    (φ := bs.length ≤ 1 * oldCap ∧ 1 * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
      (0 < oldCap → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 1 * oldCap ≤ USER_VA_LIMIT ∧
        oldPtr.toNat + 1 * oldCap ≤ 2 ^ 64))
    (by unfold RustVecU8AtPtr RustVecAtPtr RustVecBufOwn; sep_frame)
    fun ⟨hbs_le, hcap_max, hptr_nz, hptr_lt63, hcap_ok⟩ => ?_
  have hcap64 : oldCap < 2 ^ 64 := cap_lt64_res hptr_nz hcap_ok
  have hnew64 : newLen < 2 ^ 64 := newLen_lt64_res hcap64 hgrow_pre
  have hspare := sub_ofNat64_res (a := oldCap) (b := bs.length) (by omega) hcap64
  unfold RustVecU8AtPtr RustVecAtPtr
  sym_stack_alloc 64
  stack_frame split (rb.sp - 64#64) [8, 8, 16, 16, 16]
  sym_steps to 0x1c
  rw [hx1]
  sym_branch hbr_ls
  · -- Case 1: `newLen ≤ bs.length` (truncate in place)
    have hle_len : newLen ≤ bs.length := by
      simp only [decide_eq_true_eq, BitVec.le_def, toNat_ofNat64_res hnew64,
        toNat_ofNat64_res (by omega : bs.length < 2 ^ 64)] at hbr_ls
      exact hbr_ls
    have hle_cap : newLen ≤ oldCap := by omega
    sym_steps
    stack_frame join (rb.sp - 64#64)
    sym_stack_free
    sym_bupd [RustVecBufOwn.truncate newLen hle_len]
    simp only [hle_cap, ↓reduceIte, vecU8ResizeZeroBytes, hle_len, List.length_take_of_le hle_len]
    sym_ret
    exact ⟨hv_nz, hv_al, by omega⟩
  · -- `bs.length < newLen`
    have hlt_len : bs.length < newLen := by
      simp only [decide_eq_false_iff_not, BitVec.le_def, toNat_ofNat64_res hnew64,
        toNat_ofNat64_res (by omega : bs.length < 2 ^ 64)] at hbr_ls
      omega
    have hnot_le_len : ¬ (newLen ≤ bs.length) := by omega
    have hdiff := sub_ofNat64_res (a := newLen) (b := bs.length) (by omega) hnew64
    sym_steps to 0x2c
    sym_branch hbr_hi
    · -- Case 3: `oldCap < newLen` (reserve, then zero-fill)
      have hgt_cap : oldCap < newLen := by
        rw [hdiff, hspare] at hbr_hi
        simp only [decide_eq_true_eq, BitVec.lt_def,
          toNat_ofNat64_res (by omega : oldCap - bs.length < 2 ^ 64),
          toNat_ofNat64_res (by omega : newLen - bs.length < 2 ^ 64)] at hbr_hi
        omega
      have hnot_le_cap : ¬ (newLen ≤ oldCap) := by omega
      obtain ⟨hnew_max, hnew62, hcan⟩ := hgrow_pre hgt_cap
      let newCap := Pure.rawVecGrowCap oldCap newLen
      have hnew_pos : 0 < newCap := Pure.rawVecGrowCap_pos oldCap newLen
      have hnew_ge : newLen ≤ newCap := Pure.rawVecGrowCap_ge_req oldCap newLen
      have hnewCap64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
      sym_steps to 0x90
      rw [hdiff]
      have hsum_eq : (BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat = newLen := by
        rw [toNat_ofNat64_res (by omega), toNat_ofNat64_res (by omega)]; omega
      have hnew_max' : Pure.rawVecGrowCap oldCap
          ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat) ≤ maxReq := by
        rw [hsum_eq]; exact hnew_max
      have hnew62' : Pure.rawVecGrowCap oldCap
          ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat) ≤ 2 ^ 62 := by
        rw [hsum_eq]; exact hnew62
      have hcan' : canGrow (Pure.rawVecGrowCap oldCap
          ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat)) := by
        rw [hsum_eq]; exact hcan
      sep_apply (pack_raw_vec_res block hv_nz hv_al hv_bnd)
      sym_call (hdoReserve hgt_cap)
      rw [hsum_eq]
      sym_open_inv as ⟨newPtr⟩
      unfold RustRawVecAt
      refine Reaches.assert_pure
        (φ := bs.length ≤ 1 * newCap ∧ 1 * newCap ≤ maxReq ∧ newPtr ≠ 0#64 ∧ newPtr.toNat < 2 ^ 63 ∧
          (0 < newCap → newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 1 * newCap ≤ USER_VA_LIMIT ∧
            newPtr.toNat + 1 * newCap ≤ 2 ^ 64))
        (by unfold RustVecBufOwn; sep_frame)
        fun ⟨_, hnp_max, hnp_nz, hnp_lt63, hnp_ok⟩ => ?_
      obtain ⟨hnp_al, hnp_va, hnp_bnd⟩ := hnp_ok hnew_pos
      rw [RustVecBufOwn.pos_eq hnew_pos newPtr bs]
      sym_steps to 0x30
      have hcode_zf := Entails.trans hcode (resize160_slice_zero_fill pl)
      sym_bupd [ptsToU64_uninit_res (rb.sp - 64#64 + 8#64) rb.x0]
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
        (vec_u8_resize_zero_fill_tail hven_ms hcode_zf hmemset block (heapOut newCap) drStackNeed rb (rbCur := ?_)
          hsp hsp_bound ?_ ?_ ?_ ?_ ?_
          hv_nz hv_al hv_bnd hnew_pos hlt_len hnew_ge hnewCap64
          hnp_max hnp_nz hnp_lt63 hnp_al hnp_va hnp_bnd))
      · sep_frame; exact sepConj_elim_right _ _
      · intro pc'
        refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        simp only [hnot_le_cap, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢
          RustVecU8AtPtr block rb.x0 newCap newPtr (vecU8ResizeZeroBytes bs newLen) maxReq ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepExists_intro
          (fun p => RustVecU8AtPtr block rb.x0 newCap p (vecU8ResizeZeroBytes bs newLen) maxReq) newPtr)) ?_
        unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { hcs.toSysv with
          x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl }
    · -- Case 2: `bs.length < newLen ≤ oldCap` (in-capacity zero-fill)
      have hle_cap : newLen ≤ oldCap := by
        rw [hdiff, hspare] at hbr_hi
        simp only [decide_eq_false_iff_not, BitVec.lt_def,
          toNat_ofNat64_res (by omega : oldCap - bs.length < 2 ^ 64),
          toNat_ofNat64_res (by omega : newLen - bs.length < 2 ^ 64)] at hbr_hi
        omega
      have hcap_pos : 0 < oldCap := by omega
      obtain ⟨hptr_al, hptr_va, hptr_bnd⟩ := hcap_ok hcap_pos
      rw [RustVecBufOwn.pos_eq hcap_pos oldPtr bs, hdiff]
      have hcode_zf := Entails.trans hcode (resize160_slice_zero_fill pl)
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
        (vec_u8_resize_zero_fill_tail hven_ms hcode_zf hmemset block heapIn drStackNeed rb (rbCur := ?_)
          hsp hsp_bound ?_ ?_ ?_ ?_ ?_
          hv_nz hv_al hv_bnd hcap_pos hlt_len hle_cap hcap64
          hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd))
      · sep_frame; exact sepConj_elim_right _ _
      · intro pc'
        refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        simp only [hle_cap, ↓reduceIte]; unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
      · rfl
      · rfl
      · rfl
      · rfl
      · exact {}

/-- Allocation-free (truncate / in-capacity zero-extend) theorem for any `160` B
    `Vec<u8>::resize(_, 0)` atom matching `VecU8Resize160AtomOk`. -/
theorem vec_u8_resize_160_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memsetTarget : TargetRef := .sym "memset" false)
    (hok : VecU8Resize160AtomOk doReserveTarget atom memsetTarget)
    (hndef_ms : pl.isUndefWeakTarget memsetTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemset : AbiCallOk onExit (pl.targetBase memsetTarget) ctx memsetUninitSpec)
    (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (cap newLen : Nat) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8ResizeZeroFastSpec block vecPtr oldPtr cap newLen bs maxReq) := by
  let pl' := resizeTplPlacement pl resize160CanonAtom.id atom.id memsetTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded resize160CanonAtom pl' := by
    rw [← resize_branch26_loaded_eq pl atom resize160CanonAtom memsetTarget doReserveTarget
      0x90 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_ms hndef_dr hven]
    exact hcode
  have hms' : AbiCallOk onExit (pl'.symAddr resizeMemsetSym) ctx memsetUninitSpec := by
    simpa [pl', resizeTplPlacement] using hmemset
  have hcore := vec_u8_resize_160_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hms'
    block emp (fun _ => emp) (fun _ => False) 0 vecPtr oldPtr cap newLen bs maxReq
    (fun _ => by
      apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [resizeDoReserve3CoreSpec]
      exact reaches_pure_4th_res fun ⟨_, _, _, hf⟩ => False.elim hf)
  exact resize_core_to_fast (by simpa [pl', resizeTplPlacement] using hcore)

/-- Unified pool-polymorphic theorem for any `160` B `Vec<u8>::resize(_, 0)` atom matching
    `VecU8Resize160AtomOk`, parameterized by `crateDoReserveU8PoolSpec` at `doReserveTarget`. -/
theorem vec_u8_resize_160_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memsetTarget : TargetRef := .sym "memset" false)
    (hok : VecU8Resize160AtomOk doReserveTarget atom memsetTarget)
    (hndef_ms : pl.isUndefWeakTarget memsetTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemset : AbiCallOk onExit (pl.targetBase memsetTarget) ctx memsetUninitSpec)
    (vecPtr oldPtr : BitVec 64) (oldCap newLen : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdoReserve : oldCap < newLen →
      AbiCallOk onExit (pl.targetBase doReserveTarget) ctx
        (crateDoReserveU8PoolSpec ops vecPtr oldPtr oldCap bs b maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8ResizeZeroPoolSpec ops vecPtr oldPtr oldCap newLen bs b maxReq) := by
  let pl' := resizeTplPlacement pl resize160CanonAtom.id atom.id memsetTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded resize160CanonAtom pl' := by
    rw [← resize_branch26_loaded_eq pl atom resize160CanonAtom memsetTarget doReserveTarget
      0x90 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_ms hndef_dr hven]
    exact hcode
  have hms' : AbiCallOk onExit (pl'.symAddr resizeMemsetSym) ctx memsetUninitSpec := by
    simpa [pl', resizeTplPlacement] using hmemset
  have hdr' : oldCap < newLen →
      AbiCallOk onExit (pl'.symAddr resizeDoReserveSym) ctx
        (resizeDoReserve3CoreSpec ops.Block (ops.Heap b)
          (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
          (fun nc => ops.CanGrow b 1 1 oldCap nc)
          (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
          vecPtr oldPtr oldCap bs maxReq) := by
    intro hgt
    rw [show pl'.symAddr resizeDoReserveSym = pl.targetBase doReserveTarget by
      simp [pl', resizeTplPlacement, resize_syms_ne]]
    exact hdoReserve hgt
  have hcore := vec_u8_resize_160_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hms'
    ops.Block (ops.Heap b)
    (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
    (fun nc => ops.CanGrow b 1 1 oldCap nc)
    (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    vecPtr oldPtr oldCap newLen bs maxReq hdr'
  exact resize_core_to_pool ops (by simpa [pl', resizeTplPlacement] using hcore)

/-! ## 5. Canonical `168` B Variant (`memset` + 5-Arg `do_reserve_and_handle`) -/

private theorem vec_u8_resize_168_core_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : ∀ off, pl.veneerAt resize168CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded resize168CanonAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr resizeMemsetSym) ctx memsetUninitSpec)
    (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (vecPtr oldPtr : BitVec 64) (oldCap newLen : Nat) (bs : List (BitVec 8)) (maxReq : Nat)
    (hdoReserve : oldCap < newLen →
      AbiCallOk onExit (pl.symAddr resizeDoReserveSym) ctx
        (resizeDoReserve5CoreSpec block heapIn heapOut canGrow drStackNeed vecPtr oldPtr oldCap bs maxReq)) :
    AbiCallOk onExit (pl.atomAddr resize168CanonAtom.id) ctx
      (vecU8ResizeCoreSpec block heapIn heapOut canGrow drStackNeed vecPtr oldPtr oldCap newLen bs maxReq) := by
  have hven_ms := hven 0x54
  have hven_dr := hven 0x98
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecU8ResizeCoreSpec]
  refine reaches_pure_4th_res fun ⟨hx0, hx1, hgrow_pre⟩ => ?_
  subst hx0
  refine Reaches.assert_pure
    (φ := rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ bs.length = 1 * bs.length)
    (by unfold RustVecU8AtPtr RustVecAtPtr; sep_frame)
    fun ⟨hv_nz, hv_al, hv_bnd, _⟩ => ?_
  refine Reaches.assert_pure
    (φ := bs.length ≤ 1 * oldCap ∧ 1 * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
      (0 < oldCap → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 1 * oldCap ≤ USER_VA_LIMIT ∧
        oldPtr.toNat + 1 * oldCap ≤ 2 ^ 64))
    (by unfold RustVecU8AtPtr RustVecAtPtr RustVecBufOwn; sep_frame)
    fun ⟨hbs_le, hcap_max, hptr_nz, hptr_lt63, hcap_ok⟩ => ?_
  have hcap64 : oldCap < 2 ^ 64 := cap_lt64_res hptr_nz hcap_ok
  have hnew64 : newLen < 2 ^ 64 := newLen_lt64_res hcap64 hgrow_pre
  have hspare := sub_ofNat64_res (a := oldCap) (b := bs.length) (by omega) hcap64
  unfold RustVecU8AtPtr RustVecAtPtr
  sym_stack_alloc 64
  stack_frame split (rb.sp - 64#64) [8, 8, 16, 16, 16]
  sym_steps to 0x1c
  rw [hx1]
  sym_branch hbr_ls
  · -- Case 1: `newLen ≤ bs.length` (truncate in place)
    have hle_len : newLen ≤ bs.length := by
      simp only [decide_eq_true_eq, BitVec.le_def, toNat_ofNat64_res hnew64,
        toNat_ofNat64_res (by omega : bs.length < 2 ^ 64)] at hbr_ls
      exact hbr_ls
    have hle_cap : newLen ≤ oldCap := by omega
    sym_steps
    stack_frame join (rb.sp - 64#64)
    sym_stack_free
    sym_bupd [RustVecBufOwn.truncate newLen hle_len]
    simp only [hle_cap, ↓reduceIte, vecU8ResizeZeroBytes, hle_len, List.length_take_of_le hle_len]
    sym_ret
    exact ⟨hv_nz, hv_al, by omega⟩
  · -- `bs.length < newLen`
    have hlt_len : bs.length < newLen := by
      simp only [decide_eq_false_iff_not, BitVec.le_def, toNat_ofNat64_res hnew64,
        toNat_ofNat64_res (by omega : bs.length < 2 ^ 64)] at hbr_ls
      omega
    have hnot_le_len : ¬ (newLen ≤ bs.length) := by omega
    have hdiff := sub_ofNat64_res (a := newLen) (b := bs.length) (by omega) hnew64
    sym_steps to 0x2c
    sym_branch hbr_hi
    · -- Case 3: `oldCap < newLen` (reserve 5-arg, then zero-fill)
      have hgt_cap : oldCap < newLen := by
        rw [hdiff, hspare] at hbr_hi
        simp only [decide_eq_true_eq, BitVec.lt_def,
          toNat_ofNat64_res (by omega : oldCap - bs.length < 2 ^ 64),
          toNat_ofNat64_res (by omega : newLen - bs.length < 2 ^ 64)] at hbr_hi
        omega
      have hnot_le_cap : ¬ (newLen ≤ oldCap) := by omega
      obtain ⟨hnew_max, hnew62, hcan⟩ := hgrow_pre hgt_cap
      let newCap := Pure.rawVecGrowCap oldCap newLen
      have hnew_pos : 0 < newCap := Pure.rawVecGrowCap_pos oldCap newLen
      have hnew_ge : newLen ≤ newCap := Pure.rawVecGrowCap_ge_req oldCap newLen
      have hnewCap64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
      sym_steps to 0x98
      rw [hdiff]
      have hsum_eq : (BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat = newLen := by
        rw [toNat_ofNat64_res (by omega), toNat_ofNat64_res (by omega)]; omega
      have hgen1 : Pure.rawVecGrowCapGen 1 oldCap newLen = newCap := by rw [Pure.rawVecGrowCapGen_eq_u8]
      have hnew_max' : 1 * Pure.rawVecGrowCapGen 1 oldCap
          ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat) ≤ maxReq := by
        rw [hsum_eq, hgen1, Nat.one_mul]; exact hnew_max
      have hnew62' : 1 * Pure.rawVecGrowCapGen 1 oldCap
          ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat) ≤ 2 ^ 62 := by
        rw [hsum_eq, hgen1, Nat.one_mul]; exact hnew62
      have hcan' : canGrow (Pure.rawVecGrowCapGen 1 oldCap
          ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (newLen - bs.length)).toNat)) := by
        rw [hsum_eq, hgen1]; exact hcan
      sep_apply (pack_raw_vec_res block hv_nz hv_al hv_bnd)
      sym_call (hdoReserve hgt_cap)
      rw [hsum_eq, hgen1]
      sym_open_inv as ⟨newPtr⟩
      unfold RustRawVecAt
      refine Reaches.assert_pure
        (φ := bs.length ≤ 1 * newCap ∧ 1 * newCap ≤ maxReq ∧ newPtr ≠ 0#64 ∧ newPtr.toNat < 2 ^ 63 ∧
          (0 < newCap → newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 1 * newCap ≤ USER_VA_LIMIT ∧
            newPtr.toNat + 1 * newCap ≤ 2 ^ 64))
        (by unfold RustVecBufOwn; sep_frame)
        fun ⟨_, hnp_max, hnp_nz, hnp_lt63, hnp_ok⟩ => ?_
      obtain ⟨hnp_al, hnp_va, hnp_bnd⟩ := hnp_ok hnew_pos
      rw [RustVecBufOwn.pos_eq hnew_pos newPtr bs]
      sym_steps to 0x30
      have hcode_zf := Entails.trans hcode (resize168_slice_zero_fill pl)
      sym_bupd [ptsToU64_uninit_res (rb.sp - 64#64 + 8#64) rb.x0]
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
        (vec_u8_resize_zero_fill_tail hven_ms hcode_zf hmemset block (heapOut newCap) drStackNeed rb (rbCur := ?_)
          hsp hsp_bound ?_ ?_ ?_ ?_ ?_
          hv_nz hv_al hv_bnd hnew_pos hlt_len hnew_ge hnewCap64
          hnp_max hnp_nz hnp_lt63 hnp_al hnp_va hnp_bnd))
      · sep_frame; exact sepConj_elim_right _ _
      · intro pc'
        refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        simp only [hnot_le_cap, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢
          RustVecU8AtPtr block rb.x0 newCap newPtr (vecU8ResizeZeroBytes bs newLen) maxReq ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepExists_intro
          (fun p => RustVecU8AtPtr block rb.x0 newCap p (vecU8ResizeZeroBytes bs newLen) maxReq) newPtr)) ?_
        unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { hcs.toSysv with
          x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl }
    · -- Case 2: `bs.length < newLen ≤ oldCap` (in-capacity zero-fill)
      have hle_cap : newLen ≤ oldCap := by
        rw [hdiff, hspare] at hbr_hi
        simp only [decide_eq_false_iff_not, BitVec.lt_def,
          toNat_ofNat64_res (by omega : oldCap - bs.length < 2 ^ 64),
          toNat_ofNat64_res (by omega : newLen - bs.length < 2 ^ 64)] at hbr_hi
        omega
      have hcap_pos : 0 < oldCap := by omega
      obtain ⟨hptr_al, hptr_va, hptr_bnd⟩ := hcap_ok hcap_pos
      rw [RustVecBufOwn.pos_eq hcap_pos oldPtr bs, hdiff]
      have hcode_zf := Entails.trans hcode (resize168_slice_zero_fill pl)
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
        (vec_u8_resize_zero_fill_tail hven_ms hcode_zf hmemset block heapIn drStackNeed rb (rbCur := ?_)
          hsp hsp_bound ?_ ?_ ?_ ?_ ?_
          hv_nz hv_al hv_bnd hcap_pos hlt_len hle_cap hcap64
          hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd))
      · sep_frame; exact sepConj_elim_right _ _
      · intro pc'
        refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        simp only [hle_cap, ↓reduceIte]; unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
      · rfl
      · rfl
      · rfl
      · rfl
      · exact {}

/-- Allocation-free (truncate / in-capacity zero-extend) theorem for any `168` B
    `Vec<u8>::resize(_, 0)` atom matching `VecU8Resize168AtomOk`. -/
theorem vec_u8_resize_168_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memsetTarget : TargetRef := .sym "memset" false)
    (hok : VecU8Resize168AtomOk doReserveTarget atom memsetTarget)
    (hndef_ms : pl.isUndefWeakTarget memsetTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemset : AbiCallOk onExit (pl.targetBase memsetTarget) ctx memsetUninitSpec)
    (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (cap newLen : Nat) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8ResizeZeroFastSpec block vecPtr oldPtr cap newLen bs maxReq) := by
  let pl' := resizeTplPlacement pl resize168CanonAtom.id atom.id memsetTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded resize168CanonAtom pl' := by
    rw [← resize_branch26_loaded_eq pl atom resize168CanonAtom memsetTarget doReserveTarget
      0x98 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_ms hndef_dr hven]
    exact hcode
  have hms' : AbiCallOk onExit (pl'.symAddr resizeMemsetSym) ctx memsetUninitSpec := by
    simpa [pl', resizeTplPlacement] using hmemset
  have hcore := vec_u8_resize_168_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hms'
    block emp (fun _ => emp) (fun _ => False) 0 vecPtr oldPtr cap newLen bs maxReq
    (fun _ => by
      apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [resizeDoReserve5CoreSpec]
      exact reaches_pure_4th_res fun ⟨_, _, _, _, _, _, _, _, hf⟩ => False.elim hf)
  exact resize_core_to_fast (by simpa [pl', resizeTplPlacement] using hcore)

/-- Unified pool-polymorphic theorem for any `168` B `Vec<u8>::resize(_, 0)` atom matching
    `VecU8Resize168AtomOk`, parameterized by `doReservePoolSpec` (`align = 1, size = 1`) at
    `doReserveTarget`. -/
theorem vec_u8_resize_168_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memsetTarget : TargetRef := .sym "memset" false)
    (hok : VecU8Resize168AtomOk doReserveTarget atom memsetTarget)
    (hndef_ms : pl.isUndefWeakTarget memsetTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemset : AbiCallOk onExit (pl.targetBase memsetTarget) ctx memsetUninitSpec)
    (vecPtr oldPtr : BitVec 64) (oldCap newLen : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdoReserve : oldCap < newLen →
      AbiCallOk onExit (pl.targetBase doReserveTarget) ctx
        (doReservePoolSpec ops vecPtr oldPtr 1 1 oldCap bs b maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8ResizeZeroPoolSpec ops vecPtr oldPtr oldCap newLen bs b maxReq) := by
  let pl' := resizeTplPlacement pl resize168CanonAtom.id atom.id memsetTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded resize168CanonAtom pl' := by
    rw [← resize_branch26_loaded_eq pl atom resize168CanonAtom memsetTarget doReserveTarget
      0x98 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_ms hndef_dr hven]
    exact hcode
  have hms' : AbiCallOk onExit (pl'.symAddr resizeMemsetSym) ctx memsetUninitSpec := by
    simpa [pl', resizeTplPlacement] using hmemset
  have hdr' : oldCap < newLen →
      AbiCallOk onExit (pl'.symAddr resizeDoReserveSym) ctx
        (resizeDoReserve5CoreSpec ops.Block (ops.Heap b)
          (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
          (fun nc => ops.CanGrow b 1 1 oldCap nc)
          (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
          vecPtr oldPtr oldCap bs maxReq) := by
    intro hgt
    rw [show pl'.symAddr resizeDoReserveSym = pl.targetBase doReserveTarget by
      simp [pl', resizeTplPlacement, resize_syms_ne]]
    exact hdoReserve hgt
  have hcore := vec_u8_resize_168_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hms'
    ops.Block (ops.Heap b)
    (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
    (fun nc => ops.CanGrow b 1 1 oldCap nc)
    (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    vecPtr oldPtr oldCap newLen bs maxReq hdr'
  exact resize_core_to_pool ops (by simpa [pl', resizeTplPlacement] using hcore)

end VerifiedLibraries.RustStd

end
