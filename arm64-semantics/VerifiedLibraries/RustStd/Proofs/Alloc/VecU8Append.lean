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
# Canonical Byte-Matched `<Vec<u8>>::append_elements` Templates (`VerifiedLibraries.RustStd.Proofs.Alloc.VecU8Append`)

Pool-polymorphic, byte-matched `AbiCallOk` proofs for the three canonical AArch64 codegen shapes
of `alloc::vec::Vec::<u8>::append_elements`:
1. **`120` B (`30` insns)**: `cbz x19` empty-slice short-circuit + `memcpy` (`+0x3c`) + 3-argument
   `RawVecInner::do_reserve_and_handle` (`+0x68`, `crateDoReserveU8PoolSpec`);
2. **`128` B (`32` insns)**: `cbz x19` empty-slice short-circuit + `memcpy` (`+0x3c`) + 5-argument
   `RawVecInner::do_reserve_and_handle` (`+0x70`, `doReservePoolSpec` with `align = 1, size = 1`);
3. **`116` B (`29` insns)**: unconditional `memcpy` (`+0x38`, no `cbz x19`) + 3-argument
   `RawVecInner::do_reserve_and_handle` (`+0x64`, `crateDoReserveU8PoolSpec`).

For each shape we provide both:
- **Fast-path (`vecU8AppendFastSpec`)**: sufficient spare capacity (`bs.length + srcBs.length ≤ cap`),
  zero allocation, arbitrary `block : BitVec 64 → Nat → SepProp`, requiring only `memcpyUninitSpec`;
- **General-path (`vecU8AppendPoolSpec`)**: unified fast + reserve-and-grow contract over any
  `ops : RawVecPoolOps B onExit pl`, parameterized by `doReserveTarget : TargetRef`,
  `crateDoReserveU8PoolSpec` / `doReservePoolSpec`, and `memcpyUninitSpec`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  crateDoReserveU8PoolSpec_frameX16 crateDoReserveU8PoolSpec_frameX30
  doReservePoolSpec_frameX16 doReservePoolSpec_frameX30

/-! ## 1. Canonical Instruction Templates & Atom-Matching Predicates -/

/-- Canonical 30-word (`120` B) `Vec<u8>::append_elements` template (`cbz x19`, 3-arg reserve). -/
@[expose] def vecU8Append120TemplateWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32,
    0xf9400815#32, 0xf9400008#32, 0xaa0203f3#32, 0xaa0003f4#32,
    0xcb150108#32, 0xeb08005f#32, 0x54000188#32, 0xb40000b3#32,
    0xf9400688#32, 0xaa1303e2#32, 0x8b150100#32, 0x94000000#32,
    0x8b1302a8#32, 0xf9000a88#32, 0xa9424ff4#32, 0xa94157f6#32,
    0xa8c37bfd#32, 0xd65f03c0#32, 0xaa1403e0#32, 0xaa0103f6#32,
    0xaa1503e1#32, 0xaa1303e2#32, 0x94000000#32, 0xf9400a95#32,
    0xaa1603e1#32, 0x17ffffef#32 ]

/-- Byte representation of `vecU8Append120TemplateWords`. -/
@[expose] def vecU8Append120TemplateBytes : List (BitVec 8) :=
  wordsToBytes vecU8Append120TemplateWords

/-- Shape-matching predicate for a `120` B `Vec<u8>::append_elements` atom. -/
structure VecU8Append120AtomOk (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = vecU8Append120TemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x3c, kind := .call26, target := memcpyTarget, addend := 0 },
      { offset := 0x68, kind := .call26, target := doReserveTarget, addend := 0 } ] := by rfl

/-- Canonical 32-word (`128` B) `Vec<u8>::append_elements` template (`cbz x19`, 5-arg reserve). -/
@[expose] def vecU8Append128TemplateWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32,
    0xf9400815#32, 0xf9400008#32, 0xaa0203f3#32, 0xaa0003f4#32,
    0xcb150108#32, 0xeb08005f#32, 0x54000188#32, 0xb40000b3#32,
    0xf9400688#32, 0xaa1303e2#32, 0x8b150100#32, 0x94000000#32,
    0x8b1302a8#32, 0xf9000a88#32, 0xa9424ff4#32, 0xa94157f6#32,
    0xa8c37bfd#32, 0xd65f03c0#32, 0xaa1403e0#32, 0xaa0103f6#32,
    0xaa1503e1#32, 0xaa1303e2#32, 0x52800023#32, 0x52800024#32,
    0x94000000#32, 0xf9400a95#32, 0xaa1603e1#32, 0x17ffffed#32 ]

/-- Byte representation of `vecU8Append128TemplateWords`. -/
@[expose] def vecU8Append128TemplateBytes : List (BitVec 8) :=
  wordsToBytes vecU8Append128TemplateWords

/-- Shape-matching predicate for a `128` B `Vec<u8>::append_elements` atom. -/
structure VecU8Append128AtomOk (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = vecU8Append128TemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x3c, kind := .call26, target := memcpyTarget, addend := 0 },
      { offset := 0x70, kind := .call26, target := doReserveTarget, addend := 0 } ] := by rfl

/-- Canonical 29-word (`116` B) `Vec<u8>::append_elements` template (no `cbz`, 3-arg reserve). -/
@[expose] def vecU8Append116TemplateWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32,
    0xf9400815#32, 0xf9400008#32, 0xaa0203f3#32, 0xaa0003f4#32,
    0xcb150108#32, 0xeb08005f#32, 0x54000168#32, 0xf9400688#32,
    0xaa1303e2#32, 0x8b150100#32, 0x94000000#32, 0x8b1302a8#32,
    0xf9000a88#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32,
    0xd65f03c0#32, 0xaa1403e0#32, 0xaa0103f6#32, 0xaa1503e1#32,
    0xaa1303e2#32, 0x94000000#32, 0xf9400a95#32, 0xaa1603e1#32,
    0x17ffffef#32 ]

/-- Byte representation of `vecU8Append116TemplateWords`. -/
@[expose] def vecU8Append116TemplateBytes : List (BitVec 8) :=
  wordsToBytes vecU8Append116TemplateWords

/-- Shape-matching predicate for a `116` B `Vec<u8>::append_elements` atom. -/
structure VecU8Append116AtomOk (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = vecU8Append116TemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x38, kind := .call26, target := memcpyTarget, addend := 0 },
      { offset := 0x64, kind := .call26, target := doReserveTarget, addend := 0 } ] := by rfl

/-! ## 2. Fast-Path & General Pool-Polymorphic `AbiSpec`s -/

/-- Exact post-call capacity of `Vec<u8>::append_elements` given `oldCap`, `len`, and `extraLen`. -/
@[expose] def vecU8AppendNewCap (oldCap len extraLen : Nat) : Nat :=
  if len + extraLen ≤ oldCap then oldCap
  else Pure.rawVecGrowCap oldCap (len + extraLen)

/-- Post-call pool budget state for `Vec<u8>::append_elements`. -/
@[expose] def vecU8AppendAfterBudget {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (oldCap len extraLen : Nat) : B :=
  if len + extraLen ≤ oldCap then b
  else ops.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (len + extraLen))

/-- Fast-path (pre-reserved, zero-allocation) `AbiSpec` for `Vec<u8>::append_elements` over
    `RustVecU8AtPtr` with an arbitrary `block : BitVec 64 → Nat → SepProp` (`stackNeed := 48`). -/
@[expose] def vecU8AppendFastSpec (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (cap : Nat) (bs srcBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
      bs.length + srcBs.length ≤ cap⌝ ∗
    RustVecU8AtPtr block vecPtr cap oldPtr bs maxReq ∗
    ptsTo srcPtr dqSrc srcBs
  post := fun _ _ =>
    RustVecU8AtPtr block vecPtr cap oldPtr (bs ++ srcBs) maxReq ∗
    ptsTo srcPtr dqSrc srcBs

#derive_abi_frames vecU8AppendFastSpec

/-- Unified pool-polymorphic `AbiSpec` for `Vec<u8>::append_elements` covering both the
    in-capacity fast path (`bs.length + srcBs.length ≤ oldCap`) and the reserve-and-grow slow path
    (`oldCap < bs.length + srcBs.length`) over any `ops : RawVecPoolOps B onExit pl`. -/
@[expose] def vecU8AppendPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 160 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)
    ⌜rb.x0 = vecPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
      (oldCap < bs.length + srcBs.length →
        newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧
        ops.CanGrow b 1 1 oldCap newCap)⌝ ∗
    RustVecU8AtPtr ops.Block vecPtr oldCap oldPtr bs maxReq ∗
    ptsTo srcPtr dqSrc srcBs ∗
    ops.Heap b
  post := fun _ _ =>
    let newCap := vecU8AppendNewCap oldCap bs.length srcBs.length
    let b' := vecU8AppendAfterBudget ops b oldCap bs.length srcBs.length
    (∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block vecPtr newCap newPtr (bs ++ srcBs) maxReq) ∗
    ptsTo srcPtr dqSrc srcBs ∗
    ops.Heap b'

#derive_abi_frames vecU8AppendPoolSpec

/-! ## 3. Canonical Atoms, Placement Remapping, & Private Core Contracts -/

private def appendMemcpySym : String := "__ruststd_vec_append_memcpy"
private def appendDoReserveSym : String := "__ruststd_vec_append_do_reserve"

private def append120CanonAtomId : AtomId := ⟨"__ruststd_vec_append_tpl", 0⟩
private def append116CanonAtomId : AtomId := ⟨"__ruststd_vec_append_tpl", 2⟩

private def append120CanonAtom : CodeAtom where
  id := append120CanonAtomId
  debugName := ".text.vec_u8_append_120_template"
  align := 4
  bytes := vecU8Append120TemplateBytes
  relocs :=
    [ { offset := 0x3c, kind := .call26, target := .sym appendMemcpySym false, addend := 0 },
      { offset := 0x68, kind := .call26, target := .sym appendDoReserveSym false, addend := 0 } ]

private def append128CanonAtom : CodeAtom where
  id := append120CanonAtomId
  debugName := ".text.vec_u8_append_128_template"
  align := 4
  bytes := vecU8Append128TemplateBytes
  relocs :=
    [ { offset := 0x3c, kind := .call26, target := .sym appendMemcpySym false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .sym appendDoReserveSym false, addend := 0 } ]

private def appendMemcpyTailSubAtom : CodeAtom where
  id := append120CanonAtomId
  debugName := ".text.vec_u8_append_memcpy_tail"
  align := 4
  bytes := wordsToBytes ((vecU8Append120TemplateWords.drop 12).take 10)
  relocs :=
    [ { offset := 0x3c, kind := .call26, target := .sym appendMemcpySym false, addend := 0 } ]

private theorem append120_slice_memcpy_tail (pl : LinkPlacement) :
    CodeAtomLoaded append120CanonAtom pl ⊢
      CodeAtomRangeLoaded appendMemcpyTailSubAtom pl 0x30 0x58 :=
  CodeAtomLoaded.sliceRangeLoaded (by decide +kernel)

private theorem append128_slice_memcpy_tail (pl : LinkPlacement) :
    CodeAtomLoaded append128CanonAtom pl ⊢
      CodeAtomRangeLoaded appendMemcpyTailSubAtom pl 0x30 0x58 :=
  CodeAtomLoaded.sliceRangeLoaded (by decide +kernel)

private def append116CanonAtom : CodeAtom where
  id := append116CanonAtomId
  debugName := ".text.vec_u8_append_116_template"
  align := 4
  bytes := vecU8Append116TemplateBytes
  relocs :=
    [ { offset := 0x38, kind := .call26, target := .sym appendMemcpySym false, addend := 0 },
      { offset := 0x64, kind := .call26, target := .sym appendDoReserveSym false, addend := 0 } ]

private def appendTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId)
    (memcpyTarget doReserveTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == appendMemcpySym then pl.targetBase memcpyTarget
    else if nm == appendDoReserveSym then pl.targetBase doReserveTarget
    else pl.symAddr nm
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem append_syms_ne : appendDoReserveSym ≠ appendMemcpySym := by decide

private theorem append_branch26_loaded_eq (pl : LinkPlacement) (atom canonAtom : CodeAtom)
    (memcpyTarget doReserveTarget : TargetRef) (mcOff drOff : Nat)
    (hdiff : mcOff ≠ drOff)
    (halign : atom.align = canonAtom.align) (hbytes : atom.bytes = canonAtom.bytes)
    (hrel_a : atom.relocs =
      [ { offset := mcOff, kind := .call26, target := memcpyTarget, addend := 0 },
        { offset := drOff, kind := .call26, target := doReserveTarget, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := mcOff, kind := .call26, target := .sym appendMemcpySym false, addend := 0 },
        { offset := drOff, kind := .call26, target := .sym appendDoReserveSym false, addend := 0 } ])
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded canonAtom
        (appendTplPlacement pl canonAtom.id atom.id memcpyTarget doReserveTarget) := by
  let f : RelocSite → RelocSite := fun r =>
    if r.offset == mcOff then { r with target := .sym appendMemcpySym false }
    else { r with target := .sym appendDoReserveSym false }
  refine codeAtomLoaded_branch26_map_eq atom canonAtom pl
    (appendTplPlacement pl canonAtom.id atom.id memcpyTarget doReserveTarget)
    f halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [appendTplPlacement]
  · rw [hrel_a, hrel_c]
    simp [f, beq_iff_eq, Ne.symm hdiff]
  · rw [hrel_a]; intro r hr
    rcases List.mem_cons.mp hr with rfl | hr2
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hr2 with rfl | hnil
      · exact Or.inl rfl
      · cases hnil
  · rw [hrel_a]; intro r hr
    rcases List.mem_cons.mp hr with rfl | hr2
    · refine ⟨by simp [f], by simp [f], ?_, ?_⟩
      · simp [f, appendTplPlacement, LinkPlacement.resolveTarget_zero]
      · dsimp only [f]; rw [beq_self_eq_true]; exact hndef_mc
    · rcases List.mem_cons.mp hr2 with rfl | hnil
      · refine ⟨by simp [f, Ne.symm hdiff], by simp [f, Ne.symm hdiff], ?_, ?_⟩
        · simp [f, Ne.symm hdiff, appendTplPlacement, LinkPlacement.resolveTarget_zero, append_syms_ne]
        · dsimp only [f]; rw [beq_eq_false_iff_ne.mpr (Ne.symm hdiff)]; exact hndef_dr
      · cases hnil

private def doReserve3CoreSpec (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) : AbiSpec where
  stackNeed := drStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ canGrow newCap⌝ ∗
    RustRawVecAt block 1 selfPtr oldCap oldPtr bs maxReq ∗
    heapIn
  post := fun rb _ =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAt block 1 selfPtr newCap newPtr bs maxReq ∗
      heapOut newCap

private theorem doReserve3CoreSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (doReserve3CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem doReserve3CoreSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (doReserve3CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def doReserve5CoreSpec (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) : AbiSpec where
  stackNeed := drStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := 1 * newCap
    ⌜rb.x0 = selfPtr ∧
      rb.x3 = BitVec.ofNat 64 1 ∧ rb.x4 = BitVec.ofNat 64 1 ∧
      1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
      newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      canGrow newCap⌝ ∗
    RustRawVecAt block 1 selfPtr oldCap oldPtr bs maxReq ∗
    heapIn
  post := fun rb _ =>
    let newCap := Pure.rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAt block 1 selfPtr newCap newPtr bs maxReq ∗
      heapOut newCap

private theorem doReserve5CoreSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (doReserve5CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem doReserve5CoreSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (maxReq : Nat) :
    (doReserve5CoreSpec block heapIn heapOut canGrow drStackNeed selfPtr oldPtr oldCap bs maxReq).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp]
  doReserve3CoreSpec_frameX16 doReserve3CoreSpec_frameX30
  doReserve5CoreSpec_frameX16 doReserve5CoreSpec_frameX30

private def vecU8AppendCoreSpec (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (maxReq : Nat) : AbiSpec where
  stackNeed := 48 + drStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)
    ⌜rb.x0 = vecPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
      (oldCap < bs.length + srcBs.length → newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ canGrow newCap)⌝ ∗
    RustVecU8AtPtr block vecPtr oldCap oldPtr bs maxReq ∗
    ptsTo srcPtr dqSrc srcBs ∗
    heapIn
  post := fun _ _ =>
    if bs.length + srcBs.length ≤ oldCap then
      RustVecU8AtPtr block vecPtr oldCap oldPtr (bs ++ srcBs) maxReq ∗
      ptsTo srcPtr dqSrc srcBs ∗
      heapIn
    else
      let newCap := Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)
      (∃ₛ newPtr : BitVec 64,
        RustVecU8AtPtr block vecPtr newCap newPtr (bs ++ srcBs) maxReq) ∗
      ptsTo srcPtr dqSrc srcBs ∗
      heapOut newCap

private theorem append_core_to_fast {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {block : BitVec 64 → Nat → SepProp}
    {vecPtr oldPtr srcPtr : BitVec 64} {dqSrc : Dfrac}
    {cap : Nat} {bs srcBs : List (BitVec 8)} {maxReq : Nat}
    (hcore : AbiCallOk onExit entry ctx
      (vecU8AppendCoreSpec block emp (fun _ => emp) (fun _ => False) 0
        vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq)) :
    AbiCallOk onExit entry ctx
      (vecU8AppendFastSpec block vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecU8AppendFastSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = vecPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧ bs.length + srcBs.length ≤ cap⌝ ∗ _)
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hsrc_bnd, hfit⟩ => ?_
  have hcall := hcore rb 48 hsp (by dsimp [vecU8AppendCoreSpec]; omega)
  dsimp only [vecU8AppendCoreSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · have hp : rb.x0 = vecPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
        srcPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
        (cap < bs.length + srcBs.length →
          Pure.rawVecGrowCap cap (bs.length + srcBs.length) ≤ maxReq ∧
          Pure.rawVecGrowCap cap (bs.length + srcBs.length) ≤ 2 ^ 62 ∧ False) :=
      ⟨hx0, hx1, hx2, hsrc_bnd, fun h => by omega⟩
    refine Entails.trans ?_ (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗
        (⌜rb.x0 = vecPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
          srcPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
          (cap < bs.length + srcBs.length →
            Pure.rawVecGrowCap cap (bs.length + srcBs.length) ≤ maxReq ∧
            Pure.rawVecGrowCap cap (bs.length + srcBs.length) ≤ 2 ^ 62 ∧ False)⌝ ∗
          RustVecU8AtPtr block vecPtr cap oldPtr bs maxReq ∗
          ptsTo srcPtr dqSrc srcBs ∗ emp)) ⊢ _)
    rw [eq_true hp, pure_true, emp_sepConj, sepConj_emp]
    sep_perm
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    simp only [hfit, ↓reduceIte, sepConj_emp]
    sep_perm

private theorem append_core_to_pool {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    (ops : RawVecPoolOps B onExit pl)
    {vecPtr oldPtr srcPtr : BitVec 64} {dqSrc : Dfrac}
    {oldCap : Nat} {bs srcBs : List (BitVec 8)} {b : B} {maxReq : Nat}
    (hcore : AbiCallOk onExit entry ctx
      (vecU8AppendCoreSpec ops.Block (ops.Heap b)
        (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
        (fun nc => ops.CanGrow b 1 1 oldCap nc)
        (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs maxReq)) :
    AbiCallOk onExit entry ctx
      (vecU8AppendPoolSpec ops vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hst : 48 + (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) =
      160 + Nat.max ops.allocStackNeed ops.reallocStackNeed := by omega
  have hcall := hcore rb (160 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
    (by dsimp [vecU8AppendCoreSpec]; omega)
  dsimp only [vecU8AppendPoolSpec, vecU8AppendCoreSpec] at hcall ⊢
  refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hcall)
  intro pc'
  refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
  dsimp only [vecU8AppendNewCap, vecU8AppendAfterBudget]
  by_cases hfit : bs.length + srcBs.length ≤ oldCap
  · simp only [hfit, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      RustVecU8AtPtr ops.Block vecPtr oldCap oldPtr (bs ++ srcBs) maxReq ∗ _) ?_
    refine Entails.trans
      (sepConj_mono_left _ (sepExists_intro
        (fun p => RustVecU8AtPtr ops.Block vecPtr oldCap p (bs ++ srcBs) maxReq) oldPtr)) ?_
    sep_perm
  · simp only [hfit, ↓reduceIte]
    sep_perm

private theorem reaches_pure_4th_app {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem cap_lt_pow64_of_buf_facts {cap : Nat} {ptr : BitVec 64}
    (hptr_nz : ptr ≠ 0#64)
    (hpos : 0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
      ptr.toNat + 1 * cap ≤ 2 ^ 64) :
    cap < 2 ^ 64 := by
  by_cases hc : 0 < cap
  · have hptr_pos : 0 < ptr.toNat := AtomSep.ABI.Rust.ptr_pos_of_ne_zero hptr_nz
    obtain ⟨_, _, hbnd⟩ := hpos hc
    omega
  · omega

private theorem sub_ofNat64_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha]
    exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem add_ofNat64_eq {a b : Nat} (hsum : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hsum]

private theorem uninit_split_append {ptr : BitVec 64} {cap bsLen srcLen : Nat}
    (hfit : bsLen + srcLen ≤ cap) (hcap64 : cap < 2 ^ 64) :
    ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (1 * cap - bsLen) =
      (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) srcLen ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (bsLen + srcLen)) (1 * cap - (bsLen + srcLen))) := by
  rw [show 1 * cap - bsLen = srcLen + (1 * cap - (bsLen + srcLen)) by omega,
      ptsToUninit_add (by omega), BitVec.add_assoc, add_ofNat64_eq (by omega)]

private theorem toNat_ofNat64_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem pack_buf_append (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {ptr : BitVec 64} {bs srcBs : List (BitVec 8)} {maxReq : Nat}
    (hpos : 0 < cap) (hfit : bs.length + srcBs.length ≤ cap)
    (hreq : 1 * cap ≤ maxReq) (hnz : ptr ≠ 0#64) (hlt : ptr.toNat < 2 ^ 63)
    (hal : ptr.toNat % 16 = 0) (hva : ptr.toNat + 1 * cap ≤ USER_VA_LIMIT)
    (hbnd : ptr.toNat + 1 * cap ≤ 2 ^ 64) :
    (ptsTo ptr .full (bs ++ srcBs) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + srcBs.length))
        (1 * cap - (bs.length + srcBs.length)) ∗
      block ptr (1 * cap)) ⊢
      RustVecBufOwn block 1 cap ptr (bs ++ srcBs) maxReq := by
  rw [RustVecBufOwn.pos_eq hpos ptr (bs ++ srcBs), List.length_append]
  exact pure_sepConj_intro_left ⟨by omega, hreq, hnz, hlt, fun _ => ⟨hal, hva, hbnd⟩⟩ Entails.rfl

private theorem pack_raw_vec_at (block : BitVec 64 → Nat → SepProp)
    {vecPtr ptr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} {maxReq : Nat}
    (hnz : vecPtr ≠ 0#64) (hal : vecPtr.toNat % 8 = 0) (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
      RustVecBufOwn block 1 cap ptr bs maxReq) ⊢
      RustRawVecAt block 1 vecPtr cap ptr bs maxReq := by
  unfold RustRawVecAt
  exact pure_sepConj_intro_left ⟨hnz, hal, by omega⟩ Entails.rfl

private theorem sum_lt_pow64_of_grow {oldCap len extra maxReq : Nat} {P : Nat → Prop}
    (hcap64 : oldCap < 2 ^ 64)
    (hgrow : oldCap < len + extra →
      Pure.rawVecGrowCap oldCap (len + extra) ≤ maxReq ∧
      Pure.rawVecGrowCap oldCap (len + extra) ≤ 2 ^ 62 ∧ P (Pure.rawVecGrowCap oldCap (len + extra))) :
    len + extra < 2 ^ 64 := by
  by_cases hle : len + extra ≤ oldCap
  · omega
  · obtain ⟨_, hnew62, _⟩ := hgrow (by omega)
    have := Pure.rawVecGrowCap_ge_req oldCap (len + extra); omega

private theorem dst_bnd_append {ptr : BitVec 64} {cap len extra : Nat}
    (hfit : len + extra ≤ cap) (hva : ptr.toNat + 1 * cap ≤ USER_VA_LIMIT) (hcap64 : cap < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 len).toNat + (BitVec.ofNat 64 extra).toNat ≤ 2 ^ 64 := by
  have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [toNat_ofNat64_of_lt (by omega), BitVec.toNat_add, toNat_ofNat64_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem reaches_ret_vec_u8_append {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {rb0 rb' : MachineRegs} {drStackNeed cap maxReq : Nat}
    {vecPtr ptr srcPtr : BitVec 64} {dqSrc : Dfrac} {bs srcBs : List (BitVec 8)}
    {block : BitVec 64 → Nat → SepProp} {frame : SepProp}
    (hcs : CalleeSavedPreserved rb0 rb')
    (hvec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (bs ++ srcBs).length = 1 * (bs ++ srcBs).length) :
    Reaches onExit rb0.x30
      (ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp (48 + drStackNeed) ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs ++ srcBs).length) ∗
        RustVecBufOwn block 1 cap ptr (bs ++ srcBs) maxReq ∗
        ptsTo srcPtr dqSrc srcBs ∗ frame)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreservedFor .sysv rb0 rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow rb0.sp (48 + drStackNeed) ∗
          RustVecU8AtPtr block vecPtr cap ptr (bs ++ srcBs) maxReq ∗
          ptsTo srcPtr dqSrc srcBs ∗ frame) := by
  refine Reaches.mono_pre ?_ (Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs ?_
  unfold RustVecU8AtPtr RustVecAtPtr
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full ptr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs ++ srcBs).length) ∗
      RustVecBufOwn block 1 cap ptr (bs ++ srcBs) maxReq) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hvec Entails.rfl)) ?_
  sep_frame

private theorem vec_u8_append_memcpy_tail {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven_mc : pl.veneerAt appendMemcpyTailSubAtom.id 0x3c = none)
    (hcode_mc : ctx ⊢ CodeAtomRangeLoaded appendMemcpyTailSubAtom pl 0x30 0x58)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs))
    (block : BitVec 64 → Nat → SepProp) (frame : SepProp)
    (drStackNeed : Nat) (rb0 : MachineRegs) {rbCur : MachineRegs}
    {vecPtr ptr srcPtr : BitVec 64} (dqSrc : Dfrac) {cap : Nat} {bs srcBs : List (BitVec 8)} {maxReq : Nat}
    (hsp : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 48 ≤ rb0.sp.toNat)
    (hcur_sp : rbCur.sp = rb0.sp - 48#64)
    (hcur_x1 : rbCur.x1 = srcPtr)
    (hcur_x19 : rbCur.x19 = BitVec.ofNat 64 srcBs.length)
    (hcur_x20 : rbCur.x20 = vecPtr)
    (hcur_x21 : rbCur.x21 = BitVec.ofNat 64 bs.length)
    (hcur_cs : CalleeSavedPreserved
      { rb0 with x19 := rbCur.x19, x20 := rbCur.x20, x21 := rbCur.x21,
                 x22 := rbCur.x22, x29 := rbCur.x29, sp := rbCur.sp } rbCur)
    (hv_nz : vecPtr ≠ 0#64) (hv_al : vecPtr.toNat % 8 = 0) (hv_bnd : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hsrc_bnd : srcPtr.toNat + srcBs.length ≤ 2 ^ 64)
    (hcap_pos : 0 < cap) (hfit : bs.length + srcBs.length ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hcap_max : 1 * cap ≤ maxReq) (hptr_nz : ptr ≠ 0#64) (hptr_lt63 : ptr.toNat < 2 ^ 63)
    (hptr_al : ptr.toNat % 16 = 0) (hptr_va : ptr.toNat + 1 * cap ≤ USER_VA_LIMIT)
    (hptr_bnd : ptr.toNat + 1 * cap ≤ 2 ^ 64) :
    Reaches onExit (pl.atomAddr append120CanonAtomId + 0x30#64)
      (ctx ∗ regsOwn rbCur ∗ StackBelow (rb0.sp - 48#64) (48 + drStackNeed - 48) ∗
        ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) srcBs.length ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + srcBs.length)) (1 * cap - (bs.length + srcBs.length)) ∗
        block ptr (1 * cap) ∗ ptsTo srcPtr dqSrc srcBs ∗ frame)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (48 + drStackNeed) ∗
          RustVecU8AtPtr block vecPtr cap ptr (bs ++ srcBs) maxReq ∗
          ptsTo srcPtr dqSrc srcBs ∗ frame) := by
  have hcur_sp_align : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 48 + rb0.sp.toNat) % 2 ^ 64 % 16 = 0; omega
  have hadd := add_ofNat64_eq (a := bs.length) (b := srcBs.length) (by omega)
  rw [← hcur_sp] at hcur_sp_align ⊢
  sym_steps to 0x3c
  rw [hcur_x1, hcur_x19, hcur_x20, hcur_x21]
  have hsrc_toNat := toNat_ofNat64_of_lt (n := srcBs.length) (by omega)
  have hdst_bnd := dst_bnd_append hfit hptr_va hcap64
  have hsrc_bnd' : srcPtr.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by rw [hsrc_toNat]; exact hsrc_bnd
  sym_call (hmemcpy dqSrc srcBs)
  sym_steps
  rw [hcur_sp]
  stack_frame join (rb0.sp - 48#64)
  sym_stack_free
  rw [hadd]
  sep_rw [Entails.of_eq (ptsTo_append (addr := ptr) (dq := .full) (bs1 := bs) (bs2 := srcBs) (by omega)).symm]
  sep_apply (pack_buf_append block hcap_pos hfit hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd)
  rw [← List.length_append]
  refine Reaches.mono_pre ?_
    (reaches_ret_vec_u8_append (ctx := ctx) (rb' := ?_) ?_ ⟨hv_nz, hv_al, hv_bnd, by omega⟩)
  · sep_frame; exact sepConj_elim_right _ _
  · exact { hcur_cs with
      x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x29_eq := rfl,
      sp_eq := BitVec.sub_add_cancel rb0.sp 48#64,
      d8_eq := hcs.toSysv.d8_eq.trans hcur_cs.d8_eq,
      d9_eq := hcs.toSysv.d9_eq.trans hcur_cs.d9_eq,
      d10_eq := hcs.toSysv.d10_eq.trans hcur_cs.d10_eq,
      d11_eq := hcs.toSysv.d11_eq.trans hcur_cs.d11_eq,
      d12_eq := hcs.toSysv.d12_eq.trans hcur_cs.d12_eq,
      d13_eq := hcs.toSysv.d13_eq.trans hcur_cs.d13_eq,
      d14_eq := hcs.toSysv.d14_eq.trans hcur_cs.d14_eq,
      d15_eq := hcs.toSysv.d15_eq.trans hcur_cs.d15_eq }

/-! ## 4. Canonical `120` B Variant (`cbz x19`, 3-Arg `do_reserve_and_handle`) -/

private theorem vec_u8_append_120_core_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : ∀ off, pl.veneerAt append120CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded append120CanonAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs))
    (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (maxReq : Nat)
    (hdoReserve : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr appendDoReserveSym) ctx
        (doReserve3CoreSpec block heapIn heapOut canGrow drStackNeed vecPtr oldPtr oldCap bs maxReq)) :
    AbiCallOk onExit (pl.atomAddr append120CanonAtom.id) ctx
      (vecU8AppendCoreSpec block heapIn heapOut canGrow drStackNeed
        vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs maxReq) := by
  have hven_mc := hven 0x3c
  have hven_dr := hven 0x68
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecU8AppendCoreSpec]
  refine reaches_pure_4th_app fun ⟨hx0, hx1, hx2, hsrc_bnd, hgrow_pre⟩ => ?_
  subst hx0 hx1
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
  have hcap64 : oldCap < 2 ^ 64 := cap_lt_pow64_of_buf_facts hptr_nz hcap_ok
  have hsum64 : bs.length + srcBs.length < 2 ^ 64 := sum_lt_pow64_of_grow hcap64 hgrow_pre
  have hsub := sub_ofNat64_eq (a := oldCap) (b := bs.length) (by omega) hcap64
  have hadd := add_ofNat64_eq (a := bs.length) (b := srcBs.length) hsum64
  unfold RustVecU8AtPtr RustVecAtPtr
  sym_stack_alloc 48
  stack_frame split (rb.sp - 48#64) [16, 16, 16]
  sym_steps to 0x28
  sym_branch hbr_hi
  · have hgt : oldCap < bs.length + srcBs.length := by
      rw [hsub, hx2] at hbr_hi
      simp only [decide_eq_true_eq, BitVec.lt_def,
        toNat_ofNat64_of_lt (by omega : oldCap - bs.length < 2 ^ 64),
        toNat_ofNat64_of_lt (by omega : srcBs.length < 2 ^ 64)] at hbr_hi
      omega
    have hnot_le : ¬ (bs.length + srcBs.length ≤ oldCap) := by omega
    obtain ⟨hnew_max, hnew62, hcan⟩ := hgrow_pre hgt
    let newCap := Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)
    have hnew_pos : 0 < newCap := Pure.rawVecGrowCap_pos oldCap (bs.length + srcBs.length)
    have hnew_ge : bs.length + srcBs.length ≤ newCap :=
      Pure.rawVecGrowCap_ge_req oldCap (bs.length + srcBs.length)
    have hnew64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
    sym_steps to 0x68
    rw [hx2]
    have hsum_toNat : (BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat =
        bs.length + srcBs.length := by rw [toNat_ofNat64_of_lt (by omega), toNat_ofNat64_of_lt (by omega)]
    have hnew_max' : Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ maxReq := by rw [hsum_toNat]; exact hnew_max
    have hnew62' : Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ 2 ^ 62 := by rw [hsum_toNat]; exact hnew62
    have hcan' : canGrow (Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat)) := by rw [hsum_toNat]; exact hcan
    sep_apply (pack_raw_vec_at block hv_nz hv_al hv_bnd)
    sym_call (hdoReserve hgt)
    rw [hsum_toNat]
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
    sep_rw [uninit_split_append hnew_ge hnew64]
    sym_steps to 0x30
    have hcode_mc := Entails.trans hcode (append120_slice_memcpy_tail pl)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
      (vec_u8_append_memcpy_tail hven_mc hcode_mc hmemcpy block (heapOut newCap) drStackNeed rb (rbCur := ?_) dqSrc
        hsp hsp_bound ?_ ?_ ?_ ?_ ?_ ?_
        hv_nz hv_al hv_bnd hsrc_bnd hnew_pos hnew_ge hnew64
        hnp_max hnp_nz hnp_lt63 hnp_al hnp_va hnp_bnd))
    · sep_frame; exact sepConj_elim_right _ _
    · intro pc'
      refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      simp only [hnot_le, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        RustVecU8AtPtr block rb.x0 newCap newPtr (bs ++ srcBs) maxReq ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sepExists_intro
        (fun p => RustVecU8AtPtr block rb.x0 newCap p (bs ++ srcBs) maxReq) newPtr)) ?_
      unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { hcs.toSysv with
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl }
  · have hfit : bs.length + srcBs.length ≤ oldCap := by
      rw [hsub, hx2] at hbr_hi
      simp only [decide_eq_false_iff_not, BitVec.lt_def,
        toNat_ofNat64_of_lt (by omega : oldCap - bs.length < 2 ^ 64),
        toNat_ofNat64_of_lt (by omega : srcBs.length < 2 ^ 64)] at hbr_hi
      omega
    by_cases hsrc_pos : 0 < srcBs.length
    · have hcap_pos : 0 < oldCap := by omega
      obtain ⟨hptr_al, hptr_va, hptr_bnd⟩ := hcap_ok hcap_pos
      rw [RustVecBufOwn.pos_eq hcap_pos oldPtr bs]
      sep_rw [uninit_split_append hfit hcap64]
      sym_branch hbr_z
      · exfalso
        rw [hx2] at hbr_z
        have hz := congrArg BitVec.toNat (beq_iff_eq.mp hbr_z)
        rw [toNat_ofNat64_of_lt (by omega)] at hz
        change srcBs.length = 0 at hz; omega
      · rw [hx2]
        have hcode_mc := Entails.trans hcode (append120_slice_memcpy_tail pl)
        refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
          (vec_u8_append_memcpy_tail hven_mc hcode_mc hmemcpy block heapIn drStackNeed rb (rbCur := ?_) dqSrc
            hsp hsp_bound ?_ ?_ ?_ ?_ ?_ ?_
            hv_nz hv_al hv_bnd hsrc_bnd hcap_pos hfit hcap64
            hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd))
        · sep_frame; exact sepConj_elim_right _ _
        · intro pc'
          refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
          simp only [hfit, ↓reduceIte]; unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact {}
    · have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [List.length_nil, Nat.add_zero, List.append_nil] at hx2 hfit ⊢
      sym_branch hbr_z
      · sym_steps
        stack_frame join (rb.sp - 48#64)
        sym_stack_free
        rw [hx2, BitVec.add_zero]
        simp only [hfit, ↓reduceIte]
        sym_ret
        exact ⟨hv_nz, hv_al, by omega⟩
      · exfalso; rw [hx2] at hbr_z; simp at hbr_z

/-- Fast-path (pre-reserved) theorem for any `120` B `Vec<u8>::append_elements` atom matching
    `VecU8Append120AtomOk`. -/
theorem vec_u8_append_120_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : VecU8Append120AtomOk doReserveTarget atom memcpyTarget)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.targetBase memcpyTarget) ctx (memcpyUninitSpec dq srcBs))
    (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (cap : Nat) (bs srcBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8AppendFastSpec block vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq) := by
  let pl' := appendTplPlacement pl append120CanonAtom.id atom.id memcpyTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded append120CanonAtom pl' := by
    rw [← append_branch26_loaded_eq pl atom append120CanonAtom memcpyTarget doReserveTarget
      0x3c 0x68 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_mc hndef_dr hven]
    exact hcode
  have hmc' : ∀ dq srcBs, AbiCallOk onExit (pl'.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs) := by
    intro dq sb; simpa [pl', appendTplPlacement] using hmemcpy dq sb
  have hcore := vec_u8_append_120_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hmc'
    block emp (fun _ => emp) (fun _ => False) 0 vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq
    (fun _ => by
      apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [doReserve3CoreSpec]
      exact reaches_pure_4th_app fun ⟨_, _, _, hf⟩ => False.elim hf)
  exact append_core_to_fast (by simpa [pl', appendTplPlacement] using hcore)

/-- General pool-polymorphic theorem for any `120` B `Vec<u8>::append_elements` atom matching
    `VecU8Append120AtomOk`, parameterized by `crateDoReserveU8PoolSpec` at `doReserveTarget`. -/
theorem vec_u8_append_120_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : VecU8Append120AtomOk doReserveTarget atom memcpyTarget)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.targetBase memcpyTarget) ctx (memcpyUninitSpec dq srcBs))
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdoReserve : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.targetBase doReserveTarget) ctx
        (crateDoReserveU8PoolSpec ops vecPtr oldPtr oldCap bs b maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8AppendPoolSpec ops vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) := by
  let pl' := appendTplPlacement pl append120CanonAtom.id atom.id memcpyTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded append120CanonAtom pl' := by
    rw [← append_branch26_loaded_eq pl atom append120CanonAtom memcpyTarget doReserveTarget
      0x3c 0x68 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_mc hndef_dr hven]
    exact hcode
  have hmc' : ∀ dq srcBs, AbiCallOk onExit (pl'.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs) := by
    intro dq sb; simpa [pl', appendTplPlacement] using hmemcpy dq sb
  have hdr' : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl'.symAddr appendDoReserveSym) ctx
        (doReserve3CoreSpec ops.Block (ops.Heap b)
          (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
          (fun nc => ops.CanGrow b 1 1 oldCap nc)
          (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
          vecPtr oldPtr oldCap bs maxReq) := by
    intro hgt
    rw [show pl'.symAddr appendDoReserveSym = pl.targetBase doReserveTarget by
      simp [pl', appendTplPlacement, append_syms_ne]]
    exact hdoReserve hgt
  have hcore := vec_u8_append_120_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hmc'
    ops.Block (ops.Heap b)
    (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
    (fun nc => ops.CanGrow b 1 1 oldCap nc)
    (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs maxReq hdr'
  exact append_core_to_pool ops (by simpa [pl', appendTplPlacement] using hcore)

/-! ## 5. Canonical `128` B Variant (`cbz x19`, 5-Arg `do_reserve_and_handle`) -/

private theorem vec_u8_append_128_core_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : ∀ off, pl.veneerAt append128CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded append128CanonAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs))
    (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (maxReq : Nat)
    (hdoReserve : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr appendDoReserveSym) ctx
        (doReserve5CoreSpec block heapIn heapOut canGrow drStackNeed vecPtr oldPtr oldCap bs maxReq)) :
    AbiCallOk onExit (pl.atomAddr append128CanonAtom.id) ctx
      (vecU8AppendCoreSpec block heapIn heapOut canGrow drStackNeed
        vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs maxReq) := by
  have hven_mc := hven 0x3c
  have hven_dr := hven 0x70
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecU8AppendCoreSpec]
  refine reaches_pure_4th_app fun ⟨hx0, hx1, hx2, hsrc_bnd, hgrow_pre⟩ => ?_
  subst hx0 hx1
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
  have hcap64 : oldCap < 2 ^ 64 := cap_lt_pow64_of_buf_facts hptr_nz hcap_ok
  have hsum64 : bs.length + srcBs.length < 2 ^ 64 := sum_lt_pow64_of_grow hcap64 hgrow_pre
  have hsub := sub_ofNat64_eq (a := oldCap) (b := bs.length) (by omega) hcap64
  have hadd := add_ofNat64_eq (a := bs.length) (b := srcBs.length) hsum64
  unfold RustVecU8AtPtr RustVecAtPtr
  sym_stack_alloc 48
  stack_frame split (rb.sp - 48#64) [16, 16, 16]
  sym_steps to 0x28
  sym_branch hbr_hi
  · have hgt : oldCap < bs.length + srcBs.length := by
      rw [hsub, hx2] at hbr_hi
      simp only [decide_eq_true_eq, BitVec.lt_def,
        toNat_ofNat64_of_lt (by omega : oldCap - bs.length < 2 ^ 64),
        toNat_ofNat64_of_lt (by omega : srcBs.length < 2 ^ 64)] at hbr_hi
      omega
    have hnot_le : ¬ (bs.length + srcBs.length ≤ oldCap) := by omega
    obtain ⟨hnew_max, hnew62, hcan⟩ := hgrow_pre hgt
    let newCap := Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)
    have hnew_pos : 0 < newCap := Pure.rawVecGrowCap_pos oldCap (bs.length + srcBs.length)
    have hnew_ge : bs.length + srcBs.length ≤ newCap :=
      Pure.rawVecGrowCap_ge_req oldCap (bs.length + srcBs.length)
    have hnew64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
    sym_steps to 0x70
    rw [hx2]
    have hsum_toNat : (BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat =
        bs.length + srcBs.length := by rw [toNat_ofNat64_of_lt (by omega), toNat_ofNat64_of_lt (by omega)]
    have hgen1 : Pure.rawVecGrowCapGen 1 oldCap (bs.length + srcBs.length) = newCap := by rw [Pure.rawVecGrowCapGen_eq_u8]
    have hnew_max' : 1 * Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ maxReq := by rw [hsum_toNat, hgen1, Nat.one_mul]; exact hnew_max
    have hnew62' : 1 * Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ 2 ^ 62 := by rw [hsum_toNat, hgen1, Nat.one_mul]; exact hnew62
    have hcan' : canGrow (Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat)) := by rw [hsum_toNat, hgen1]; exact hcan
    sep_apply (pack_raw_vec_at block hv_nz hv_al hv_bnd)
    sym_call (hdoReserve hgt)
    rw [hsum_toNat, hgen1]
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
    sep_rw [uninit_split_append hnew_ge hnew64]
    sym_steps to 0x30
    have hcode_mc := Entails.trans hcode (append128_slice_memcpy_tail pl)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
      (vec_u8_append_memcpy_tail hven_mc hcode_mc hmemcpy block (heapOut newCap) drStackNeed rb (rbCur := ?_) dqSrc
        hsp hsp_bound ?_ ?_ ?_ ?_ ?_ ?_
        hv_nz hv_al hv_bnd hsrc_bnd hnew_pos hnew_ge hnew64
        hnp_max hnp_nz hnp_lt63 hnp_al hnp_va hnp_bnd))
    · sep_frame; exact sepConj_elim_right _ _
    · intro pc'
      refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      simp only [hnot_le, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        RustVecU8AtPtr block rb.x0 newCap newPtr (bs ++ srcBs) maxReq ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sepExists_intro
        (fun p => RustVecU8AtPtr block rb.x0 newCap p (bs ++ srcBs) maxReq) newPtr)) ?_
      unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { hcs.toSysv with
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl }
  · have hfit : bs.length + srcBs.length ≤ oldCap := by
      rw [hsub, hx2] at hbr_hi
      simp only [decide_eq_false_iff_not, BitVec.lt_def,
        toNat_ofNat64_of_lt (by omega : oldCap - bs.length < 2 ^ 64),
        toNat_ofNat64_of_lt (by omega : srcBs.length < 2 ^ 64)] at hbr_hi
      omega
    by_cases hsrc_pos : 0 < srcBs.length
    · have hcap_pos : 0 < oldCap := by omega
      obtain ⟨hptr_al, hptr_va, hptr_bnd⟩ := hcap_ok hcap_pos
      rw [RustVecBufOwn.pos_eq hcap_pos oldPtr bs]
      sep_rw [uninit_split_append hfit hcap64]
      sym_branch hbr_z
      · exfalso
        rw [hx2] at hbr_z
        have hz := congrArg BitVec.toNat (beq_iff_eq.mp hbr_z)
        rw [toNat_ofNat64_of_lt (by omega)] at hz
        change srcBs.length = 0 at hz; omega
      · rw [hx2]
        have hcode_mc := Entails.trans hcode (append128_slice_memcpy_tail pl)
        refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
          (vec_u8_append_memcpy_tail hven_mc hcode_mc hmemcpy block heapIn drStackNeed rb (rbCur := ?_) dqSrc
            hsp hsp_bound ?_ ?_ ?_ ?_ ?_ ?_
            hv_nz hv_al hv_bnd hsrc_bnd hcap_pos hfit hcap64
            hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd))
        · sep_frame; exact sepConj_elim_right _ _
        · intro pc'
          refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
          simp only [hfit, ↓reduceIte]; unfold RustVecU8AtPtr RustVecAtPtr; sep_perm
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact {}
    · have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [List.length_nil, Nat.add_zero, List.append_nil] at hx2 hfit ⊢
      sym_branch hbr_z
      · sym_steps
        stack_frame join (rb.sp - 48#64)
        sym_stack_free
        rw [hx2, BitVec.add_zero]
        simp only [hfit, ↓reduceIte]
        sym_ret
        exact ⟨hv_nz, hv_al, by omega⟩
      · exfalso; rw [hx2] at hbr_z; simp at hbr_z

/-- Fast-path (pre-reserved) theorem for any `128` B `Vec<u8>::append_elements` atom matching
    `VecU8Append128AtomOk`. -/
theorem vec_u8_append_128_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : VecU8Append128AtomOk doReserveTarget atom memcpyTarget)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.targetBase memcpyTarget) ctx (memcpyUninitSpec dq srcBs))
    (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (cap : Nat) (bs srcBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8AppendFastSpec block vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq) := by
  let pl' := appendTplPlacement pl append128CanonAtom.id atom.id memcpyTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded append128CanonAtom pl' := by
    rw [← append_branch26_loaded_eq pl atom append128CanonAtom memcpyTarget doReserveTarget
      0x3c 0x70 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_mc hndef_dr hven]
    exact hcode
  have hmc' : ∀ dq srcBs, AbiCallOk onExit (pl'.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs) := by
    intro dq sb; simpa [pl', appendTplPlacement] using hmemcpy dq sb
  have hcore := vec_u8_append_128_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hmc'
    block emp (fun _ => emp) (fun _ => False) 0 vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq
    (fun _ => by
      apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [doReserve5CoreSpec]
      exact reaches_pure_4th_app fun ⟨_, _, _, _, _, _, _, _, hf⟩ => False.elim hf)
  exact append_core_to_fast (by simpa [pl', appendTplPlacement] using hcore)

/-- General pool-polymorphic theorem for any `128` B `Vec<u8>::append_elements` atom matching
    `VecU8Append128AtomOk`, parameterized by `doReservePoolSpec` (`align = 1, size = 1`) at
    `doReserveTarget`. -/
theorem vec_u8_append_128_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : VecU8Append128AtomOk doReserveTarget atom memcpyTarget)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.targetBase memcpyTarget) ctx (memcpyUninitSpec dq srcBs))
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdoReserve : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.targetBase doReserveTarget) ctx
        (doReservePoolSpec ops vecPtr oldPtr 1 1 oldCap bs b maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8AppendPoolSpec ops vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) := by
  let pl' := appendTplPlacement pl append128CanonAtom.id atom.id memcpyTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded append128CanonAtom pl' := by
    rw [← append_branch26_loaded_eq pl atom append128CanonAtom memcpyTarget doReserveTarget
      0x3c 0x70 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_mc hndef_dr hven]
    exact hcode
  have hmc' : ∀ dq srcBs, AbiCallOk onExit (pl'.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs) := by
    intro dq sb; simpa [pl', appendTplPlacement] using hmemcpy dq sb
  have hdr' : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl'.symAddr appendDoReserveSym) ctx
        (doReserve5CoreSpec ops.Block (ops.Heap b)
          (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
          (fun nc => ops.CanGrow b 1 1 oldCap nc)
          (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
          vecPtr oldPtr oldCap bs maxReq) := by
    intro hgt
    rw [show pl'.symAddr appendDoReserveSym = pl.targetBase doReserveTarget by
      simp [pl', appendTplPlacement, append_syms_ne]]
    exact hdoReserve hgt
  have hcore := vec_u8_append_128_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hmc'
    ops.Block (ops.Heap b)
    (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
    (fun nc => ops.CanGrow b 1 1 oldCap nc)
    (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs maxReq hdr'
  exact append_core_to_pool ops (by simpa [pl', appendTplPlacement] using hcore)

/-! ## 6. Canonical `116` B Variant (Unconditional `memcpy`, 3-Arg `do_reserve_and_handle`) -/

private theorem vec_u8_append_116_core_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : ∀ off, pl.veneerAt append116CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded append116CanonAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs))
    (block : BitVec 64 → Nat → SepProp)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (canGrow : Nat → Prop) (drStackNeed : Nat)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (maxReq : Nat)
    (hdoReserve : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr appendDoReserveSym) ctx
        (doReserve3CoreSpec block heapIn heapOut canGrow drStackNeed vecPtr oldPtr oldCap bs maxReq)) :
    AbiCallOk onExit (pl.atomAddr append116CanonAtom.id) ctx
      (vecU8AppendCoreSpec block heapIn heapOut canGrow drStackNeed
        vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs maxReq) := by
  have hven_mc := hven 0x38
  have hven_dr := hven 0x64
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecU8AppendCoreSpec]
  refine reaches_pure_4th_app fun ⟨hx0, hx1, hx2, hsrc_bnd, hgrow_pre⟩ => ?_
  subst hx0 hx1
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
  have hcap64 : oldCap < 2 ^ 64 := cap_lt_pow64_of_buf_facts hptr_nz hcap_ok
  have hsum64 : bs.length + srcBs.length < 2 ^ 64 := sum_lt_pow64_of_grow hcap64 hgrow_pre
  have hsub := sub_ofNat64_eq (a := oldCap) (b := bs.length) (by omega) hcap64
  have hadd := add_ofNat64_eq (a := bs.length) (b := srcBs.length) hsum64
  unfold RustVecU8AtPtr RustVecAtPtr
  sym_stack_alloc 48
  stack_frame split (rb.sp - 48#64) [16, 16, 16]
  sym_steps to 0x28
  sym_branch hbr_hi
  · have hgt : oldCap < bs.length + srcBs.length := by
      rw [hsub, hx2] at hbr_hi
      simp only [decide_eq_true_eq, BitVec.lt_def,
        toNat_ofNat64_of_lt (by omega : oldCap - bs.length < 2 ^ 64),
        toNat_ofNat64_of_lt (by omega : srcBs.length < 2 ^ 64)] at hbr_hi
      omega
    have hnot_le : ¬ (bs.length + srcBs.length ≤ oldCap) := by omega
    obtain ⟨hnew_max, hnew62, hcan⟩ := hgrow_pre hgt
    let newCap := Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)
    have hnew_pos : 0 < newCap := Pure.rawVecGrowCap_pos oldCap (bs.length + srcBs.length)
    have hnew_ge : bs.length + srcBs.length ≤ newCap :=
      Pure.rawVecGrowCap_ge_req oldCap (bs.length + srcBs.length)
    have hnew64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
    sym_steps to 0x64
    rw [hx2]
    have hsum_toNat : (BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat =
        bs.length + srcBs.length := by rw [toNat_ofNat64_of_lt (by omega), toNat_ofNat64_of_lt (by omega)]
    have hnew_max' : Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ maxReq := by rw [hsum_toNat]; exact hnew_max
    have hnew62' : Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ 2 ^ 62 := by rw [hsum_toNat]; exact hnew62
    have hcan' : canGrow (Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat)) := by rw [hsum_toNat]; exact hcan
    sep_apply (pack_raw_vec_at block hv_nz hv_al hv_bnd)
    sym_call (hdoReserve hgt)
    rw [hsum_toNat]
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
    sep_rw [uninit_split_append hnew_ge hnew64]
    sym_steps to 0x38
    have hsrc_toNat := toNat_ofNat64_of_lt (n := srcBs.length) (by omega)
    have hdst_bnd := dst_bnd_append hnew_ge hnp_va hnew64
    have hsrc_bnd' : rb.x1.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by rw [hsrc_toNat]; exact hsrc_bnd
    sym_call (hmemcpy dqSrc srcBs)
    sym_steps; stack_frame join (rb.sp - 48#64); sym_stack_free; rw [hadd]
    sep_rw [Entails.of_eq (ptsTo_append (addr := newPtr) (dq := .full) (bs1 := bs) (bs2 := srcBs) (by omega)).symm]
    sep_apply (pack_buf_append block hnew_pos hnew_ge hnp_max hnp_nz hnp_lt63 hnp_al hnp_va hnp_bnd)
    simp only [hnot_le, ↓reduceIte, List.length_append]; sym_pack_post [newPtr]
  · have hfit : bs.length + srcBs.length ≤ oldCap := by
      rw [hsub, hx2] at hbr_hi
      simp only [decide_eq_false_iff_not, BitVec.lt_def,
        toNat_ofNat64_of_lt (by omega : oldCap - bs.length < 2 ^ 64),
        toNat_ofNat64_of_lt (by omega : srcBs.length < 2 ^ 64)] at hbr_hi
      omega
    by_cases hsrc_pos : 0 < srcBs.length
    · have hcap_pos : 0 < oldCap := by omega
      obtain ⟨hptr_al, hptr_va, hptr_bnd⟩ := hcap_ok hcap_pos
      rw [RustVecBufOwn.pos_eq hcap_pos oldPtr bs]
      sep_rw [uninit_split_append hfit hcap64]
      sym_steps to 0x38
      rw [hx2]
      have hsrc_toNat := toNat_ofNat64_of_lt (n := srcBs.length) (by omega)
      have hdst_bnd := dst_bnd_append hfit hptr_va hcap64
      have hsrc_bnd' : rb.x1.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by rw [hsrc_toNat]; exact hsrc_bnd
      sym_call (hmemcpy dqSrc srcBs)
      sym_steps
      stack_frame join (rb.sp - 48#64)
      sym_stack_free
      rw [hadd]
      sep_rw [Entails.of_eq (ptsTo_append (addr := oldPtr) (dq := .full) (bs1 := bs) (bs2 := srcBs)
        (by omega)).symm]
      sep_apply (pack_buf_append block hcap_pos hfit hcap_max hptr_nz hptr_lt63 hptr_al hptr_va hptr_bnd)
      simp only [hfit, ↓reduceIte, List.length_append]
      sym_ret
      exact ⟨hv_nz, hv_al, by omega⟩
    · have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [List.length_nil, Nat.add_zero, List.append_nil] at hx2 hfit ⊢
      sym_steps to 0x38
      rw [hx2]
      have hdst_bnd0 : (oldPtr + BitVec.ofNat 64 bs.length).toNat + (0#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
        have := (oldPtr + BitVec.ofNat 64 bs.length).isLt; simp; omega
      have hsrc_bnd0 : rb.x1.toNat + (0#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
        have := rb.x1.isLt; simp; omega
      sep_apply (show RustVecBufOwn block 1 oldCap oldPtr bs maxReq ⊢
          ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (0#64 : BitVec 64).toNat ∗
          RustVecBufOwn block 1 oldCap oldPtr bs maxReq from by
        simp [ptsToUninit_zero]; exact Entails.rfl)
      sym_call (hmemcpy dqSrc [])
      sym_steps
      stack_frame join (rb.sp - 48#64)
      sym_stack_free
      simp only [hfit, ↓reduceIte, ptsTo_nil]
      sym_ret
      exact ⟨hv_nz, hv_al, by omega⟩

/-- Fast-path (pre-reserved) theorem for any `116` B `Vec<u8>::append_elements` atom matching
    `VecU8Append116AtomOk`. -/
theorem vec_u8_append_116_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : VecU8Append116AtomOk doReserveTarget atom memcpyTarget)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.targetBase memcpyTarget) ctx (memcpyUninitSpec dq srcBs))
    (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (cap : Nat) (bs srcBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8AppendFastSpec block vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq) := by
  let pl' := appendTplPlacement pl append116CanonAtom.id atom.id memcpyTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded append116CanonAtom pl' := by
    rw [← append_branch26_loaded_eq pl atom append116CanonAtom memcpyTarget doReserveTarget
      0x38 0x64 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_mc hndef_dr hven]
    exact hcode
  have hmc' : ∀ dq srcBs, AbiCallOk onExit (pl'.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs) := by
    intro dq sb; simpa [pl', appendTplPlacement] using hmemcpy dq sb
  have hcore := vec_u8_append_116_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hmc'
    block emp (fun _ => emp) (fun _ => False) 0 vecPtr oldPtr srcPtr dqSrc cap bs srcBs maxReq
    (fun _ => by
      apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [doReserve3CoreSpec]
      exact reaches_pure_4th_app fun ⟨_, _, _, hf⟩ => False.elim hf)
  exact append_core_to_fast (by simpa [pl', appendTplPlacement] using hcore)

/-- General pool-polymorphic theorem for any `116` B `Vec<u8>::append_elements` atom matching
    `VecU8Append116AtomOk`, parameterized by `crateDoReserveU8PoolSpec` at `doReserveTarget`. -/
theorem vec_u8_append_116_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (doReserveTarget : TargetRef) (atom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : VecU8Append116AtomOk doReserveTarget atom memcpyTarget)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_dr : pl.isUndefWeakTarget doReserveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.targetBase memcpyTarget) ctx (memcpyUninitSpec dq srcBs))
    (vecPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdoReserve : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.targetBase doReserveTarget) ctx
        (crateDoReserveU8PoolSpec ops vecPtr oldPtr oldCap bs b maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (vecU8AppendPoolSpec ops vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) := by
  let pl' := appendTplPlacement pl append116CanonAtom.id atom.id memcpyTarget doReserveTarget
  have hcode' : ctx ⊢ CodeAtomLoaded append116CanonAtom pl' := by
    rw [← append_branch26_loaded_eq pl atom append116CanonAtom memcpyTarget doReserveTarget
      0x38 0x64 (by decide) hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_mc hndef_dr hven]
    exact hcode
  have hmc' : ∀ dq srcBs, AbiCallOk onExit (pl'.symAddr appendMemcpySym) ctx (memcpyUninitSpec dq srcBs) := by
    intro dq sb; simpa [pl', appendTplPlacement] using hmemcpy dq sb
  have hdr' : oldCap < bs.length + srcBs.length →
      AbiCallOk onExit (pl'.symAddr appendDoReserveSym) ctx
        (doReserve3CoreSpec ops.Block (ops.Heap b)
          (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
          (fun nc => ops.CanGrow b 1 1 oldCap nc)
          (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
          vecPtr oldPtr oldCap bs maxReq) := by
    intro hgt
    rw [show pl'.symAddr appendDoReserveSym = pl.targetBase doReserveTarget by
      simp [pl', appendTplPlacement, append_syms_ne]]
    exact hdoReserve hgt
  have hcore := vec_u8_append_116_core_canon_ok (pl := pl') (fun _ => rfl) hcode' hmc'
    ops.Block (ops.Heap b)
    (fun nc => ops.Heap (ops.afterGrow b 1 oldCap nc))
    (fun nc => ops.CanGrow b 1 1 oldCap nc)
    (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    vecPtr oldPtr srcPtr dqSrc oldCap bs srcBs maxReq hdr'
  exact append_core_to_pool ops (by simpa [pl', appendTplPlacement] using hcore)

end VerifiedLibraries.RustStd

end
