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
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecDropTemplates
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.RustStd.Proofs.Str.StringRep

/-!
# `core::ptr::drop_in_place<alloc::string::String>` (`VerifiedLibraries.RustStd.Proofs.Str.StringDrop`)

Canonical byte-matched, pool-polymorphic `AbiCallOk` verification of both standard AArch64 code
shapes emitted for `core::ptr::drop_in_place<alloc::string::String>`:

1. **Variant 1 (`24` B, `6` insns, inlined)**: byte-identical to `vecDropU8TemplateBytes`
   (`VecDropTemplates.lean`), lifted directly to `RustStringAtPtr` (`stringDropU8PoolSpec`,
   `string_drop_u8_atom_ok`) and packaged as a `DropAtomContract 24` (`string_drop_u8_to_dropContract`)
   for `Vec<String>` / `RustElemsAt` drops.
2. **Variant 2 (`60` B, `15` insns, uninlined wrapper)**: allocates a 32-byte frame, calls
   `Vec<u8>::drop` (`+0x10 .call26`), frees the frame, and tail-calls `RawVec<u8>::drop`
   (`+0x20 .jump26`; unwind pad `+0x24..+0x3c` unreached on normal return). Verified both
   generically (`string_drop_wrapper_gen_atom_ok`) and specialized to `stringDropU8PoolSpec`
   (`string_drop_wrapper_atom_ok`, `string_drop_wrapper_to_dropContract`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Pool-Polymorphic `String` Drop Spec & Variant 1 (`24` B Inlined) -/

/-- Pool-polymorphic `AbiSpec` for `core::ptr::drop_in_place<String>` over `RustStringAtPtr`:
    frees the heap buffer when `cap > 0` and leaves the 24-byte `String` header words intact
    in place. -/
@[expose] def stringDropU8PoolSpec {B : Type} (Heap : B → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (stackNeed : Nat) (afterDealloc : B → Nat → B)
    (b : B) (strPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = strPtr⌝ ∗ RustStringAtPtr Block strPtr cap ptr bs maxReq ∗ Heap b
  post := fun _ _ =>
    ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (strPtr + 8#64) .full ptr ∗
    ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    Heap (if cap = 0 then b else afterDealloc b cap)

#derive_abi_frames stringDropU8PoolSpec

/-- Pool-polymorphic verification of ANY carved 24-byte inlined `drop_in_place<String>` atom
    (byte-identical to `vecDropU8TemplateBytes`) against `stringDropU8PoolSpec`. -/
theorem string_drop_u8_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (dropAtom : CodeAtom) (hok : VecDropU8AtomOk ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (b : B) (strPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (stringDropU8PoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
        b strPtr cap ptr bs maxReq) := by
  have hbase := vec_drop_u8_bytes_atom_ok ops dropAtom hok hven b strPtr cap ptr bs maxReq
    hops_ctx hcode
  refine AbiCallOk.conseq
    (spec := vecDropU8BytesPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
      b strPtr cap ptr bs maxReq)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hbase
  dsimp only [stringDropU8PoolSpec, vecDropU8BytesPoolSpec, RustStringAtPtr]
  exact sepConj_mono_right _ (sepConj_mono_left _ (sepConj_elim_right _ _))

private theorem reaches_pure_4th_str_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_exists_4th_str_drop {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ Φ x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, Φ x) ∗ rest) post := by
  refine Reaches.mono_pre (P' := (∃ₛ x, Φ x) ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x)

/-- Generic adapter packaging any `stringDropU8PoolSpec` proof at `dropPc` as a
    `DropAtomContract 24` over `RustStringAt` and existential heap `∃ₛ b, Heap b`. -/
theorem string_drop_to_dropContract {B : Type} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (afterDealloc : B → Nat → B) (dropPc : BitVec 64)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdrop : ∀ (b : B) (strPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)),
      AbiCallOk onExit dropPc ctx
        (stringDropU8PoolSpec Heap Block stackNeed afterDealloc b strPtr cap ptr bs maxReq)) :
    DropAtomContract 24 (fun strPtr bs => RustStringAt Block strPtr bs maxReq)
      onExit ctx dropPc (∃ₛ b : B, Heap b) stackNeed := by
  constructor
  intro strPtr bs
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only []
  refine Reaches.mono_pre (by unfold RustStringAt; sep_perm) ?_
  apply reaches_pure_4th_str_drop; intro hx0
  apply reaches_exists_4th_str_drop; intro cap
  apply reaches_exists_4th_str_drop; intro ptr
  refine Reaches.mono_pre
    (P' := (∃ₛ b : B, Heap b) ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
      RustStringAtPtr Block strPtr cap ptr bs maxReq)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  apply Reaches.exists_left; intro b
  have hcall := hdrop b strPtr cap ptr bs rb0 stackNeed hsp (Nat.le_refl _)
  refine Reaches.bupd_post (Reaches.conseq ?_ ?_ hcall)
  · dsimp only [stringDropU8PoolSpec]
    exact Entails.trans (pure_sepConj_intro_left hx0 Entails.rfl) (by sep_perm)
  · intro pc'
    dsimp only [stringDropU8PoolSpec]
    refine Entails.trans ?_ (bupd_frame_l _ _)
    refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (bupd_mono (sepExists_intro
      (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
        ptsToUninit strPtr 24 ∗ (∃ₛ b : B, Heap b)) rb'))
    refine Entails.trans ?_ (bupd_frame_l _ _)
    refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
    refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
    refine sepConj_mono_right _ ?_
    have hhdr := ptsToU64_triple_reclaim_uninit strPtr (BitVec.ofNat 64 cap) ptr
      (BitVec.ofNat 64 bs.length)
    have hheap := sepExists_intro Heap (if cap = 0 then b else afterDealloc b cap)
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hhdr hheap) (bupd_frame_r _ _))

/-- Package any carved 24-byte inlined `drop_in_place<String>` atom as `DropAtomContract 24`
    over `RustStringAt` and existential heap `∃ₛ b, ops.Heap b`. -/
theorem string_drop_u8_to_dropContract {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (dropAtom : CodeAtom) (hok : VecDropU8AtomOk ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    DropAtomContract 24 (fun strPtr bs => RustStringAt ops.Block strPtr bs maxReq)
      onExit ctx (pl.atomAddr dropAtom.id) (∃ₛ b : B, ops.Heap b) ops.deallocStackNeed :=
  string_drop_to_dropContract ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
    (pl.atomAddr dropAtom.id) maxReq
    (fun b strPtr cap ptr bs =>
      string_drop_u8_atom_ok ops dropAtom hok hven b strPtr cap ptr bs maxReq hops_ctx hcode)

/-! ## 2. Variant 2: Uninlined `60` B `drop_in_place<String>` Wrapper -/

/-- Canonical 15-word uninlined `drop_in_place<String>` wrapper (`60` B), with branch immediates
    zeroed at `+0x10` (`Vec<u8>::drop`), `+0x20` (`RawVec<u8>::drop` tail call), and unreached
    unwind pad calls at `+0x2c`, `+0x34`, and `+0x38`. -/
@[expose] def stringDropWrapperTemplateWords : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xaa0003f3#32,
    0x94000000#32, 0xaa1303e0#32, 0xa9414ff4#32, 0xa8c27bfd#32,
    0x14000000#32, 0xaa0003f4#32, 0xaa1303e0#32, 0x94000000#32,
    0xaa1403e0#32, 0x94000000#32, 0x94000000#32 ]

/-- Byte representation of `stringDropWrapperTemplateWords` (`60` B). -/
@[expose] def stringDropWrapperTemplateBytes : List (BitVec 8) :=
  wordsToBytes stringDropWrapperTemplateWords

/-- 5-relocation table for the 60-byte uninlined `drop_in_place<String>` wrapper. -/
@[expose] def stringDropWrapperRelocsOf
    (vecDropTarget rawVecDropTarget unwindDropTarget : TargetRef)
    (unwindResumeTarget : TargetRef := .sym "_Unwind_Resume" false)
    (panicInCleanupTarget : TargetRef :=
      .sym "_RNvNtCs2kXltWtc1W_4core9panicking16panic_in_cleanup" false) : List RelocSite :=
  [ { offset := 0x10, kind := .call26, target := vecDropTarget, addend := 0 },
    { offset := 0x20, kind := .jump26, target := rawVecDropTarget, addend := 0 },
    { offset := 0x2c, kind := .call26, target := unwindDropTarget, addend := 0 },
    { offset := 0x34, kind := .call26, target := unwindResumeTarget, addend := 0 },
    { offset := 0x38, kind := .call26, target := panicInCleanupTarget, addend := 0 } ]

/-- Shape-matching predicate for a carved 60-byte uninlined `drop_in_place<String>` atom. -/
structure StringDropWrapperAtomOk
    (vecDropTarget rawVecDropTarget unwindDropTarget : TargetRef)
    (unwindResumeTarget : TargetRef := .sym "_Unwind_Resume" false)
    (panicInCleanupTarget : TargetRef :=
      .sym "_RNvNtCs2kXltWtc1W_4core9panicking16panic_in_cleanup" false)
    (dropAtom : CodeAtom) : Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = stringDropWrapperTemplateBytes := by decide
  relocs_ok : dropAtom.relocs =
    stringDropWrapperRelocsOf vecDropTarget rawVecDropTarget unwindDropTarget
      unwindResumeTarget panicInCleanupTarget := by rfl

/-- Generic `AbiSpec` for a unary `x0 = ptr` destructor transforming `Pre` to `Post`. -/
@[expose] def unaryDropSpec (ptr : BitVec 64) (Pre Post : SepProp) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ Pre
  post := fun _ _ => Post

#derive_abi_frames unaryDropSpec

/-- Pool-polymorphic `AbiSpec` for `RawVec<u8>::drop` over `RustRawVecAt` (`16` B `[cap, ptr]`). -/
@[expose] def rawVecDropU8PoolSpec {B : Type} (Heap : B → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (stackNeed : Nat) (afterDealloc : B → Nat → B)
    (b : B) (selfPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ RustRawVecAt Block 1 selfPtr cap ptr bs maxReq ∗ Heap b
  post := fun _ _ =>
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (selfPtr + 8#64) .full ptr ∗
    Heap (if cap = 0 then b else afterDealloc b cap)

#derive_abi_frames rawVecDropU8PoolSpec

private def strDropWrapVecSym : String := "__ruststd_str_drop_wrap_vec"
private def strDropWrapRawVecSym : String := "__ruststd_str_drop_wrap_rawvec"
private def strDropWrapUnwindDropSym : String := "__ruststd_str_drop_wrap_unwind_drop"
private def strDropWrapUnwindResumeSym : String := "__ruststd_str_drop_wrap_unwind_resume"
private def strDropWrapPanicSym : String := "__ruststd_str_drop_wrap_panic"

private def strDropWrapCanonAtomId : AtomId := ⟨"__ruststd_string_drop_wrap_tpl", 0⟩

private def strDropWrapPrefixCanonAtom : CodeAtom where
  id := strDropWrapCanonAtomId
  debugName := ".text.string_drop_wrap_prefix"
  align := 4
  bytes := wordsToBytes (stringDropWrapperTemplateWords.take 9)
  relocs :=
    [ { offset := 0x10, kind := .call26, target := .sym strDropWrapVecSym false, addend := 0 },
      { offset := 0x20, kind := .jump26, target := .sym strDropWrapRawVecSym false, addend := 0 } ]

private def strDropWrapFullCanonAtom : CodeAtom where
  id := strDropWrapCanonAtomId
  debugName := ".text.string_drop_wrap_full"
  align := 4
  bytes := stringDropWrapperTemplateBytes
  relocs :=
    [ { offset := 0x10, kind := .call26, target := .sym strDropWrapVecSym false, addend := 0 },
      { offset := 0x20, kind := .jump26, target := .sym strDropWrapRawVecSym false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .sym strDropWrapUnwindDropSym true, addend := 0 },
      { offset := 0x34, kind := .call26, target := .sym strDropWrapUnwindResumeSym true, addend := 0 },
      { offset := 0x38, kind := .call26, target := .sym strDropWrapPanicSym true, addend := 0 } ]

private def strDropWrapTplPlacement (pl : LinkPlacement) (actualId : AtomId)
    (vecDropTarget rawVecDropTarget unwindDropTarget unwindResumeTarget
      panicInCleanupTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == strDropWrapCanonAtomId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == strDropWrapVecSym then pl.resolveTarget vecDropTarget 0
    else if nm == strDropWrapRawVecSym then pl.resolveTarget rawVecDropTarget 0
    else if nm == strDropWrapUnwindDropSym then pl.resolveTarget unwindDropTarget 0
    else if nm == strDropWrapUnwindResumeSym then pl.resolveTarget unwindResumeTarget 0
    else if nm == strDropWrapPanicSym then pl.resolveTarget panicInCleanupTarget 0
    else pl.symAddr nm
  undefWeak nm :=
    if nm == strDropWrapUnwindDropSym then pl.isUndefWeakTarget unwindDropTarget
    else if nm == strDropWrapUnwindResumeSym then pl.isUndefWeakTarget unwindResumeTarget
    else if nm == strDropWrapPanicSym then pl.isUndefWeakTarget panicInCleanupTarget
    else false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem str_drop_wrap_full_to_prefix (pl : LinkPlacement) :
    CodeAtomLoaded strDropWrapFullCanonAtom pl ⊢
      CodeAtomLoaded strDropWrapPrefixCanonAtom pl := by
  have hrange : CodeAtomLoaded strDropWrapFullCanonAtom pl ⊢
      CodeAtomRangeLoaded strDropWrapPrefixCanonAtom pl 0 0x24 :=
    CodeAtomLoaded.sliceRange_noReloc (h1 := by decide) (h2 := by decide)
      (hle := by decide) (hlen := by decide +kernel) (hvalid := by decide +kernel)
  exact hrange.trans
    (CodeAtomRangeLoaded.zero_to_full (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem str_drop_wrap_loaded_eq (pl : LinkPlacement) (dropAtom : CodeAtom)
    (vecDropTarget rawVecDropTarget unwindDropTarget unwindResumeTarget
      panicInCleanupTarget : TargetRef)
    (hok : StringDropWrapperAtomOk vecDropTarget rawVecDropTarget unwindDropTarget
      unwindResumeTarget panicInCleanupTarget dropAtom)
    (hvec_ndef : pl.isUndefWeakTarget vecDropTarget = false)
    (hraw_ndef : pl.isUndefWeakTarget rawVecDropTarget = false)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none) :
    CodeAtomLoaded dropAtom pl =
      CodeAtomLoaded strDropWrapFullCanonAtom
        (strDropWrapTplPlacement pl dropAtom.id vecDropTarget rawVecDropTarget
          unwindDropTarget unwindResumeTarget panicInCleanupTarget) := by
  refine codeAtomLoaded_branch26_map_eq dropAtom strDropWrapFullCanonAtom pl
    (strDropWrapTplPlacement pl dropAtom.id vecDropTarget rawVecDropTarget
      unwindDropTarget unwindResumeTarget panicInCleanupTarget)
    (fun r =>
      if r.offset == 0x10 then { r with target := .sym strDropWrapVecSym false }
      else if r.offset == 0x20 then { r with target := .sym strDropWrapRawVecSym false }
      else if r.offset == 0x2c then { r with target := .sym strDropWrapUnwindDropSym true }
      else if r.offset == 0x34 then { r with target := .sym strDropWrapUnwindResumeSym true }
      else { r with target := .sym strDropWrapPanicSym true })
    hok.align_ok hok.bytes_ok ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [strDropWrapTplPlacement, strDropWrapFullCanonAtom]
  · simp [hok.relocs_ok, stringDropWrapperRelocsOf, strDropWrapFullCanonAtom]
  · intro r hr
    simp only [hok.relocs_ok, stringDropWrapperRelocsOf, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro r hr
    simp only [hok.relocs_ok, stringDropWrapperRelocsOf, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [strDropWrapTplPlacement, LinkPlacement.resolveTarget, strDropWrapVecSym]
      · exact hvec_ndef
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [strDropWrapTplPlacement, LinkPlacement.resolveTarget, strDropWrapVecSym,
          strDropWrapRawVecSym]
      · exact hraw_ndef
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [strDropWrapTplPlacement, LinkPlacement.resolveTarget, strDropWrapVecSym,
          strDropWrapRawVecSym, strDropWrapUnwindDropSym]
      · simp [strDropWrapTplPlacement, LinkPlacement.isUndefWeakTarget, strDropWrapUnwindDropSym]
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [strDropWrapTplPlacement, LinkPlacement.resolveTarget, strDropWrapVecSym,
          strDropWrapRawVecSym, strDropWrapUnwindDropSym, strDropWrapUnwindResumeSym]
      · simp [strDropWrapTplPlacement, LinkPlacement.isUndefWeakTarget, strDropWrapUnwindDropSym,
          strDropWrapUnwindResumeSym]
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [strDropWrapTplPlacement, LinkPlacement.resolveTarget, strDropWrapVecSym,
          strDropWrapRawVecSym, strDropWrapUnwindDropSym, strDropWrapUnwindResumeSym,
          strDropWrapPanicSym]
      · simp [strDropWrapTplPlacement, LinkPlacement.isUndefWeakTarget, strDropWrapUnwindDropSym,
          strDropWrapUnwindResumeSym, strDropWrapPanicSym]

private theorem str_drop_wrap_prefix_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (strPtr : BitVec 64) (Pre Mid Post : SepProp) (vecStack rawVecStack : Nat)
    (hven : ∀ off, pl.veneerAt strDropWrapPrefixCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded strDropWrapPrefixCanonAtom pl)
    (hvec : AbiCallOk onExit (pl.symAddr strDropWrapVecSym) ctx
      (unaryDropSpec strPtr Pre Mid vecStack))
    (hraw : AbiCallOk onExit (pl.symAddr strDropWrapRawVecSym) ctx
      (unaryDropSpec strPtr Mid Post rawVecStack)) :
    AbiCallOk onExit (pl.atomAddr strDropWrapPrefixCanonAtom.id) ctx
      (unaryDropSpec strPtr Pre Post (Nat.max (32 + vecStack) rawVecStack)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [unaryDropSpec]
  sym_open_inv [] as ⟨hx0⟩
  have hv16 : pl.veneerAt strDropWrapPrefixCanonAtom.id 16 = none := hven 16
  have hv32 : pl.veneerAt strDropWrapPrefixCanonAtom.id 32 = none := hven 32
  sym_stack_alloc 32
  stack_frame split (rb0.sp - 32#64) [16, 16]
  sym_block
  sym_call hvec
  sym_block
  stack_frame join (rb0.sp - 32#64)
  sym_stack_free
  sym_call hraw

/-- Generic verification of ANY carved 60-byte uninlined `drop_in_place<String>` wrapper atom,
    sequentially composing arbitrary `Vec<u8>::drop` (`Pre → Mid`) and `RawVec<u8>::drop`
    (`Mid → Post`) contracts. -/
theorem string_drop_wrapper_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dropAtom : CodeAtom)
    (vecDropTarget rawVecDropTarget unwindDropTarget : TargetRef)
    (unwindResumeTarget : TargetRef := .sym "_Unwind_Resume" false)
    (panicInCleanupTarget : TargetRef :=
      .sym "_RNvNtCs2kXltWtc1W_4core9panicking16panic_in_cleanup" false)
    (hok : StringDropWrapperAtomOk vecDropTarget rawVecDropTarget unwindDropTarget
      unwindResumeTarget panicInCleanupTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (strPtr : BitVec 64) (Pre Mid Post : SepProp) (vecStack rawVecStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (hvec : AbiCallOk onExit (pl.resolveTarget vecDropTarget 0) ctx
      (unaryDropSpec strPtr Pre Mid vecStack))
    (hraw : AbiCallOk onExit (pl.resolveTarget rawVecDropTarget 0) ctx
      (unaryDropSpec strPtr Mid Post rawVecStack))
    (hvec_ndef : pl.isUndefWeakTarget vecDropTarget = false := by rfl)
    (hraw_ndef : pl.isUndefWeakTarget rawVecDropTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (unaryDropSpec strPtr Pre Post (Nat.max (32 + vecStack) rawVecStack)) := by
  let pl' := strDropWrapTplPlacement pl dropAtom.id vecDropTarget rawVecDropTarget
    unwindDropTarget unwindResumeTarget panicInCleanupTarget
  have hcode_full : ctx ⊢ CodeAtomLoaded strDropWrapFullCanonAtom pl' :=
    (str_drop_wrap_loaded_eq pl dropAtom vecDropTarget rawVecDropTarget unwindDropTarget
      unwindResumeTarget panicInCleanupTarget hok hvec_ndef hraw_ndef hven) ▸ hcode
  have hcode' : ctx ⊢ CodeAtomLoaded strDropWrapPrefixCanonAtom pl' :=
    hcode_full.trans (str_drop_wrap_full_to_prefix pl')
  have hvec' : AbiCallOk onExit (pl'.symAddr strDropWrapVecSym) ctx
      (unaryDropSpec strPtr Pre Mid vecStack) := by
    have hsym : pl'.symAddr strDropWrapVecSym = pl.resolveTarget vecDropTarget 0 := by
      simp [pl', strDropWrapTplPlacement]
    rw [hsym]; exact hvec
  have hraw' : AbiCallOk onExit (pl'.symAddr strDropWrapRawVecSym) ctx
      (unaryDropSpec strPtr Mid Post rawVecStack) := by
    have hsym : pl'.symAddr strDropWrapRawVecSym = pl.resolveTarget rawVecDropTarget 0 := by
      simp [pl', strDropWrapTplPlacement, strDropWrapVecSym, strDropWrapRawVecSym]
    rw [hsym]; exact hraw
  have haddr : pl'.atomAddr strDropWrapPrefixCanonAtom.id = pl.atomAddr dropAtom.id := by
    simp [pl', strDropWrapTplPlacement, strDropWrapPrefixCanonAtom]
  rw [← haddr]
  exact str_drop_wrap_prefix_canon_ok strPtr Pre Mid Post vecStack rawVecStack
    (fun _ => rfl) hcode' hvec' hraw'

/-- Specialized verification of ANY carved 60-byte uninlined `drop_in_place<String>` wrapper
    against `stringDropU8PoolSpec`, given a no-op `Vec<u8>::drop` (`dummyNoopSpec`) and a
    `rawVecDropU8PoolSpec` proof for `RawVec<u8>::drop`. -/
theorem string_drop_wrapper_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (rawVecStack : Nat) (afterDealloc : B → Nat → B)
    (dropAtom : CodeAtom)
    (vecDropTarget rawVecDropTarget unwindDropTarget : TargetRef)
    (unwindResumeTarget : TargetRef := .sym "_Unwind_Resume" false)
    (panicInCleanupTarget : TargetRef :=
      .sym "_RNvNtCs2kXltWtc1W_4core9panicking16panic_in_cleanup" false)
    (hok : StringDropWrapperAtomOk vecDropTarget rawVecDropTarget unwindDropTarget
      unwindResumeTarget panicInCleanupTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (b : B) (strPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (hvec_noop : AbiCallOk onExit (pl.resolveTarget vecDropTarget 0) ctx dummyNoopSpec)
    (hraw : AbiCallOk onExit (pl.resolveTarget rawVecDropTarget 0) ctx
      (rawVecDropU8PoolSpec Heap Block rawVecStack afterDealloc b strPtr cap ptr bs maxReq))
    (hvec_ndef : pl.isUndefWeakTarget vecDropTarget = false := by rfl)
    (hraw_ndef : pl.isUndefWeakTarget rawVecDropTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (stringDropU8PoolSpec Heap Block (Nat.max 32 rawVecStack) afterDealloc
        b strPtr cap ptr bs maxReq) := by
  let Mid : SepProp :=
    RustRawVecAt Block 1 strPtr cap ptr bs maxReq ∗
    ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    Heap b
  let Post : SepProp :=
    ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (strPtr + 8#64) .full ptr ∗
    ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    Heap (if cap = 0 then b else afterDealloc b cap)
  have hvec_u : AbiCallOk onExit (pl.resolveTarget vecDropTarget 0) ctx
      (unaryDropSpec strPtr Mid Mid 0) := by
    have hf := hvec_noop.frame Mid
    refine AbiCallOk.conseq (spec := dummyNoopSpec.frame Mid)
      (by dsimp [AbiSpec.frame, dummyNoopSpec, unaryDropSpec]; omega)
      (fun rb => ?_) (fun _ _ => ?_) hf
    · dsimp only [unaryDropSpec, AbiSpec.frame, dummyNoopSpec]
      refine pure_sepConj_elim_left fun _ => by sep_perm
    · dsimp only [unaryDropSpec, AbiSpec.frame, dummyNoopSpec]
      sep_perm
  have hraw_u : AbiCallOk onExit (pl.resolveTarget rawVecDropTarget 0) ctx
      (unaryDropSpec strPtr Mid Post rawVecStack) := by
    have hf := hraw.frame (ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length))
    refine AbiCallOk.conseq
      (spec := (rawVecDropU8PoolSpec Heap Block rawVecStack afterDealloc b strPtr cap ptr bs
        maxReq).frame (ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length)))
      (by dsimp [AbiSpec.frame, rawVecDropU8PoolSpec, unaryDropSpec]; omega)
      (fun rb => ?_) (fun _ _ => ?_) hf
    · dsimp only [unaryDropSpec, AbiSpec.frame, rawVecDropU8PoolSpec, Mid]
      sep_perm
    · dsimp only [unaryDropSpec, AbiSpec.frame, rawVecDropU8PoolSpec, Post]
      sep_perm
  have hgen := string_drop_wrapper_gen_atom_ok dropAtom vecDropTarget rawVecDropTarget
    unwindDropTarget unwindResumeTarget panicInCleanupTarget hok hven
    strPtr Mid Mid Post 0 rawVecStack hcode hvec_u hraw_u hvec_ndef hraw_ndef
  refine AbiCallOk.conseq
    (spec := unaryDropSpec strPtr Mid Post (Nat.max (32 + 0) rawVecStack))
    (by dsimp [stringDropU8PoolSpec, unaryDropSpec]; omega)
    (fun rb => ?_) (fun _ _ => Entails.rfl) hgen
  dsimp only [stringDropU8PoolSpec, unaryDropSpec, RustStringAtPtr, RustVecU8AtPtr,
    RustVecAtPtr, RustRawVecAt, Mid]
  refine sepConj_mono_right _ ?_
  refine Entails.trans (by sep_perm) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine pure_sepConj_elim_left fun ⟨hne, hal, hbnd, _⟩ => ?_
  have hp16 : strPtr ≠ 0#64 ∧ strPtr.toNat % 8 = 0 ∧ strPtr.toNat + 16 ≤ 2 ^ 64 :=
    ⟨hne, hal, by omega⟩
  exact Entails.trans (pure_sepConj_intro_left hp16 Entails.rfl) (by sep_perm)

/-- Package any carved 60-byte uninlined `drop_in_place<String>` wrapper atom as
    `DropAtomContract 24` over `RustStringAt` and existential heap `∃ₛ b, Heap b`. -/
theorem string_drop_wrapper_to_dropContract {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (rawVecStack : Nat) (afterDealloc : B → Nat → B)
    (dropAtom : CodeAtom)
    (vecDropTarget rawVecDropTarget unwindDropTarget : TargetRef)
    (unwindResumeTarget : TargetRef := .sym "_Unwind_Resume" false)
    (panicInCleanupTarget : TargetRef :=
      .sym "_RNvNtCs2kXltWtc1W_4core9panicking16panic_in_cleanup" false)
    (hok : StringDropWrapperAtomOk vecDropTarget rawVecDropTarget unwindDropTarget
      unwindResumeTarget panicInCleanupTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (hvec_noop : AbiCallOk onExit (pl.resolveTarget vecDropTarget 0) ctx dummyNoopSpec)
    (hraw : ∀ (b : B) (strPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.resolveTarget rawVecDropTarget 0) ctx
        (rawVecDropU8PoolSpec Heap Block rawVecStack afterDealloc b strPtr cap ptr bs maxReq))
    (hvec_ndef : pl.isUndefWeakTarget vecDropTarget = false := by rfl)
    (hraw_ndef : pl.isUndefWeakTarget rawVecDropTarget = false := by rfl) :
    DropAtomContract 24 (fun strPtr bs => RustStringAt Block strPtr bs maxReq)
      onExit ctx (pl.atomAddr dropAtom.id) (∃ₛ b : B, Heap b) (Nat.max 32 rawVecStack) :=
  string_drop_to_dropContract Heap Block (Nat.max 32 rawVecStack) afterDealloc
    (pl.atomAddr dropAtom.id) maxReq
    (fun b strPtr cap ptr bs =>
      string_drop_wrapper_atom_ok Heap Block rawVecStack afterDealloc dropAtom
        vecDropTarget rawVecDropTarget unwindDropTarget unwindResumeTarget panicInCleanupTarget
        hok hven b strPtr cap ptr bs maxReq hcode hvec_noop (hraw b strPtr cap ptr bs)
        hvec_ndef hraw_ndef)

end VerifiedLibraries.RustStd

end
