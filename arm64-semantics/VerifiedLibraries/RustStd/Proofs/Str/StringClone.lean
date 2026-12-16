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
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra
public import VerifiedLibraries.RustStd.Proofs.Str.StringRep

/-!
# `<alloc::string::String as core::clone::Clone>::clone` (`VerifiedLibraries.RustStd.Proofs.Str.StringClone`)

Canonical byte-matched, pool-polymorphic `AbiCallOk` verification of `liballoc`'s
`<alloc::string::String as core::clone::Clone>::clone` (`132` B, `33` instructions):

1. `stringCloneTemplateWords` / `stringCloneTemplateBytes` / `StringCloneAtomOk` (4-reloc standard
   form with arbitrary `handleErrorTarget` and `memcpyTarget`, plus `StringCloneAtomNoErrOk` for
   3-reloc forms omitting the unreached `0x80` error call);
2. `stringCloneBytesPoolSpec` & `string_clone_bytes_atom_ok`: raw `RustVecU8AtPtr` contract over
   `AllocOnlyPoolOps` and `memcpyUninitSpec`;
3. `stringClonePoolSpec` & `string_clone_atom_ok`: UTF-8-preserving `RustStringAtPtr` contract.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Canonical Template & Atom-Shape Predicates -/

/-- Canonical 33-word instruction template for `<alloc::string::String as Clone>::clone` (`132` B),
    with `.call26` immediates zeroed at `+0x20`, `+0x2c`, `+0x40`, and `+0x80`. -/
@[expose] def stringCloneTemplateWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32,
    0xf9400813#32, 0xaa0803f4#32, 0xb4000233#32, 0xf9400416#32,
    0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x94000000#32,
    0xb4000240#32, 0xaa1603e1#32, 0xaa1303e2#32, 0xaa0003f5#32,
    0x94000000#32, 0xa9005693#32, 0xf9000a93#32, 0xa9424ff4#32,
    0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0x52800035#32,
    0xa9005693#32, 0xf9000a93#32, 0xa9424ff4#32, 0xa94157f6#32,
    0xa8c37bfd#32, 0xd65f03c0#32, 0x52800020#32, 0xaa1303e1#32,
    0x94000000#32 ]

/-- Byte representation of `stringCloneTemplateWords` (`132` B). -/
@[expose] def stringCloneTemplateBytes : List (BitVec 8) :=
  wordsToBytes stringCloneTemplateWords

/-- Standard 4-relocation table for `<String as Clone>::clone` (`+0x20` no-alloc shim,
    `+0x2c` `__rust_alloc`, `+0x40` `memcpy`, `+0x80` dead-arm `handle_error`). -/
@[expose] def stringCloneRelocsOf
    (handleErrorTarget : TargetRef := .sym rawVecHandleErrorSym false)
    (memcpyTarget : TargetRef := .sym "memcpy" false) : List RelocSite :=
  [ { offset := 0x20, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x2c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x40, kind := .call26,
      target := memcpyTarget,
      addend := 0 },
    { offset := 0x80, kind := .call26,
      target := handleErrorTarget,
      addend := 0 } ]

/-- 3-relocation table for `<String as Clone>::clone` when the dead `+0x80` error call has no
    relocation entry. -/
@[expose] def stringCloneRelocsNoErr
    (memcpyTarget : TargetRef := .sym "memcpy" false) : List RelocSite :=
  [ { offset := 0x20, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x2c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x40, kind := .call26,
      target := memcpyTarget,
      addend := 0 } ]

/-- Shape-matching predicate for a carved 132-byte `<String as Clone>::clone` atom (standard
    4-reloc form with arbitrary `handleErrorTarget` and `memcpyTarget`). -/
structure StringCloneAtomOk
    (handleErrorTarget : TargetRef := .sym rawVecHandleErrorSym false)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (cloneAtom : CodeAtom) : Prop where
  align_ok : cloneAtom.align = 4 := by rfl
  bytes_ok : cloneAtom.bytes = stringCloneTemplateBytes := by decide
  relocs_ok : cloneAtom.relocs = stringCloneRelocsOf handleErrorTarget memcpyTarget := by rfl

/-- Shape-matching predicate for a carved 132-byte `<String as Clone>::clone` atom with only the
    3 live relocations (`+0x20`, `+0x2c`, `+0x40`). -/
structure StringCloneAtomNoErrOk
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (cloneAtom : CodeAtom) : Prop where
  align_ok : cloneAtom.align = 4 := by rfl
  bytes_ok : cloneAtom.bytes = stringCloneTemplateBytes := by decide
  relocs_ok : cloneAtom.relocs = stringCloneRelocsNoErr memcpyTarget := by rfl

/-! ## 2. Pool-Polymorphic `AbiSpec` Contracts -/

/-- Raw byte-level pool-polymorphic `AbiSpec` for `<String as Clone>::clone` over `RustVecU8AtPtr`,
    writing a fresh exact-capacity clone into the 24-byte `sret` slot (`x8`) while preserving the
    source buffer at `srcPtr` (`x0`). -/
@[expose] def stringCloneBytesPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = srcPtr ∧ rb.x8 = sret ∧
      sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
      (0 < bs.length → bs.length ≤ 2 ^ 62 ∧ ops.CanAlloc b bs.length 1)⌝ ∗
    RustVecU8AtPtr ops.Block srcPtr cap ptr bs maxReq ∗
    ptsToUninit sret 24 ∗
    ops.Heap b
  post := fun _ _ =>
    RustVecU8AtPtr ops.Block srcPtr cap ptr bs maxReq ∗
    (∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block sret bs.length newPtr bs maxReq) ∗
    ops.Heap (if 0 < bs.length then ops.afterAlloc b bs.length else b)

#derive_abi_frames stringCloneBytesPoolSpec

/-- UTF-8-preserving pool-polymorphic `AbiSpec` for `<String as Clone>::clone` over
    `RustStringAtPtr`. -/
@[expose] def stringClonePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = srcPtr ∧ rb.x8 = sret ∧
      sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
      (0 < bs.length → bs.length ≤ 2 ^ 62 ∧ ops.CanAlloc b bs.length 1)⌝ ∗
    RustStringAtPtr ops.Block srcPtr cap ptr bs maxReq ∗
    ptsToUninit sret 24 ∗
    ops.Heap b
  post := fun _ _ =>
    RustStringAtPtr ops.Block srcPtr cap ptr bs maxReq ∗
    (∃ₛ newPtr : BitVec 64,
      RustStringAtPtr ops.Block sret bs.length newPtr bs maxReq) ∗
    ops.Heap (if 0 < bs.length then ops.afterAlloc b bs.length else b)

#derive_abi_frames stringClonePoolSpec

/-! ## 3. Canonical Prefix Proof & Placement Transport -/

private def stringCloneNoAllocShimSym : String := "__ruststd_str_clone_no_alloc_shim"
private def stringCloneAllocSym : String := "__ruststd_str_clone_alloc"
private def stringCloneMemcpySym : String := "__ruststd_str_clone_memcpy"
private def stringCloneHandleErrSym : String := "__ruststd_str_clone_handle_err"

private def stringCloneCanonAtomId : AtomId := ⟨"__ruststd_string_clone_tpl", 0⟩

private def stringClonePrefixWords : List (BitVec 32) :=
  stringCloneTemplateWords.take 30

private def stringClonePrefixCanonAtom : CodeAtom where
  id := stringCloneCanonAtomId
  debugName := ".text.string_clone_prefix_tpl"
  align := 4
  bytes := wordsToBytes stringClonePrefixWords
  relocs :=
    [ { offset := 0x20, kind := .call26, target := .sym stringCloneNoAllocShimSym false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .sym stringCloneAllocSym false, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym stringCloneMemcpySym false, addend := 0 } ]

private def stringCloneCanonAtom4 : CodeAtom where
  id := stringCloneCanonAtomId
  debugName := ".text.string_clone_tpl4"
  align := 4
  bytes := stringCloneTemplateBytes
  relocs :=
    [ { offset := 0x20, kind := .call26, target := .sym stringCloneNoAllocShimSym false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .sym stringCloneAllocSym false, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym stringCloneMemcpySym false, addend := 0 },
      { offset := 0x80, kind := .call26, target := .sym stringCloneHandleErrSym true, addend := 0 } ]

private def stringCloneCanonAtom3 : CodeAtom where
  id := stringCloneCanonAtomId
  debugName := ".text.string_clone_tpl3"
  align := 4
  bytes := stringCloneTemplateBytes
  relocs :=
    [ { offset := 0x20, kind := .call26, target := .sym stringCloneNoAllocShimSym false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .sym stringCloneAllocSym false, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym stringCloneMemcpySym false, addend := 0 } ]

private def stringCloneTplPlacement (pl : LinkPlacement) (actualId : AtomId)
    (memcpyTarget handleErrorTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == stringCloneCanonAtomId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == stringCloneNoAllocShimSym then
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
    else if nm == stringCloneAllocSym then
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
    else if nm == stringCloneMemcpySym then
      pl.resolveTarget memcpyTarget 0
    else if nm == stringCloneHandleErrSym then
      pl.resolveTarget handleErrorTarget 0
    else
      pl.symAddr nm
  undefWeak nm :=
    if nm == stringCloneHandleErrSym then pl.isUndefWeakTarget handleErrorTarget
    else false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem ptsTo_pair_u64_clone (addr : BitVec 64) (v0 v1 : BitVec 64) :
    ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) =
      (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) := by
  rw [ptsTo_append (by simp [leBytes64])]
  simp [ptsToU64, leBytes64]

private theorem string_clone_prefix_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (CanAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt stringClonePrefixCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded stringClonePrefixCanonAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr stringCloneNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr stringCloneAllocSym) ctx
      (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block (CanAlloc b)
        allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr stringCloneMemcpySym) ctx
      (memcpyUninitSpec .full bs)) :
    AbiCallOk onExit (pl.atomAddr stringClonePrefixCanonAtom.id) ctx
      { stackNeed := 48 + allocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = srcPtr ∧ rb.x8 = sret ∧
            sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
            (0 < bs.length → bs.length ≤ 2 ^ 62 ∧ CanAlloc b bs.length 1)⌝ ∗
          RustVecU8AtPtr Block srcPtr cap ptr bs maxReq ∗
          ptsToUninit sret 24 ∗
          Heap b
        post := fun _ _ =>
          RustVecU8AtPtr Block srcPtr cap ptr bs maxReq ∗
          (∃ₛ newPtr : BitVec 64,
            RustVecU8AtPtr Block sret bs.length newPtr bs maxReq) ∗
          Heap (if 0 < bs.length then afterAlloc b bs.length else b) } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only []
  sym_open_inv [RustVecU8AtPtr, RustVecAtPtr, RustVecBufOwn] as
    ⟨hx0, hx8, hsret_ne, hsret_al, hsret_bnd, halloc_pre,
     hsrc_ne, hsrc_al, hsrc_bnd, _, hlen_le_cap, hcap_max, hptr_ne, hptr_lt63, hcap_pos⟩
  have hlen_lt64 : bs.length < 2 ^ 64 := by
    by_cases hpos : 0 < bs.length
    · have := (halloc_pre hpos).1; omega
    · omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64]
  sym_stack_alloc 48
  stack_frame split (rb0.sp - 48#64) [16, 16, 16]
  sym_block
  sym_branch hbr
  · -- Taken (`0x5c`): `bs.length = 0`, emit dangling `(cap = 0, ptr = 1, len = 0)`
    have hlen0_bv : BitVec.ofNat 64 bs.length = 0#64 := beq_iff_eq.mp hbr
    have hlen0 : bs.length = 0 := by
      have := congrArg BitVec.toNat hlen0_bv
      rw [hlen_toNat] at this
      simpa using this
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    have hnot_pos : ¬ (0 < bs.length) := by omega
    stack_frame split sret [16, 8]
    sym_block
    stack_frame join (rb0.sp - 48#64)
    sym_stack_free
    sym_ret
    · refine Entails.trans ?_ (bupd_intro _)
      simp only [hnot_pos, ↓reduceIte]
      have hsrc_pack :
          (ptsToU64 srcPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (srcPtr + 8#64) .full ptr ∗
            ptsToU64 (srcPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            (if 0 < cap then
              ptsTo ptr .full bs ∗
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (1 * cap - bs.length) ∗
              Block ptr (1 * cap)
            else ⌜bs = []⌝)) ⊢
          RustVecU8AtPtr Block srcPtr cap ptr bs maxReq := by
        dsimp only [RustVecU8AtPtr, RustVecAtPtr, RustVecBufOwn]
        refine pure_sepConj_intro_left ⟨hsrc_ne, hsrc_al, hsrc_bnd, by omega⟩ ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_intro_left
          ⟨hlen_le_cap, hcap_max, hptr_ne, hptr_lt63, hcap_pos⟩ Entails.rfl
      have hdst_pack :
          (ptsToU64 sret .full 0#64 ∗
            ptsToU64 (sret + 8#64) .full 1#64 ∗
            ptsToU64 (sret + 16#64) .full 0#64) ⊢
          (∃ₛ newPtr : BitVec 64,
            RustVecU8AtPtr Block sret bs.length newPtr bs maxReq) := by
        refine Entails.trans ?_ (sepExists_intro _ 1#64)
        dsimp only [RustVecU8AtPtr, RustVecAtPtr, RustVecBufOwn]
        simp only [hlen0, Nat.lt_irrefl, ↓reduceIte]
        refine pure_sepConj_intro_left ⟨hsret_ne, hsret_al, hsret_bnd, trivial⟩ ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine Entails.trans (by sep_perm)
          (sepConj_mono_right _
            (pure_sepConj_intro_left
              ⟨by omega, by omega, by decide, by decide, fun h => False.elim h⟩
              (pure_intro hbs_nil)))
      have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
      rw [h1, ptsTo_pair_u64_clone]
      have h16 : ptsTo (sret + 16#64) .full (leBytes64 0#64) =
          ptsToU64 (sret + 16#64) .full 0#64 := rfl
      rw [hlen0_bv, h16]
      refine Entails.trans (by rw [← hlen0_bv]; sep_perm)
        (sepConj_mono hsrc_pack (sepConj_mono hdst_pack Entails.rfl))
  · -- Fallthrough (`0x1c`): `0 < bs.length`, allocate `bs.length` bytes and `memcpy`
    have hlen_ne0_bv : BitVec.ofNat 64 bs.length ≠ 0#64 := beq_eq_false_iff_ne.mp hbr
    have hlen_pos : 0 < bs.length := by
      cases h0 : bs.length with
      | zero => exact absurd (by simp [h0]) hlen_ne0_bv
      | succ _ => omega
    have hcap_gt0 : 0 < cap := by omega
    obtain ⟨hptr_al, hptr_va, hptr_bnd⟩ := hcap_pos hcap_gt0
    obtain ⟨hlen_le62, hcan_alloc⟩ := halloc_pre hlen_pos
    simp only [hcap_gt0, ↓reduceIte]
    have hv32 : pl.veneerAt stringClonePrefixCanonAtom.id 32 = none := hven 32
    have hv44 : pl.veneerAt stringClonePrefixCanonAtom.id 44 = none := hven 44
    have hv64 : pl.veneerAt stringClonePrefixCanonAtom.id 64 = none := hven 64
    sym_block
    sym_call hshim
    have hcan_alloc' :
        CanAlloc b (BitVec.ofNat 64 bs.length).toNat
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
      simpa [hlen_toNat] using hcan_alloc
    sym_block
    sym_call halloc
    sym_open_inv [] as ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩
    rw [hlen_toNat] at hnew_va hnew_bnd
    simp only [hlen_toNat]
    sym_branch hnull
    · exact False.elim (hnew_ne (beq_iff_eq.mp hnull))
    · have hsrc_memcpy_bnd : ptr.toNat + bs.length ≤ 2 ^ 64 := by omega
      sym_block
      sym_call hmemcpy
      sym_open_inv [] as ⟨_⟩
      stack_frame split sret [16, 8]
      sym_block
      stack_frame join (rb0.sp - 48#64)
      sym_stack_free
      sym_ret
      · refine Entails.trans ?_ (bupd_intro _)
        simp only [hlen_pos, ↓reduceIte]
        have hsrc_pack :
            (ptsToU64 srcPtr .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (srcPtr + 8#64) .full ptr ∗
              ptsToU64 (srcPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsTo ptr .full bs ∗
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (1 * cap - bs.length) ∗
              Block ptr (1 * cap)) ⊢
            RustVecU8AtPtr Block srcPtr cap ptr bs maxReq := by
          dsimp only [RustVecU8AtPtr, RustVecAtPtr, RustVecBufOwn]
          refine pure_sepConj_intro_left ⟨hsrc_ne, hsrc_al, hsrc_bnd, by omega⟩ ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
          simp only [hcap_gt0, ↓reduceIte]
          exact pure_sepConj_intro_left
            ⟨hlen_le_cap, hcap_max, hptr_ne, hptr_lt63, fun _ => hcap_pos hcap_gt0⟩ Entails.rfl
        have hdst_pack : ∀ (newPtr : BitVec 64),
            newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
            newPtr.toNat + bs.length ≤ USER_VA_LIMIT →
            newPtr.toNat + bs.length ≤ 2 ^ 64 →
            (ptsToU64 sret .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (sret + 8#64) .full newPtr ∗
              ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsTo newPtr .full bs ∗
              Block newPtr bs.length) ⊢
            (∃ₛ newPtr' : BitVec 64,
              RustVecU8AtPtr Block sret bs.length newPtr' bs maxReq) := by
          intro newPtr hne hal hva hbnd
          refine Entails.trans ?_ (sepExists_intro _ newPtr)
          dsimp only [RustVecU8AtPtr, RustVecAtPtr, RustVecBufOwn]
          simp only [hlen_pos, ↓reduceIte, Nat.one_mul, Nat.sub_self, ptsToUninit_zero]
          refine pure_sepConj_intro_left ⟨hsret_ne, hsret_al, hsret_bnd, trivial⟩ ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
          have hlt63 : newPtr.toNat < 2 ^ 63 := by unfold USER_VA_LIMIT at hva; omega
          refine pure_sepConj_intro_left
            ⟨Nat.le_refl _, by omega, hne, hlt63, fun _ => ⟨hal, hva, hbnd⟩⟩ ?_
          sep_perm
        rw [ptsTo_pair_u64_clone]
        have h16 : ptsTo (sret + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) =
            ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) := rfl
        rw [h16]
        refine Entails.trans (by sep_perm)
          (sepConj_mono hsrc_pack
            (sepConj_mono (hdst_pack _ hnew_ne hnew_al hnew_va hnew_bnd) Entails.rfl))

private theorem string_clone_canon4_to_prefix (pl : LinkPlacement) :
    CodeAtomLoaded stringCloneCanonAtom4 pl ⊢
      CodeAtomLoaded stringClonePrefixCanonAtom pl := by
  have hrange : CodeAtomLoaded stringCloneCanonAtom4 pl ⊢
      CodeAtomRangeLoaded stringClonePrefixCanonAtom pl 0 0x78 :=
    CodeAtomLoaded.sliceRange_noReloc (h1 := by decide) (h2 := by decide)
      (hle := by decide) (hlen := by decide +kernel) (hvalid := by decide +kernel)
  exact hrange.trans
    (CodeAtomRangeLoaded.zero_to_full (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem string_clone_canon3_to_prefix (pl : LinkPlacement) :
    CodeAtomLoaded stringCloneCanonAtom3 pl ⊢
      CodeAtomLoaded stringClonePrefixCanonAtom pl := by
  have hrange : CodeAtomLoaded stringCloneCanonAtom3 pl ⊢
      CodeAtomRangeLoaded stringClonePrefixCanonAtom pl 0 0x78 :=
    CodeAtomLoaded.sliceRange_noReloc (h1 := by decide) (h2 := by decide)
      (hle := by decide) (hlen := by decide +kernel) (hvalid := by decide +kernel)
  exact hrange.trans
    (CodeAtomRangeLoaded.zero_to_full (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem string_clone_4reloc_loaded_eq (pl : LinkPlacement) (cloneAtom : CodeAtom)
    (handleErrorTarget memcpyTarget : TargetRef)
    (hok : StringCloneAtomOk handleErrorTarget memcpyTarget cloneAtom)
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none) :
    CodeAtomLoaded cloneAtom pl =
      CodeAtomLoaded stringCloneCanonAtom4
        (stringCloneTplPlacement pl cloneAtom.id memcpyTarget handleErrorTarget) := by
  refine codeAtomLoaded_branch26_map_eq cloneAtom stringCloneCanonAtom4 pl
    (stringCloneTplPlacement pl cloneAtom.id memcpyTarget handleErrorTarget)
    (fun r =>
      if r.offset == 0x20 then { r with target := .sym stringCloneNoAllocShimSym false }
      else if r.offset == 0x2c then { r with target := .sym stringCloneAllocSym false }
      else if r.offset == 0x40 then { r with target := .sym stringCloneMemcpySym false }
      else { r with target := .sym stringCloneHandleErrSym true })
    hok.align_ok hok.bytes_ok ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [stringCloneTplPlacement, stringCloneCanonAtom4]
  · simp [hok.relocs_ok, stringCloneRelocsOf, stringCloneCanonAtom4]
  · intro r hr
    simp only [hok.relocs_ok, stringCloneRelocsOf, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Or.inl rfl
  · intro r hr
    simp only [hok.relocs_ok, stringCloneRelocsOf, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩ <;>
        simp [stringCloneTplPlacement, LinkPlacement.resolveTarget, LinkPlacement.isUndefWeakTarget,
          stringCloneNoAllocShimSym, stringCloneAllocSym, stringCloneMemcpySym,
          stringCloneHandleErrSym]
    · refine ⟨rfl, rfl, ?_, ?_⟩ <;>
        simp [stringCloneTplPlacement, LinkPlacement.resolveTarget, LinkPlacement.isUndefWeakTarget,
          stringCloneNoAllocShimSym, stringCloneAllocSym, stringCloneMemcpySym,
          stringCloneHandleErrSym]
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [stringCloneTplPlacement, LinkPlacement.resolveTarget,
          stringCloneNoAllocShimSym, stringCloneAllocSym, stringCloneMemcpySym]
      · exact hmemcpy_ndef
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [stringCloneTplPlacement, LinkPlacement.resolveTarget,
          stringCloneNoAllocShimSym, stringCloneAllocSym, stringCloneMemcpySym,
          stringCloneHandleErrSym]
      · simp [stringCloneTplPlacement, LinkPlacement.isUndefWeakTarget]

private theorem string_clone_3reloc_loaded_eq (pl : LinkPlacement) (cloneAtom : CodeAtom)
    (memcpyTarget : TargetRef)
    (hok : StringCloneAtomNoErrOk memcpyTarget cloneAtom)
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none) :
    CodeAtomLoaded cloneAtom pl =
      CodeAtomLoaded stringCloneCanonAtom3
        (stringCloneTplPlacement pl cloneAtom.id memcpyTarget (.sym rawVecHandleErrorSym false)) := by
  refine codeAtomLoaded_branch26_map_eq cloneAtom stringCloneCanonAtom3 pl
    (stringCloneTplPlacement pl cloneAtom.id memcpyTarget (.sym rawVecHandleErrorSym false))
    (fun r =>
      if r.offset == 0x20 then { r with target := .sym stringCloneNoAllocShimSym false }
      else if r.offset == 0x2c then { r with target := .sym stringCloneAllocSym false }
      else { r with target := .sym stringCloneMemcpySym false })
    hok.align_ok hok.bytes_ok ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [stringCloneTplPlacement, stringCloneCanonAtom3]
  · simp [hok.relocs_ok, stringCloneRelocsNoErr, stringCloneCanonAtom3]
  · intro r hr
    simp only [hok.relocs_ok, stringCloneRelocsNoErr, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Or.inl rfl
  · intro r hr
    simp only [hok.relocs_ok, stringCloneRelocsNoErr, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩ <;>
        simp [stringCloneTplPlacement, LinkPlacement.resolveTarget, LinkPlacement.isUndefWeakTarget,
          stringCloneNoAllocShimSym, stringCloneAllocSym, stringCloneMemcpySym]
    · refine ⟨rfl, rfl, ?_, ?_⟩ <;>
        simp [stringCloneTplPlacement, LinkPlacement.resolveTarget, LinkPlacement.isUndefWeakTarget,
          stringCloneNoAllocShimSym, stringCloneAllocSym, stringCloneMemcpySym]
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [stringCloneTplPlacement, LinkPlacement.resolveTarget,
          stringCloneNoAllocShimSym, stringCloneAllocSym, stringCloneMemcpySym]
      · exact hmemcpy_ndef

/-! ## 4. Public Verification Theorems -/

/-- Pool-polymorphic verification of ANY carved 132-byte `<String as Clone>::clone` atom
    (4-reloc standard form) against `stringCloneBytesPoolSpec` (`RustVecU8AtPtr`). -/
theorem string_clone_bytes_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl)
    (cloneAtom : CodeAtom)
    (handleErrorTarget : TargetRef := .sym rawVecHandleErrorSym false)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : StringCloneAtomOk handleErrorTarget memcpyTarget cloneAtom)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded cloneAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
      (memcpyUninitSpec .full bs))
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr cloneAtom.id) ctx
      (stringCloneBytesPoolSpec ops srcPtr sret cap ptr bs b maxReq) := by
  let pl' := stringCloneTplPlacement pl cloneAtom.id memcpyTarget handleErrorTarget
  have hcode4 : ctx ⊢ CodeAtomLoaded stringCloneCanonAtom4 pl' :=
    (string_clone_4reloc_loaded_eq pl cloneAtom handleErrorTarget memcpyTarget hok
      hmemcpy_ndef hven) ▸ hcode
  have hcode' : ctx ⊢ CodeAtomLoaded stringClonePrefixCanonAtom pl' :=
    hcode4.trans (string_clone_canon4_to_prefix pl')
  have hshim' : AbiCallOk onExit (pl'.symAddr stringCloneNoAllocShimSym) ctx rustNoAllocShimSpec := by
    have hsym : pl'.symAddr stringCloneNoAllocShimSym =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
      simp [pl', stringCloneTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok
  have halloc' : AbiCallOk onExit (pl'.symAddr stringCloneAllocSym) ctx
      (rustAllocPoolSpec (ops.Heap b) (fun req => ops.Heap (ops.afterAlloc b req)) ops.Block
        (ops.CanAlloc b) ops.allocStackNeed) := by
    have hsym : pl'.symAddr stringCloneAllocSym =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
      simp [pl', stringCloneTplPlacement, stringCloneNoAllocShimSym, stringCloneAllocSym]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b)
  have hmemcpy' : AbiCallOk onExit (pl'.symAddr stringCloneMemcpySym) ctx
      (memcpyUninitSpec .full bs) := by
    have hsym : pl'.symAddr stringCloneMemcpySym = pl.resolveTarget memcpyTarget 0 := by
      simp [pl', stringCloneTplPlacement, stringCloneNoAllocShimSym, stringCloneAllocSym,
        stringCloneMemcpySym]
    rw [hsym]
    exact hmemcpy
  have haddr : pl'.atomAddr stringClonePrefixCanonAtom.id = pl.atomAddr cloneAtom.id := by
    simp [pl', stringCloneTplPlacement, stringClonePrefixCanonAtom]
  rw [← haddr]
  exact string_clone_prefix_canon_ok ops.Heap ops.Block ops.allocStackNeed ops.CanAlloc
    ops.afterAlloc srcPtr sret cap ptr bs b maxReq (fun _ => rfl) hcode' hshim' halloc' hmemcpy'

/-- Lift any `stringCloneBytesPoolSpec` verification to `stringClonePoolSpec` (`RustStringAtPtr`)
    by framing `Pure.ValidUtf8 bs`. -/
theorem string_clone_of_bytes_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64}
    (ops : AllocOnlyPoolOps B onExit pl)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : AbiCallOk onExit entry ctx
      (stringCloneBytesPoolSpec ops srcPtr sret cap ptr bs b maxReq)) :
    AbiCallOk onExit entry ctx
      (stringClonePoolSpec ops srcPtr sret cap ptr bs b maxReq) := by
  have hf := hbase.frame ⌜Pure.ValidUtf8 bs⌝
  refine AbiCallOk.conseq
    (spec := (stringCloneBytesPoolSpec ops srcPtr sret cap ptr bs b maxReq).frame ⌜Pure.ValidUtf8 bs⌝)
    (by dsimp [AbiSpec.frame, stringCloneBytesPoolSpec, stringClonePoolSpec]; omega)
    (fun rb => ?_) (fun _ _ => ?_) hf
  · dsimp only [stringClonePoolSpec, stringCloneBytesPoolSpec, AbiSpec.frame, RustStringAtPtr]
    sep_perm
  · dsimp only [stringClonePoolSpec, stringCloneBytesPoolSpec, AbiSpec.frame, RustStringAtPtr]
    refine pure_sepConj_elim_right fun hutf8 => ?_
    refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono (pure_sepConj_intro_left hutf8 Entails.rfl) ?_
    refine sepConj_mono ?_ Entails.rfl
    refine sepExists_elim fun newPtr => ?_
    exact Entails.trans (pure_sepConj_intro_left hutf8 Entails.rfl)
      (sepExists_intro (fun p => ⌜Pure.ValidUtf8 bs⌝ ∗ RustVecU8AtPtr ops.Block sret bs.length p bs maxReq) newPtr)

/-- Pool-polymorphic verification of ANY carved 132-byte `<String as Clone>::clone` atom
    (4-reloc standard form) against `stringClonePoolSpec` (`RustStringAtPtr`). -/
theorem string_clone_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl)
    (cloneAtom : CodeAtom)
    (handleErrorTarget : TargetRef := .sym rawVecHandleErrorSym false)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : StringCloneAtomOk handleErrorTarget memcpyTarget cloneAtom)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded cloneAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
      (memcpyUninitSpec .full bs))
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr cloneAtom.id) ctx
      (stringClonePoolSpec ops srcPtr sret cap ptr bs b maxReq) :=
  string_clone_of_bytes_ok ops srcPtr sret cap ptr bs b maxReq
    (string_clone_bytes_atom_ok ops cloneAtom handleErrorTarget memcpyTarget hok hven
      srcPtr sret cap ptr bs b maxReq hops_ctx hcode hmemcpy hmemcpy_ndef)

/-- Pool-polymorphic verification of a 3-reloc `<String as Clone>::clone` atom (without the dead
    `+0x80` error relocation) against `stringCloneBytesPoolSpec` (`RustVecU8AtPtr`). -/
theorem string_clone_noerr_bytes_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl)
    (cloneAtom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : StringCloneAtomNoErrOk memcpyTarget cloneAtom)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded cloneAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
      (memcpyUninitSpec .full bs))
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr cloneAtom.id) ctx
      (stringCloneBytesPoolSpec ops srcPtr sret cap ptr bs b maxReq) := by
  let pl' := stringCloneTplPlacement pl cloneAtom.id memcpyTarget (.sym rawVecHandleErrorSym false)
  have hcode3 : ctx ⊢ CodeAtomLoaded stringCloneCanonAtom3 pl' :=
    (string_clone_3reloc_loaded_eq pl cloneAtom memcpyTarget hok hmemcpy_ndef hven) ▸ hcode
  have hcode' : ctx ⊢ CodeAtomLoaded stringClonePrefixCanonAtom pl' :=
    hcode3.trans (string_clone_canon3_to_prefix pl')
  have hshim' : AbiCallOk onExit (pl'.symAddr stringCloneNoAllocShimSym) ctx rustNoAllocShimSpec := by
    have hsym : pl'.symAddr stringCloneNoAllocShimSym =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
      simp [pl', stringCloneTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok
  have halloc' : AbiCallOk onExit (pl'.symAddr stringCloneAllocSym) ctx
      (rustAllocPoolSpec (ops.Heap b) (fun req => ops.Heap (ops.afterAlloc b req)) ops.Block
        (ops.CanAlloc b) ops.allocStackNeed) := by
    have hsym : pl'.symAddr stringCloneAllocSym =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
      simp [pl', stringCloneTplPlacement, stringCloneNoAllocShimSym, stringCloneAllocSym]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b)
  have hmemcpy' : AbiCallOk onExit (pl'.symAddr stringCloneMemcpySym) ctx
      (memcpyUninitSpec .full bs) := by
    have hsym : pl'.symAddr stringCloneMemcpySym = pl.resolveTarget memcpyTarget 0 := by
      simp [pl', stringCloneTplPlacement, stringCloneNoAllocShimSym, stringCloneAllocSym,
        stringCloneMemcpySym]
    rw [hsym]
    exact hmemcpy
  have haddr : pl'.atomAddr stringClonePrefixCanonAtom.id = pl.atomAddr cloneAtom.id := by
    simp [pl', stringCloneTplPlacement, stringClonePrefixCanonAtom]
  rw [← haddr]
  exact string_clone_prefix_canon_ok ops.Heap ops.Block ops.allocStackNeed ops.CanAlloc
    ops.afterAlloc srcPtr sret cap ptr bs b maxReq (fun _ => rfl) hcode' hshim' halloc' hmemcpy'

/-- Pool-polymorphic verification of a 3-reloc `<String as Clone>::clone` atom against
    `stringClonePoolSpec` (`RustStringAtPtr`). -/
theorem string_clone_noerr_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl)
    (cloneAtom : CodeAtom)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : StringCloneAtomNoErrOk memcpyTarget cloneAtom)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none)
    (srcPtr sret : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded cloneAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
      (memcpyUninitSpec .full bs))
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr cloneAtom.id) ctx
      (stringClonePoolSpec ops srcPtr sret cap ptr bs b maxReq) :=
  string_clone_of_bytes_ok ops srcPtr sret cap ptr bs b maxReq
    (string_clone_noerr_bytes_atom_ok ops cloneAtom memcpyTarget hok hven
      srcPtr sret cap ptr bs b maxReq hops_ctx hcode hmemcpy hmemcpy_ndef)

end VerifiedLibraries.RustStd

end
