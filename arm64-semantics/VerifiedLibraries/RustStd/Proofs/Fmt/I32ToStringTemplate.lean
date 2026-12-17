/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtDecimalU32
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates

/-!
# Byte-Matched Template for `<i32 as alloc::string::SpecToString>::spec_to_string` (`280 B`)

Placement-generic `AtomSep` byte-matched template for the crate-monomorphized
`<i32 as alloc::string::SpecToString>::spec_to_string` (`280 B`, 70 AArch64 words, 8 `.call26`
relocations), covering both non-negative (`cap = 10`) and negative (`cap = 11`, leading `'-'`)
signed 32-bit integers, handling allocator OOM (`NULL` → `handle_error` diverging) cleanly, and
delegating digit formatting to `u32::__fmt` (`fmtDecimalU32Spec`) and byte copying to `memcpy`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.RustStd.Pure

public section

/-- Decimal ASCII representation of a signed 32-bit integer (including `i32::MIN`). -/
@[expose] def formatI32Dec (v : BitVec 32) : List (BitVec 8) :=
  if v.msb then 0x2d#8 :: formatDecimalNat (-v).toNat else formatDecimalNat v.toNat

/-- Initial heap buffer capacity allocated by `<i32 as SpecToString>::spec_to_string`:
    11 bytes for negative values (sign + up to 10 digits) and 10 bytes for non-negative values. -/
@[expose] def i32ToStringCap (v : BitVec 32) : Nat :=
  if v.msb then 11 else 10

/-- AAPCS64 sret contract for `<i32 as alloc::string::SpecToString>::spec_to_string(self)` writing
    the resulting `String` header `(cap, ptr, len)` into `[sretPtr, sretPtr + 24)`. -/
@[expose] def i32ToStringSpec (subStack : Nat) (valPtr sretPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preHeap : SepProp) (postHeap : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 112 + subStack
  pre rb :=
    ⌜rb.x0 = valPtr ∧ rb.x8 = sretPtr⌝ ∗
    ptsToU32 valPtr vdq v ∗
    ptsToUninit sretPtr 24 ∗
    preHeap
  post _ _ :=
    ∃ₛ (bufPtr : BitVec 64),
      let out := formatI32Dec v
      let cap := i32ToStringCap v
      ptsToU32 valPtr vdq v ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 out.length) ∗
      ptsTo bufPtr .full out ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 out.length) (cap - out.length) ∗
      postHeap bufPtr

#derive_abi_frames i32ToStringSpec

/-- Canonical 70-word AArch64 machine code for `<i32 as SpecToString>::spec_to_string` (`280` B),
    with zeroed imm26 fields at the 8 `.call26` relocation sites. -/
@[expose] def i32ToStringTemplateWords : List (BitVec 32) :=
  [ 0xd101c3ff#32, 0xa9037bfd#32, 0xf90023f7#32, 0xa90557f6#32, 0xa9064ff4#32, 0x9100c3fd#32,
    0xb9400016#32, 0xaa0803f3#32, 0x94000000#32, 0x37f80176#32, 0x52800140#32, 0x52800021#32,
    0x94000000#32, 0xb4000660#32, 0x52800157#32, 0xaa0003f5#32, 0xaa1f03f4#32, 0xa90183f7#32,
    0xf90017ff#32, 0x1400000d#32, 0x52800160#32, 0x52800021#32, 0x94000000#32, 0xb4000580#32,
    0xaa0003f5#32, 0x52800177#32, 0x528005a8#32, 0x52800034#32, 0x4b1603f6#32, 0xa90183f7#32,
    0x39000008#32, 0xf90017f4#32, 0x91003be1#32, 0x2a1603e0#32, 0x52800142#32, 0x94000000#32,
    0xcb1402e8#32, 0xaa0103f6#32, 0xaa0003f7#32, 0xeb08003f#32, 0x54000208#32, 0xb40000b6#32,
    0x8b1402a0#32, 0xaa1703e1#32, 0xaa1603e2#32, 0x94000000#32, 0x3cc183e0#32, 0x8b160288#32,
    0x3d800260#32, 0xf9000a68#32, 0xa9464ff4#32, 0xf94023f7#32, 0xa94557f6#32, 0xa9437bfd#32,
    0x9101c3ff#32, 0xd65f03c0#32, 0x910063e0#32, 0xaa1403e1#32, 0xaa1603e2#32, 0x52800023#32,
    0x52800024#32, 0x94000000#32, 0xa94253f5#32, 0x17ffffeb#32, 0x52800020#32, 0x52800141#32,
    0x94000000#32, 0x52800020#32, 0x52800161#32, 0x94000000#32 ]

/-- Little-endian byte representation of `i32ToStringTemplateWords`. -/
@[expose] def i32ToStringTemplateBytes : List (BitVec 8) :=
  wordsToBytes i32ToStringTemplateWords

/-- Shape-matching predicate for any carved 280-byte `<i32 as SpecToString>::spec_to_string` atom. -/
structure I32ToStringAtomOk
    (noAllocTarget allocTarget fmtU32Target memcpyTarget doReserveTarget handleErrorTarget : TargetRef)
    (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = i32ToStringTemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x20, kind := .call26, target := noAllocTarget, addend := 0 },
      { offset := 0x30, kind := .call26, target := allocTarget, addend := 0 },
      { offset := 0x58, kind := .call26, target := allocTarget, addend := 0 },
      { offset := 0x8c, kind := .call26, target := fmtU32Target, addend := 0 },
      { offset := 0xb4, kind := .call26, target := memcpyTarget, addend := 0 },
      { offset := 0xf4, kind := .call26, target := doReserveTarget, addend := 0 },
      { offset := 0x108, kind := .call26, target := handleErrorTarget, addend := 0 },
      { offset := 0x114, kind := .call26, target := handleErrorTarget, addend := 0 } ] := by rfl

end

/-! ## Private Canonical Template Atom, Placement Transport, & Core Proof -/

private def i32TplNoAllocSym : String := "__ruststd_i32_to_string_no_alloc"
private def i32TplAllocSym : String := "__ruststd_i32_to_string_alloc"
private def i32TplFmtU32Sym : String := "__ruststd_i32_to_string_fmt_u32"
private def i32TplMemcpySym : String := "__ruststd_i32_to_string_memcpy"
private def i32TplDoReserveSym : String := "__ruststd_i32_to_string_do_reserve"
private def i32TplHandleErrorSym : String := "__ruststd_i32_to_string_handle_error"

private def i32ToStringTplAtomId : AtomId := ⟨"__ruststd_i32_to_string_tpl", 0⟩

private def i32ToStringCanonAtom : CodeAtom where
  id := i32ToStringTplAtomId
  debugName := ".text.i32_to_string_template"
  align := 4
  bytes := i32ToStringTemplateBytes
  relocs :=
    [ { offset := 0x20, kind := .call26, target := .sym i32TplNoAllocSym false, addend := 0 },
      { offset := 0x30, kind := .call26, target := .sym i32TplAllocSym false, addend := 0 },
      { offset := 0x58, kind := .call26, target := .sym i32TplAllocSym false, addend := 0 },
      { offset := 0x8c, kind := .call26, target := .sym i32TplFmtU32Sym false, addend := 0 },
      { offset := 0xb4, kind := .call26, target := .sym i32TplMemcpySym false, addend := 0 },
      { offset := 0xf4, kind := .call26, target := .sym i32TplDoReserveSym true, addend := 0 },
      { offset := 0x108, kind := .call26, target := .sym i32TplHandleErrorSym false, addend := 0 },
      { offset := 0x114, kind := .call26, target := .sym i32TplHandleErrorSym false, addend := 0 } ]

private def i32ToStringTplPlacement (pl : LinkPlacement) (actualId : AtomId)
    (noAllocTarget allocTarget fmtU32Target memcpyTarget doReserveTarget handleErrorTarget : TargetRef) :
    LinkPlacement where
  atomAddr id := if id == i32ToStringTplAtomId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == i32TplNoAllocSym then pl.resolveTarget noAllocTarget 0
    else if nm == i32TplAllocSym then pl.resolveTarget allocTarget 0
    else if nm == i32TplFmtU32Sym then pl.resolveTarget fmtU32Target 0
    else if nm == i32TplMemcpySym then pl.resolveTarget memcpyTarget 0
    else if nm == i32TplDoReserveSym then pl.resolveTarget doReserveTarget 0
    else if nm == i32TplHandleErrorSym then pl.resolveTarget handleErrorTarget 0
    else pl.symAddr nm
  undefWeak nm :=
    if nm == i32TplDoReserveSym then pl.isUndefWeakTarget doReserveTarget else false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private def i32ToStringRelocMap (r : RelocSite) : RelocSite :=
  if r.offset == 0x20 then { r with target := .sym i32TplNoAllocSym false }
  else if r.offset == 0x30 then { r with target := .sym i32TplAllocSym false }
  else if r.offset == 0x58 then { r with target := .sym i32TplAllocSym false }
  else if r.offset == 0x8c then { r with target := .sym i32TplFmtU32Sym false }
  else if r.offset == 0xb4 then { r with target := .sym i32TplMemcpySym false }
  else if r.offset == 0xf4 then { r with target := .sym i32TplDoReserveSym true }
  else { r with target := .sym i32TplHandleErrorSym false }

private theorem i32_to_string_branch26_loaded_eq (pl : LinkPlacement) (atom : CodeAtom)
    (noAllocTarget allocTarget fmtU32Target memcpyTarget doReserveTarget handleErrorTarget : TargetRef)
    (hok : I32ToStringAtomOk noAllocTarget allocTarget fmtU32Target memcpyTarget
      doReserveTarget handleErrorTarget atom)
    (hndef_noalloc : pl.isUndefWeakTarget noAllocTarget = false)
    (hndef_alloc : pl.isUndefWeakTarget allocTarget = false)
    (hndef_fmt32 : pl.isUndefWeakTarget fmtU32Target = false)
    (hndef_memcpy : pl.isUndefWeakTarget memcpyTarget = false)
    (hndef_handle : pl.isUndefWeakTarget handleErrorTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded i32ToStringCanonAtom
        (i32ToStringTplPlacement pl atom.id noAllocTarget allocTarget fmtU32Target
          memcpyTarget doReserveTarget handleErrorTarget) := by
  refine codeAtomLoaded_branch26_map_eq atom i32ToStringCanonAtom pl
    (i32ToStringTplPlacement pl atom.id noAllocTarget allocTarget fmtU32Target
      memcpyTarget doReserveTarget handleErrorTarget)
    i32ToStringRelocMap
    hok.align_ok hok.bytes_ok ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [i32ToStringTplPlacement, i32ToStringCanonAtom]
  · simp [hok.relocs_ok, i32ToStringCanonAtom, i32ToStringRelocMap]
  · intro r hr
    simp only [hok.relocs_ok, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl
  · intro r hr
    simp only [hok.relocs_ok, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨rfl, rfl, ?_, hndef_noalloc⟩
      simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
        i32TplNoAllocSym]
    · refine ⟨rfl, rfl, ?_, hndef_alloc⟩
      simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
        i32TplNoAllocSym, i32TplAllocSym]
    · refine ⟨rfl, rfl, ?_, hndef_alloc⟩
      simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
        i32TplNoAllocSym, i32TplAllocSym]
    · refine ⟨rfl, rfl, ?_, hndef_fmt32⟩
      simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
        i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym]
    · refine ⟨rfl, rfl, ?_, hndef_memcpy⟩
      simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
        i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym, i32TplMemcpySym]
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
          i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym, i32TplMemcpySym, i32TplDoReserveSym]
      · simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.isUndefWeakTarget,
          i32TplDoReserveSym]
    · refine ⟨rfl, rfl, ?_, hndef_handle⟩
      simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
        i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym, i32TplMemcpySym,
        i32TplDoReserveSym, i32TplHandleErrorSym]
    · refine ⟨rfl, rfl, ?_, hndef_handle⟩
      simp [i32ToStringRelocMap, i32ToStringTplPlacement, LinkPlacement.resolveTarget,
        i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym, i32TplMemcpySym,
        i32TplDoReserveSym, i32TplHandleErrorSym]

private theorem readSlice_pair_lo (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice_pair_hi (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]

private theorem uninit_of_ptsTo_i32 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hp
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem leBytes128_u64_pair (a b : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  simp only [leBytes128, leBytes64, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right, List.cons_append, List.nil_append]

private theorem formatDecimalNat_u32_len (u : BitVec 32) :
    1 ≤ (formatDecimalNat u.toNat).length ∧ (formatDecimalNat u.toNat).length ≤ 10 := by
  refine ⟨formatDecimalNat_length_pos u.toNat, ?_⟩
  exact formatDecimalNat_length_le_pow 10 u.toNat (by omega) (by have := u.isLt; omega)

set_option maxHeartbeats 600000 in
private theorem i32_to_string_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (subStack : Nat) (valPtr sretPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preHeap : SepProp) (postHeap : BitVec 64 → SepProp) (oomHeap : SepProp)
    (hven : ∀ off, pl.veneerAt i32ToStringCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded i32ToStringCanonAtom pl)
    (hnoalloc : AbiCallOk onExit (pl.symAddr i32TplNoAllocSym) ctx
      { stackNeed := subStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.symAddr i32TplAllocSym) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (i32ToStringCap v) ∧ rb.x1 = 1#64⌝ ∗ preHeap
        post := fun _ rb' =>
          (⌜rb'.x0 = 0#64⌝ ∗ oomHeap) ∨ₛ
          (⌜rb'.x0 ≠ 0#64⌝ ∗ ptsToUninit rb'.x0 (i32ToStringCap v) ∗ postHeap rb'.x0) })
    (hhandle : AbiCallOk onExit (pl.symAddr i32TplHandleErrorSym) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = 1#64 ∧ rb.x1 = BitVec.ofNat 64 (i32ToStringCap v)⌝ ∗ oomHeap
        post := fun _ _ => ⌜False⌝ })
    (hfmt32 : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr i32TplFmtU32Sym) ctx
        (fmtDecimalU32Spec (if v.msb then -v else v) bufPtr 10#64))
    (hmemcpy : ∀ (dstPtr srcPtr : BitVec 64) (bs : List (BitVec 8)),
      bs.length = (formatDecimalNat (if v.msb then -v else v).toNat).length →
      AbiCallOk onExit (pl.symAddr i32TplMemcpySym) ctx
        { stackNeed := subStack
          pre := fun rb => ⌜rb.x0 = dstPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
            ptsToUninit dstPtr bs.length ∗ ptsTo srcPtr .full bs
          post := fun _ rb' => ⌜rb'.x0 = dstPtr⌝ ∗ ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs }) :
    AbiCallOk onExit (pl.atomAddr i32ToStringCanonAtom.id) ctx
      (i32ToStringSpec subStack valPtr sretPtr vdq v preHeap postHeap) := by
  have hven20 : pl.veneerAt i32ToStringCanonAtom.id 0x20 = none := hven 0x20
  have hven30 : pl.veneerAt i32ToStringCanonAtom.id 0x30 = none := hven 0x30
  have hven58 : pl.veneerAt i32ToStringCanonAtom.id 0x58 = none := hven 0x58
  have hven8c : pl.veneerAt i32ToStringCanonAtom.id 0x8c = none := hven 0x8c
  have hvenb4 : pl.veneerAt i32ToStringCanonAtom.id 0xb4 = none := hven 0xb4
  have hven108 : pl.veneerAt i32ToStringCanonAtom.id 0x108 = none := hven 0x108
  have hven114 : pl.veneerAt i32ToStringCanonAtom.id 0x114 = none := hven 0x114
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [i32ToStringSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = valPtr ∧ rb0.x8 = sretPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + subStack) ∗
        ptsToU32 valPtr vdq v ∗ ptsToUninit sretPtr 24 ∗ preHeap))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx8⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 112
  -- Split the 48-byte local region `[sp, sp+48)` into `[0..14)`, `[14..24)` (fmt buf), `[24..40)` (cap+ptr), `[40..48)` (len)
  have hsp_split : ptsToUninit (rb0.sp - 112#64) 48 =
      ptsToUninit (rb0.sp - 112#64) 14 ∗
      ptsToUninit (rb0.sp - 112#64 + 14#64) 10 ∗
      ptsToUninit (rb0.sp - 112#64 + 24#64) 16 ∗
      ptsToUninit (rb0.sp - 112#64 + 40#64) 8 := by
    have h1 := ptsToUninit_split (rb0.sp - 112#64) 14 34 (by omega)
    have h2 := ptsToUninit_split (rb0.sp - 112#64 + 14#64) 10 24 (by omega)
    have h3 := ptsToUninit_split (rb0.sp - 112#64 + 24#64) 16 8 (by omega)
    have ha2 : rb0.sp - 112#64 + 14#64 + 10#64 = rb0.sp - 112#64 + 24#64 := by bv_omega
    have ha3 : rb0.sp - 112#64 + 24#64 + 16#64 = rb0.sp - 112#64 + 40#64 := by bv_omega
    rw [ha2] at h2; rw [ha3] at h3; rw [h1, h2, h3]
  have hsret_split : ptsToUninit sretPtr 24 =
      ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 :=
    ptsToUninit_split sretPtr 16 8 (by omega)
  sym_steps
  sym_call (hnoalloc)
  have hcs_noalloc := hcs
  -- Shared continuation from `+0x8c` once `(cap, bufPtr, prefixLen)` is allocated & stored at `[sp+0x18..0x30)`
  let absV : BitVec 32 := if v.msb then -v else v
  let ds : List (BitVec 8) := formatDecimalNat absV.toNat
  have ⟨hds_pos, hds_le10⟩ := formatDecimalNat_u32_len absV
  have hds_pos' : 1 ≤ ds.length := hds_pos
  have hds_le10' : ds.length ≤ 10 := hds_le10
  have hcont_80 : ∀ (rb_m : MachineRegs) (bufPtr : BitVec 64) (pfx : List (BitVec 8)),
      rb_m.sp = rb0.sp - 112#64 →
      rb_m.x0.truncate 32 = absV →
      rb_m.x1 = rb0.sp - 112#64 + 14#64 →
      rb_m.x2 = 10#64 →
      rb_m.x19 = sretPtr →
      rb_m.x20 = BitVec.ofNat 64 pfx.length →
      rb_m.x21 = bufPtr →
      rb_m.x23 = BitVec.ofNat 64 (i32ToStringCap v) →
      pfx = (if v.msb then [0x2d#8] else []) →
      CalleeSavedPreservedFor .sysv
        { rb0 with x19 := rb_m.x19, x20 := rb_m.x20, x21 := rb_m.x21, x22 := rb_m.x22,
                   x23 := rb_m.x23, x29 := rb_m.x29, x30 := rb_m.x30, sp := rb_m.sp } rb_m →
      Reaches onExit (pl.atomAddr i32ToStringCanonAtom.id + 0x8c#64)
        (ctx ∗ regsOwn rb_m ∗
          StackBelow (rb0.sp - 112#64) (112 + subStack - 112) ∗
          ptsTo (rb0.sp - 112#64 + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 112#64 + 64#64) .full (leBytes64 rb0.x23) ∗
          ptsToUninit (rb0.sp - 112#64 + 64#64 + 8#64) 8 ∗
          ptsTo (rb0.sp - 112#64 + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (rb0.sp - 112#64 + 64#64 + 8#64 + 24#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsToUninit (rb0.sp - 112#64) 14 ∗
          ptsToUninit (rb0.sp - 112#64 + 14#64) 10 ∗
          ptsTo (rb0.sp - 112#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (i32ToStringCap v)) ++ leBytes64 bufPtr) ∗
          ptsTo (rb0.sp - 112#64 + 40#64) .full (leBytes64 (BitVec.ofNat 64 pfx.length)) ∗
          ptsToU32 rb0.x0 vdq v ∗
          ptsToUninit sretPtr 24 ∗
          ptsTo bufPtr .full pfx ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 pfx.length) 10 ∗
          postHeap bufPtr)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (112 + subStack) ∗
            ∃ₛ (bufPtr' : BitVec 64),
              let out := formatI32Dec v
              let cap := i32ToStringCap v
              ptsToU32 rb0.x0 vdq v ∗
              ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (sretPtr + 8#64) .full bufPtr' ∗
              ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 out.length) ∗
              ptsTo bufPtr' .full out ∗
              ptsToUninit (bufPtr' + BitVec.ofNat 64 out.length) (cap - out.length) ∗
              postHeap bufPtr') := by
    intro rb_m bufPtr pfx hsp_m hx0_m hx1_m hx2_m hx19_m hx20_m hx21_m hx23_m hpfx hcs_pre
    have hpfx_len : pfx.length + 10 = i32ToStringCap v := by
      rw [hpfx]; cases hmsb : v.msb <;> simp [i32ToStringCap, hmsb]
    have hout_eq : pfx ++ ds = formatI32Dec v := by
      rw [hpfx]; cases hmsb : v.msb <;> simp [formatI32Dec, ds, absV, hmsb]
    have hsp_m_align : rb_m.sp.toNat % 16 = 0 := by rw [hsp_m]; bv_omega
    have hfmt_spec := hfmt32 (rb0.sp - 112#64 + 14#64)
    dsimp only [fmtDecimalU32Spec] at hfmt_spec
    sym_call (hfmt_spec)
    have hcs_fmt := hcs
    -- Back from `u32::__fmt`: `x0 = srcPtr`, `x1 = ds.length`
    refine Reaches.mono_pre
      (P' := ⌜rb_ret.x0 = (rb0.sp - 112#64 + 14#64) + (10#64 - BitVec.ofNat 64 ds.length) ∧
              rb_ret.x1 = BitVec.ofNat 64 ds.length⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hsrc, hlen_ret⟩ => ?_)
    sym_steps
    have hcap_rem : BitVec.ofNat 64 (i32ToStringCap v) - BitVec.ofNat 64 pfx.length = 10#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    sym_branch hgrow
    · exfalso
      rw [hlen_ret, hx23_m, hx20_m, hcap_rem] at hgrow
      have h : (10#64 : BitVec 64).toNat < (BitVec.ofNat 64 ds.length).toNat := by
        simpa [BitVec.lt_def] using hgrow
      simp only [BitVec.toNat_ofNat] at h; omega
    · sym_branch hzero_ds
      · exfalso
        rw [hlen_ret] at hzero_ds
        have hz : BitVec.ofNat 64 ds.length = 0#64 := by simpa using hzero_ds
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at this; omega
      · -- `memcpy(bufPtr + pfx.length, srcPtr, ds.length)`
        have hbuf_split : ptsToUninit (bufPtr + BitVec.ofNat 64 pfx.length) 10 =
            ptsToUninit (bufPtr + BitVec.ofNat 64 pfx.length) ds.length ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (pfx.length + ds.length)) (10 - ds.length) := by
          have h := ptsToUninit_split (bufPtr + BitVec.ofNat 64 pfx.length) ds.length (10 - ds.length) (by omega)
          rw [show ds.length + (10 - ds.length) = 10 by omega] at h
          have ha : bufPtr + BitVec.ofNat 64 pfx.length + BitVec.ofNat 64 ds.length =
              bufPtr + BitVec.ofNat 64 (pfx.length + ds.length) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rwa [ha] at h
        rw [hbuf_split]
        sym_steps
        rw [hx21_m, hx20_m, hsrc, hlen_ret]
        have hmc := hmemcpy (bufPtr + BitVec.ofNat 64 pfx.length)
          ((rb0.sp - 112#64 + 14#64) + (10#64 - BitVec.ofNat 64 ds.length)) ds rfl
        sym_call (hmc)
        have hcs_mc := hcs
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = bufPtr + BitVec.ofNat 64 pfx.length⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun _ => ?_)
        -- `ldur q0, [sp, #0x18]; str q0, [x19]; str (pfx.length + ds.length), [x19, #0x10]`
        have hq0_eq : ptsTo (rb0.sp - 112#64 + 24#64) .full
            (leBytes64 (BitVec.ofNat 64 (i32ToStringCap v)) ++ leBytes64 bufPtr) =
            ptsToU128 (rb0.sp - 112#64 + 24#64) .full (bufPtr ++ BitVec.ofNat 64 (i32ToStringCap v)) := by
          change _ = ptsTo _ _ (leBytes128 _); rw [leBytes128_u64_pair]
        rw [hq0_eq, hsret_split, hx19_m]
        sym_steps
        simp only [readSlice_pair_lo, readSlice_pair_hi]
        have hq0_back : ptsToU128 (rb0.sp - 112#64 + 24#64) .full (bufPtr ++ BitVec.ofNat 64 (i32ToStringCap v)) =
            ptsTo (rb0.sp - 112#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (i32ToStringCap v)) ++ leBytes64 bufPtr) :=
          hq0_eq.symm
        have hsret_q : ptsTo sretPtr .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 (i32ToStringCap v))) =
            ptsToU64 sretPtr .full (BitVec.ofNat 64 (i32ToStringCap v)) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr := by
          rw [leBytes128_u64_pair, ptsTo_append (by simp [leBytes64])]
          rfl
        have hlen_sum : BitVec.ofNat 64 pfx.length + BitVec.ofNat 64 ds.length =
            BitVec.ofNat 64 (formatI32Dec v).length := by
          rw [← hout_eq, List.length_append]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hpfx_le1 : pfx.length ≤ 1 := by rw [hpfx]; split <;> simp
        have hjoin_out : ptsTo bufPtr .full pfx ∗ ptsTo (bufPtr + BitVec.ofNat 64 pfx.length) .full ds =
            ptsTo bufPtr .full (formatI32Dec v) := by
          rw [← hout_eq, ptsTo_append (by omega)]
        have hrem_len : 10 - ds.length = i32ToStringCap v - (formatI32Dec v).length := by
          rw [← hout_eq, List.length_append]; omega
        have hrem_addr : bufPtr + BitVec.ofNat 64 (pfx.length + ds.length) =
            bufPtr + BitVec.ofNat 64 (formatI32Dec v).length := by
          rw [← hout_eq, List.length_append]
        rw [hq0_back, hsret_q, hlen_sum, hrem_addr]
        -- Reclaim local stack slots (`[sp+0..48)` → `ptsToUninit (rb0.sp - 112) 48`)
        refine uninit_of_ptsTo_i32
          (addr := (rb0.sp - 112#64 + 14#64) + (10#64 - BitVec.ofNat 64 ds.length))
          (bs := ds) (n := ds.length) (by sep_perm) rfl ?_
        have hm_fmt : ptsToUninit (rb0.sp - 112#64 + 14#64) (10 - ds.length) ∗
            ptsToUninit ((rb0.sp - 112#64 + 14#64) + (10#64 - BitVec.ofNat 64 ds.length)) ds.length ⊢
            ptsToUninit (rb0.sp - 112#64 + 14#64) 10 := by
          have h := (ptsToUninit_split (rb0.sp - 112#64 + 14#64) (10 - ds.length) ds.length (by omega)).symm
          rw [show 10 - ds.length + ds.length = 10 by omega] at h
          have ha : BitVec.ofNat 64 (10 - ds.length) = 10#64 - BitVec.ofNat 64 ds.length := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          rw [ha] at h; exact Entails.of_eq h
        refine uninit_of_ptsTo_i32 (addr := rb0.sp - 112#64 + 24#64)
          (bs := leBytes64 (BitVec.ofNat 64 (i32ToStringCap v)) ++ leBytes64 bufPtr) (n := 16)
          (by sep_perm) (by simp [leBytes64]) ?_
        refine uninit_of_ptsTo_i32 (addr := rb0.sp - 112#64 + 40#64)
          (bs := leBytes64 (BitVec.ofNat 64 pfx.length)) (n := 8)
          (by sep_perm) (by simp [leBytes64]) ?_
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
              (ptsToUninit (rb0.sp - 112#64 + 14#64) (10 - ds.length) ∗
                ptsToUninit ((rb0.sp - 112#64 + 14#64) + (10#64 - BitVec.ofNat 64 ds.length)) ds.length) ∗ _)
            (Entails.trans (sepConj_mono hm_fmt Entails.rfl)
              (Entails.trans (by sep_perm : _ ⊢
                  (ptsToUninit (rb0.sp - 112#64) 14 ∗ ptsToUninit (rb0.sp - 112#64 + 14#64) 10 ∗
                    ptsToUninit (rb0.sp - 112#64 + 24#64) 16 ∗ ptsToUninit (rb0.sp - 112#64 + 40#64) 8) ∗ _)
                (sepConj_mono (Entails.of_eq hsp_split.symm) Entails.rfl)))) ?_
        have hsp_back : rb0.sp - 112#64 + 112#64 = rb0.sp := by bv_omega
        rw [hsp_m, hsp_back]
        sym_stack_free
        rw [hrem_len]
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢ (ptsTo bufPtr .full pfx ∗ ptsTo (bufPtr + BitVec.ofNat 64 pfx.length) .full ds) ∗ _)
            (sepConj_mono (Entails.of_eq hjoin_out) Entails.rfl)) ?_
        refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
        -- Pack existential `bufPtr` and `rb'`
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
        let rb_end : MachineRegs :=
          { rb_ret with
            x8 := BitVec.ofNat 64 (formatI32Dec v).length,
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23,
            x24 := rb_m.x24, x25 := rb_m.x25, x26 := rb_m.x26, x27 := rb_m.x27, x28 := rb_m.x28,
            x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp,
            simd := { rb_ret.simd with v0 := bufPtr ++ BitVec.ofNat 64 (i32ToStringCap v) } }
        refine Entails.trans ?_ (sepExists_intro _ rb_end)
        have hlen16_u64 : ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (formatI32Dec v).length)) =
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (formatI32Dec v).length) := rfl
        rw [hlen16_u64]
        refine Entails.trans
          (by sep_perm : _ ⊢ emp ∗ regsOwn rb_end ∗ StackBelow rb0.sp (112 + subStack) ∗
            (ptsToU32 rb0.x0 vdq v ∗
              ptsToU64 sretPtr .full (BitVec.ofNat 64 (i32ToStringCap v)) ∗
              ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
              ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (formatI32Dec v).length) ∗
              ptsTo bufPtr .full (formatI32Dec v) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (formatI32Dec v).length)
                (i32ToStringCap v - (formatI32Dec v).length) ∗
              postHeap bufPtr))
          (sepConj_mono (pure_intro {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := hcs_pre.x24_eq, x25_eq := hcs_pre.x25_eq, x26_eq := hcs_pre.x26_eq,
            x27_eq := hcs_pre.x27_eq, x28_eq := hcs_pre.x28_eq, x29_eq := rfl,
            sp_eq := rfl,
            d8_eq := hcs_mc.d8_eq.trans (hcs_fmt.d8_eq.trans hcs_pre.d8_eq),
            d9_eq := hcs_mc.d9_eq.trans (hcs_fmt.d9_eq.trans hcs_pre.d9_eq),
            d10_eq := hcs_mc.d10_eq.trans (hcs_fmt.d10_eq.trans hcs_pre.d10_eq),
            d11_eq := hcs_mc.d11_eq.trans (hcs_fmt.d11_eq.trans hcs_pre.d11_eq),
            d12_eq := hcs_mc.d12_eq.trans (hcs_fmt.d12_eq.trans hcs_pre.d12_eq),
            d13_eq := hcs_mc.d13_eq.trans (hcs_fmt.d13_eq.trans hcs_pre.d13_eq),
            d14_eq := hcs_mc.d14_eq.trans (hcs_fmt.d14_eq.trans hcs_pre.d14_eq),
            d15_eq := hcs_mc.d15_eq.trans (hcs_fmt.d15_eq.trans hcs_pre.d15_eq) })
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepExists_intro (fun bufPtr' =>
                ptsToU32 rb0.x0 vdq v ∗
                ptsToU64 sretPtr .full (BitVec.ofNat 64 (i32ToStringCap v)) ∗
                ptsToU64 (sretPtr + 8#64) .full bufPtr' ∗
                ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (formatI32Dec v).length) ∗
                ptsTo bufPtr' .full (formatI32Dec v) ∗
                ptsToUninit (bufPtr' + BitVec.ofNat 64 (formatI32Dec v).length)
                  (i32ToStringCap v - (formatI32Dec v).length) ∗
                postHeap bufPtr') bufPtr))))
  -- Branch on `v.msb` (`tbnz w22, #0x1f, 0x50`)
  rw [hsp_split]
  sym_branch hneg
  · -- Negative branch (`v.msb = true`): allocate 11 bytes, write `'-'`
    have hmsb : v.msb = true := by
      simpa [BitVec.msb_eq_getLsbD_last] using hneg
    have hcap11 : i32ToStringCap v = 11 := by simp [i32ToStringCap, hmsb]
    sym_steps
    have halloc11 := halloc
    rw [hcap11] at halloc11
    sym_call (halloc11)
    have hcs_alloc := hcs
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ((⌜rb_ret.x0 = 0#64⌝ ∗ oomHeap) ∨ₛ
          (⌜rb_ret.x0 ≠ 0#64⌝ ∗ ptsToUninit rb_ret.x0 11 ∗ postHeap rb_ret.x0)) ∗ _)
        (Entails.of_eq (sepOr_sepConj_left _ _ _)))
      (Reaches.or_left ?_ ?_)
    · -- OOM (`NULL` → `handle_error(1, 11)`)
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hnull => ?_)
      sym_branch hcbz
      · sym_steps
        have hh := hhandle; rw [hcap11] at hh
        sym_call (hh)
        exact Reaches.mono_pre (P' := ⌜False⌝ ∗ _) (by sep_perm) (Reaches.pure_left False.elim)
      · exfalso; exact (by simpa using hcbz : rb_ret.x0 ≠ 0#64) hnull
    · -- Non-null `bufPtr`
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hnn => ?_)
      sym_branch hcbz
      · exfalso; exact hnn (by simpa using hcbz)
      · have hbuf11 : ptsToUninit rb_ret.x0 11 =
            ptsToUninit rb_ret.x0 1 ∗ ptsToUninit (rb_ret.x0 + 1#64) 10 :=
          ptsToUninit_split rb_ret.x0 1 10 (by omega)
        rw [hbuf11]
        sym_steps
        have hneg_v : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - v)))) = absV := by
          simp only [absV, hmsb, ↓reduceIte]; bv_solve
        have hcap_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 11#64) = BitVec.ofNat 64 (i32ToStringCap v) := by
          rw [hcap11]; decide
        have hlen1_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = BitVec.ofNat 64 [0x2d#8].length := by decide
        have htr_dash : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)) = 0x2d#8 := by decide
        have h1_len : (1#64 : BitVec 64) = BitVec.ofNat 64 [0x2d#8].length := rfl
        rw [hcap_eq, hlen1_eq, htr_dash]
        rw [h1_len] at hbuf11 ⊢
        let rb_neg : MachineRegs :=
          { rb_ret with
            x0 := BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - v))),
            x1 := rb0.sp - 112#64 + 14#64,
            x2 := BitVec.zeroExtend 64 (BitVec.truncate 32 10#64),
            x8 := BitVec.zeroExtend 64 (BitVec.truncate 32 45#64),
            x19 := rb0.x8, x20 := BitVec.ofNat 64 [0x2d#8].length, x21 := rb_ret.x0,
            x22 := BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - v),
            x23 := BitVec.ofNat 64 (i32ToStringCap v),
            x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
            x29 := rb0.sp - 112#64 + 48#64, sp := rb0.sp - 112#64 }
        refine Reaches.mono_pre (by sep_perm)
          (hcont_80 rb_neg rb_ret.x0 [0x2d#8] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [hmsb]) ?_)
        · rfl
        · exact hneg_v
        · rfl
        · dsimp only [rb_neg]; decide
        · exact hx8
        · rfl
        · rfl
        · rfl
        · exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs_alloc.d8_eq.trans hcs_noalloc.d8_eq,
            d9_eq := hcs_alloc.d9_eq.trans hcs_noalloc.d9_eq,
            d10_eq := hcs_alloc.d10_eq.trans hcs_noalloc.d10_eq,
            d11_eq := hcs_alloc.d11_eq.trans hcs_noalloc.d11_eq,
            d12_eq := hcs_alloc.d12_eq.trans hcs_noalloc.d12_eq,
            d13_eq := hcs_alloc.d13_eq.trans hcs_noalloc.d13_eq,
            d14_eq := hcs_alloc.d14_eq.trans hcs_noalloc.d14_eq,
            d15_eq := hcs_alloc.d15_eq.trans hcs_noalloc.d15_eq }
  · -- Non-negative branch (`v.msb = false`): allocate 10 bytes
    have hmsb : v.msb = false := by
      have : (BitVec.truncate 32 (BitVec.zeroExtend 64 v)).getLsbD 31 = false := by simpa using hneg
      simpa [BitVec.msb_eq_getLsbD_last] using this
    have hcap10 : i32ToStringCap v = 10 := by simp [i32ToStringCap, hmsb]
    sym_steps
    have halloc10 := halloc
    rw [hcap10] at halloc10
    sym_call (halloc10)
    have hcs_alloc := hcs
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ((⌜rb_ret.x0 = 0#64⌝ ∗ oomHeap) ∨ₛ
          (⌜rb_ret.x0 ≠ 0#64⌝ ∗ ptsToUninit rb_ret.x0 10 ∗ postHeap rb_ret.x0)) ∗ _)
        (Entails.of_eq (sepOr_sepConj_left _ _ _)))
      (Reaches.or_left ?_ ?_)
    · -- OOM (`NULL` → `handle_error(1, 10)`)
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hnull => ?_)
      sym_branch hcbz
      · sym_steps
        have hh := hhandle; rw [hcap10] at hh
        sym_call (hh)
        exact Reaches.mono_pre (P' := ⌜False⌝ ∗ _) (by sep_perm) (Reaches.pure_left False.elim)
      · exfalso; exact (by simpa using hcbz : rb_ret.x0 ≠ 0#64) hnull
    · -- Non-null `bufPtr`
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hnn => ?_)
      sym_branch hcbz
      · exfalso; exact hnn (by simpa using hcbz)
      · sym_steps
        have hpos_v : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v))) = absV := by
          simp only [absV, hmsb, Bool.false_eq_true, ↓reduceIte]; bv_solve
        have hcap_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 10#64) = BitVec.ofNat 64 (i32ToStringCap v) := by
          rw [hcap10]; decide
        have hemp : ptsTo rb_ret.x0 .full [] = emp := ptsTo_nil _ _
        have h0_len : (0#64 : BitVec 64) = BitVec.ofNat 64 ([] : List (BitVec 8)).length := rfl
        have h0_addr : ptsToUninit rb_ret.x0 10 =
            ptsToUninit (rb_ret.x0 + BitVec.ofNat 64 ([] : List (BitVec 8)).length) 10 := by
          simp
        rw [hcap_eq, h0_addr]
        let rb_pos : MachineRegs :=
          { rb_ret with
            x0 := BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ([] : List (BitVec 8)).length)) |||
                BitVec.zeroExtend 64 v)),
            x1 := rb0.sp - 112#64 + 14#64,
            x2 := BitVec.ofNat 64 (i32ToStringCap v),
            x19 := rb0.x8, x20 := BitVec.ofNat 64 ([] : List (BitVec 8)).length, x21 := rb_ret.x0,
            x22 := BitVec.zeroExtend 64 v,
            x23 := BitVec.ofNat 64 (i32ToStringCap v),
            x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
            x29 := rb0.sp - 112#64 + 48#64, sp := rb0.sp - 112#64 }
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by
              rw [h0_len]; sep_perm)))
          (hcont_80 rb_pos rb_ret.x0 [] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [hmsb]) ?_)
        · rfl
        · exact hpos_v
        · rfl
        · dsimp only [rb_pos]; rw [hcap10]
        · exact hx8
        · rfl
        · rfl
        · rfl
        · exact {
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs_alloc.d8_eq.trans hcs_noalloc.d8_eq,
            d9_eq := hcs_alloc.d9_eq.trans hcs_noalloc.d9_eq,
            d10_eq := hcs_alloc.d10_eq.trans hcs_noalloc.d10_eq,
            d11_eq := hcs_alloc.d11_eq.trans hcs_noalloc.d11_eq,
            d12_eq := hcs_alloc.d12_eq.trans hcs_noalloc.d12_eq,
            d13_eq := hcs_alloc.d13_eq.trans hcs_noalloc.d13_eq,
            d14_eq := hcs_alloc.d14_eq.trans hcs_noalloc.d14_eq,
            d15_eq := hcs_alloc.d15_eq.trans hcs_noalloc.d15_eq }

/-! ## Public Byte-Matched Template Theorems -/

public section

/-- Byte-matched verification of any carved 280-byte `<i32 as SpecToString>::spec_to_string` atom
    for arbitrary relocation targets and allocator/heap predicates. -/
theorem i32_to_string_template_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {noAllocTarget allocTarget fmtU32Target memcpyTarget doReserveTarget handleErrorTarget : TargetRef}
    (atom : CodeAtom)
    (hok : I32ToStringAtomOk noAllocTarget allocTarget fmtU32Target memcpyTarget
      doReserveTarget handleErrorTarget atom)
    (subStack : Nat) (valPtr sretPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preHeap : SepProp) (postHeap : BitVec 64 → SepProp)
    (oomHeap : SepProp := preHeap)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hndef_noalloc : pl.isUndefWeakTarget noAllocTarget = false)
    (hndef_alloc : pl.isUndefWeakTarget allocTarget = false)
    (hndef_fmt32 : pl.isUndefWeakTarget fmtU32Target = false)
    (hndef_memcpy : pl.isUndefWeakTarget memcpyTarget = false)
    (hndef_handle : pl.isUndefWeakTarget handleErrorTarget = false)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoalloc : AbiCallOk onExit (pl.resolveTarget noAllocTarget 0) ctx
      { stackNeed := subStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.resolveTarget allocTarget 0) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (i32ToStringCap v) ∧ rb.x1 = 1#64⌝ ∗ preHeap
        post := fun _ rb' =>
          (⌜rb'.x0 = 0#64⌝ ∗ oomHeap) ∨ₛ
          (⌜rb'.x0 ≠ 0#64⌝ ∗ ptsToUninit rb'.x0 (i32ToStringCap v) ∗ postHeap rb'.x0) })
    (hhandle : AbiCallOk onExit (pl.resolveTarget handleErrorTarget 0) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = 1#64 ∧ rb.x1 = BitVec.ofNat 64 (i32ToStringCap v)⌝ ∗ oomHeap
        post := fun _ _ => ⌜False⌝ })
    (hfmt32 : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit (pl.resolveTarget fmtU32Target 0) ctx
        (fmtDecimalU32Spec (if v.msb then -v else v) bufPtr 10#64))
    (hmemcpy : ∀ (dstPtr srcPtr : BitVec 64) (bs : List (BitVec 8)),
      bs.length = (formatDecimalNat (if v.msb then -v else v).toNat).length →
      AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
        { stackNeed := subStack
          pre := fun rb => ⌜rb.x0 = dstPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
            ptsToUninit dstPtr bs.length ∗ ptsTo srcPtr .full bs
          post := fun _ rb' => ⌜rb'.x0 = dstPtr⌝ ∗ ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs }) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (i32ToStringSpec subStack valPtr sretPtr vdq v preHeap postHeap) := by
  let pl' := i32ToStringTplPlacement pl atom.id noAllocTarget allocTarget fmtU32Target
    memcpyTarget doReserveTarget handleErrorTarget
  have hcode' : ctx ⊢ CodeAtomLoaded i32ToStringCanonAtom pl' :=
    (i32_to_string_branch26_loaded_eq pl atom noAllocTarget allocTarget fmtU32Target
      memcpyTarget doReserveTarget handleErrorTarget hok
      hndef_noalloc hndef_alloc hndef_fmt32 hndef_memcpy hndef_handle hven) ▸ hcode
  have haddr : pl'.atomAddr i32ToStringCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', i32ToStringTplPlacement, i32ToStringCanonAtom]
  have hnoalloc' : AbiCallOk onExit (pl'.symAddr i32TplNoAllocSym) ctx
      { stackNeed := subStack, pre := fun _ => emp, post := fun _ _ => emp } := by
    have hs : pl'.symAddr i32TplNoAllocSym = pl.resolveTarget noAllocTarget 0 := by
      simp [pl', i32ToStringTplPlacement, i32TplNoAllocSym]
    rwa [hs]
  have halloc' : AbiCallOk onExit (pl'.symAddr i32TplAllocSym) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (i32ToStringCap v) ∧ rb.x1 = 1#64⌝ ∗ preHeap
        post := fun _ rb' =>
          (⌜rb'.x0 = 0#64⌝ ∗ oomHeap) ∨ₛ
          (⌜rb'.x0 ≠ 0#64⌝ ∗ ptsToUninit rb'.x0 (i32ToStringCap v) ∗ postHeap rb'.x0) } := by
    have hs : pl'.symAddr i32TplAllocSym = pl.resolveTarget allocTarget 0 := by
      simp [pl', i32ToStringTplPlacement, i32TplNoAllocSym, i32TplAllocSym]
    rwa [hs]
  have hhandle' : AbiCallOk onExit (pl'.symAddr i32TplHandleErrorSym) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = 1#64 ∧ rb.x1 = BitVec.ofNat 64 (i32ToStringCap v)⌝ ∗ oomHeap
        post := fun _ _ => ⌜False⌝ } := by
    have hs : pl'.symAddr i32TplHandleErrorSym = pl.resolveTarget handleErrorTarget 0 := by
      simp [pl', i32ToStringTplPlacement, i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym,
        i32TplMemcpySym, i32TplDoReserveSym, i32TplHandleErrorSym]
    rwa [hs]
  have hfmt32' : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit (pl'.symAddr i32TplFmtU32Sym) ctx
        (fmtDecimalU32Spec (if v.msb then -v else v) bufPtr 10#64) := by
    intro bufPtr
    have hs : pl'.symAddr i32TplFmtU32Sym = pl.resolveTarget fmtU32Target 0 := by
      simp [pl', i32ToStringTplPlacement, i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym]
    rw [hs]
    exact hfmt32 bufPtr
  have hmemcpy' : ∀ (dstPtr srcPtr : BitVec 64) (bs : List (BitVec 8)),
      bs.length = (formatDecimalNat (if v.msb then -v else v).toNat).length →
      AbiCallOk onExit (pl'.symAddr i32TplMemcpySym) ctx
        { stackNeed := subStack
          pre := fun rb => ⌜rb.x0 = dstPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
            ptsToUninit dstPtr bs.length ∗ ptsTo srcPtr .full bs
          post := fun _ rb' => ⌜rb'.x0 = dstPtr⌝ ∗ ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs } := by
    intro dstPtr srcPtr bs hlen
    have hs : pl'.symAddr i32TplMemcpySym = pl.resolveTarget memcpyTarget 0 := by
      simp [pl', i32ToStringTplPlacement, i32TplNoAllocSym, i32TplAllocSym, i32TplFmtU32Sym,
        i32TplMemcpySym]
    rw [hs]
    exact hmemcpy dstPtr srcPtr bs hlen
  rw [← haddr]
  exact i32_to_string_canon_ok subStack valPtr sretPtr vdq v preHeap postHeap oomHeap
    (fun _ => rfl) hcode' hnoalloc' halloc' hhandle' hfmt32' hmemcpy'

/-- Symbol-level convenience wrapper around `i32_to_string_template_atom_ok`. -/
theorem i32_to_string_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {noAllocTarget allocTarget fmtU32Target memcpyTarget doReserveTarget handleErrorTarget : TargetRef}
    (symName : String) (atom : CodeAtom)
    (hsym : pl.symAddr symName = pl.atomAddr atom.id)
    (hok : I32ToStringAtomOk noAllocTarget allocTarget fmtU32Target memcpyTarget
      doReserveTarget handleErrorTarget atom)
    (subStack : Nat) (valPtr sretPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preHeap : SepProp) (postHeap : BitVec 64 → SepProp)
    (oomHeap : SepProp := preHeap)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hndef_noalloc : pl.isUndefWeakTarget noAllocTarget = false)
    (hndef_alloc : pl.isUndefWeakTarget allocTarget = false)
    (hndef_fmt32 : pl.isUndefWeakTarget fmtU32Target = false)
    (hndef_memcpy : pl.isUndefWeakTarget memcpyTarget = false)
    (hndef_handle : pl.isUndefWeakTarget handleErrorTarget = false)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoalloc : AbiCallOk onExit (pl.resolveTarget noAllocTarget 0) ctx
      { stackNeed := subStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.resolveTarget allocTarget 0) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (i32ToStringCap v) ∧ rb.x1 = 1#64⌝ ∗ preHeap
        post := fun _ rb' =>
          (⌜rb'.x0 = 0#64⌝ ∗ oomHeap) ∨ₛ
          (⌜rb'.x0 ≠ 0#64⌝ ∗ ptsToUninit rb'.x0 (i32ToStringCap v) ∗ postHeap rb'.x0) })
    (hhandle : AbiCallOk onExit (pl.resolveTarget handleErrorTarget 0) ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = 1#64 ∧ rb.x1 = BitVec.ofNat 64 (i32ToStringCap v)⌝ ∗ oomHeap
        post := fun _ _ => ⌜False⌝ })
    (hfmt32 : ∀ (bufPtr : BitVec 64),
      AbiCallOk onExit (pl.resolveTarget fmtU32Target 0) ctx
        (fmtDecimalU32Spec (if v.msb then -v else v) bufPtr 10#64))
    (hmemcpy : ∀ (dstPtr srcPtr : BitVec 64) (bs : List (BitVec 8)),
      bs.length = (formatDecimalNat (if v.msb then -v else v).toNat).length →
      AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
        { stackNeed := subStack
          pre := fun rb => ⌜rb.x0 = dstPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
            ptsToUninit dstPtr bs.length ∗ ptsTo srcPtr .full bs
          post := fun _ rb' => ⌜rb'.x0 = dstPtr⌝ ∗ ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs }) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (i32ToStringSpec subStack valPtr sretPtr vdq v preHeap postHeap) := by
  rw [hsym]
  exact i32_to_string_template_atom_ok atom hok subStack valPtr sretPtr vdq v
    preHeap postHeap oomHeap hven hndef_noalloc hndef_alloc hndef_fmt32 hndef_memcpy hndef_handle
    hcode hnoalloc halloc hhandle hfmt32 hmemcpy

end

end VerifiedLibraries.RustStd
