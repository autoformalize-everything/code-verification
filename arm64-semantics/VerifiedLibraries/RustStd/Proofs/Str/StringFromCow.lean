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
# `<alloc::string::String as core::convert::From<alloc::borrow::Cow<str>>>::from` (`VerifiedLibraries.RustStd.Proofs.Str.StringFromCow`)

Canonical byte-matched, pool-polymorphic `AbiCallOk` verification of `liballoc`'s
`<alloc::string::String as core::convert::From<alloc::borrow::Cow<'_, str>>>::from`
(`176` B, `44` instructions):

1. `stringFromCowTemplateWords` / `stringFromCowTemplateBytes` / `StringFromCowAtomOk` (4-reloc
   standard form with arbitrary `handleErrorTarget` and `memcpyTarget`);
2. `stringFromCowPoolSpec` & `string_from_cow_atom_ok`: verifies both niche-encoded `RustCowStrAt`
   branches:
   - `isOwned = true` (`Cow::Owned`): moves the 24-byte `String` header (`ldr q0`/`str q0` +
     `ldr`/`str`) into `sret` (`x8`) with zero heap allocations, reclaiming the moved-from
     `cowPtr` slot to `ptsToUninit cowPtr 24`;
   - `isOwned = false` (`Cow::Borrowed`): preserves the borrowed slice `ptsTo ptr dq bs`; emits a
     dangling empty `String` `(0, 1, 0)` when `bs = []`, or allocates an exact-capacity `bs.length`
     buffer via `no_alloc_shim` + `__rust_alloc(bs.length, 1)` + `memcpy` when `0 < bs.length`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Canonical Template & Atom-Shape Predicate -/

/-- Canonical 44-word instruction template for `<String as From<Cow<str>>>::from` (`176` B),
    with `.call26` immediates zeroed at `+0x4c`, `+0x58`, `+0x6c`, and `+0xac`. -/
@[expose] def stringFromCowTemplateWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32,
    0xf9400009#32, 0xb100053f#32, 0x54000120#32, 0x3dc00000#32,
    0xf9400809#32, 0x3d800100#32, 0xf9000909#32, 0xa9424ff4#32,
    0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0xf9400813#32,
    0xb4000253#32, 0xf9400415#32, 0xaa0803f6#32, 0x94000000#32,
    0xaa1303e0#32, 0x52800021#32, 0x94000000#32, 0xb4000240#32,
    0xaa1503e1#32, 0xaa1303e2#32, 0xaa0003f4#32, 0x94000000#32,
    0xa90052d3#32, 0xf9000ad3#32, 0xa9424ff4#32, 0xa94157f6#32,
    0xa8c37bfd#32, 0xd65f03c0#32, 0x52800034#32, 0xa9005113#32,
    0xf9000913#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32,
    0xd65f03c0#32, 0x52800020#32, 0xaa1303e1#32, 0x94000000#32 ]

/-- Byte representation of `stringFromCowTemplateWords` (`176` B). -/
@[expose] def stringFromCowTemplateBytes : List (BitVec 8) :=
  wordsToBytes stringFromCowTemplateWords

/-- Standard 4-relocation table for `<String as From<Cow<str>>>::from` (`+0x4c` no-alloc shim,
    `+0x58` `__rust_alloc`, `+0x6c` `memcpy`, `+0xac` dead-arm `handle_error`). -/
@[expose] def stringFromCowRelocsOf
    (handleErrorTarget : TargetRef := .sym rawVecHandleErrorSym false)
    (memcpyTarget : TargetRef := .sym "memcpy" false) : List RelocSite :=
  [ { offset := 0x4c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x58, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x6c, kind := .call26,
      target := memcpyTarget,
      addend := 0 },
    { offset := 0xac, kind := .call26,
      target := handleErrorTarget,
      addend := 0 } ]

/-- Shape-matching predicate for a carved 176-byte `<String as From<Cow<str>>>::from` atom. -/
structure StringFromCowAtomOk
    (handleErrorTarget : TargetRef := .sym rawVecHandleErrorSym false)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (fromCowAtom : CodeAtom) : Prop where
  align_ok : fromCowAtom.align = 4 := by rfl
  bytes_ok : fromCowAtom.bytes = stringFromCowTemplateBytes := by decide
  relocs_ok : fromCowAtom.relocs = stringFromCowRelocsOf handleErrorTarget memcpyTarget := by rfl

/-! ## 2. Pool-Polymorphic `AbiSpec` Contract -/

/-- Pool-polymorphic `AbiSpec` for `<String as From<Cow<str>>>::from` over `RustCowStrAt`:
    consumes the by-value `Cow<str>` slot at `cowPtr` (`x0`, returning `ptsToUninit cowPtr 24`)
    and initializes a `RustStringAtPtr` into the 24-byte `sret` slot (`x8`). -/
@[expose] def stringFromCowPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (cowPtr sret : BitVec 64) (isOwned : Bool)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (dq : Dfrac := .full)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = cowPtr ∧ rb.x8 = sret ∧
      sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
      (isOwned = false → 0 < bs.length →
        bs.length ≤ maxReq ∧ bs.length ≤ 2 ^ 62 ∧ ops.CanAlloc b bs.length 1)⌝ ∗
    RustCowStrAt ops.Block cowPtr isOwned cap ptr bs dq maxReq ∗
    ptsToUninit sret 24 ∗
    ops.Heap b
  post := fun _ _ =>
    ptsToUninit cowPtr 24 ∗
    if isOwned then
      RustStringAtPtr ops.Block sret cap ptr bs maxReq ∗
      ops.Heap b
    else
      ptsTo ptr dq bs ∗
      (∃ₛ newPtr : BitVec 64,
        RustStringAtPtr ops.Block sret bs.length newPtr bs maxReq) ∗
      ops.Heap (if 0 < bs.length then ops.afterAlloc b bs.length else b)

#derive_abi_frames stringFromCowPoolSpec

/-! ## 3. Canonical Prefix Proof & Placement Transport -/

private def stringFromCowNoAllocShimSym : String := "__ruststd_str_from_cow_no_alloc_shim"
private def stringFromCowAllocSym : String := "__ruststd_str_from_cow_alloc"
private def stringFromCowMemcpySym : String := "__ruststd_str_from_cow_memcpy"
private def stringFromCowHandleErrSym : String := "__ruststd_str_from_cow_handle_err"

private def stringFromCowCanonAtomId : AtomId := ⟨"__ruststd_string_from_cow_tpl", 0⟩

private def stringFromCowPrefixCanonAtom : CodeAtom where
  id := stringFromCowCanonAtomId
  debugName := ".text.string_from_cow_prefix_tpl"
  align := 4
  bytes := wordsToBytes (stringFromCowTemplateWords.take 41)
  relocs :=
    [ { offset := 0x4c, kind := .call26,
        target := .sym stringFromCowNoAllocShimSym false, addend := 0 },
      { offset := 0x58, kind := .call26,
        target := .sym stringFromCowAllocSym false, addend := 0 },
      { offset := 0x6c, kind := .call26,
        target := .sym stringFromCowMemcpySym false, addend := 0 } ]

private def stringFromCowFullCanonAtom : CodeAtom where
  id := stringFromCowCanonAtomId
  debugName := ".text.string_from_cow_full_tpl"
  align := 4
  bytes := stringFromCowTemplateBytes
  relocs :=
    [ { offset := 0x4c, kind := .call26,
        target := .sym stringFromCowNoAllocShimSym false, addend := 0 },
      { offset := 0x58, kind := .call26,
        target := .sym stringFromCowAllocSym false, addend := 0 },
      { offset := 0x6c, kind := .call26,
        target := .sym stringFromCowMemcpySym false, addend := 0 },
      { offset := 0xac, kind := .call26,
        target := .sym stringFromCowHandleErrSym true, addend := 0 } ]

private def stringFromCowTplPlacement (pl : LinkPlacement) (actualId : AtomId)
    (memcpyTarget handleErrorTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == stringFromCowCanonAtomId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == stringFromCowNoAllocShimSym then
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
    else if nm == stringFromCowAllocSym then
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
    else if nm == stringFromCowMemcpySym then
      pl.resolveTarget memcpyTarget 0
    else if nm == stringFromCowHandleErrSym then
      pl.resolveTarget handleErrorTarget 0
    else
      pl.symAddr nm
  undefWeak nm :=
    if nm == stringFromCowHandleErrSym then pl.isUndefWeakTarget handleErrorTarget
    else false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem ptsTo_pair_u64_cow (addr : BitVec 64) (v0 v1 : BitVec 64) :
    ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) =
      (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) := by
  rw [ptsTo_append (by simp [leBytes64])]
  simp [ptsToU64, leBytes64]

private theorem ptsTo_u128_of_pair_u64_cow (addr : BitVec 64) (v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes128 (v1 ++ v0)) := by
  rw [AtomSep.Pure.leBytes128_append_64, ptsTo_pair_u64_cow]

private theorem string_from_cow_full_to_prefix (pl : LinkPlacement) :
    CodeAtomLoaded stringFromCowFullCanonAtom pl ⊢
      CodeAtomLoaded stringFromCowPrefixCanonAtom pl := by
  have hrange : CodeAtomLoaded stringFromCowFullCanonAtom pl ⊢
      CodeAtomRangeLoaded stringFromCowPrefixCanonAtom pl 0 0xa4 :=
    CodeAtomLoaded.sliceRange_noReloc (h1 := by decide) (h2 := by decide)
      (hle := by decide) (hlen := by decide +kernel) (hvalid := by decide +kernel)
  exact hrange.trans
    (CodeAtomRangeLoaded.zero_to_full (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem string_from_cow_loaded_eq (pl : LinkPlacement) (fromCowAtom : CodeAtom)
    (handleErrorTarget memcpyTarget : TargetRef)
    (hok : StringFromCowAtomOk handleErrorTarget memcpyTarget fromCowAtom)
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false)
    (hven : ∀ off, pl.veneerAt fromCowAtom.id off = none) :
    CodeAtomLoaded fromCowAtom pl =
      CodeAtomLoaded stringFromCowFullCanonAtom
        (stringFromCowTplPlacement pl fromCowAtom.id memcpyTarget handleErrorTarget) := by
  refine codeAtomLoaded_branch26_map_eq fromCowAtom stringFromCowFullCanonAtom pl
    (stringFromCowTplPlacement pl fromCowAtom.id memcpyTarget handleErrorTarget)
    (fun r =>
      if r.offset == 0x4c then { r with target := .sym stringFromCowNoAllocShimSym false }
      else if r.offset == 0x58 then { r with target := .sym stringFromCowAllocSym false }
      else if r.offset == 0x6c then { r with target := .sym stringFromCowMemcpySym false }
      else { r with target := .sym stringFromCowHandleErrSym true })
    hok.align_ok hok.bytes_ok ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [stringFromCowTplPlacement, stringFromCowFullCanonAtom]
  · simp [hok.relocs_ok, stringFromCowRelocsOf, stringFromCowFullCanonAtom]
  · intro r hr
    simp only [hok.relocs_ok, stringFromCowRelocsOf, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Or.inl rfl
  · intro r hr
    simp only [hok.relocs_ok, stringFromCowRelocsOf, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩ <;>
        simp [stringFromCowTplPlacement, LinkPlacement.resolveTarget,
          LinkPlacement.isUndefWeakTarget, stringFromCowNoAllocShimSym,
          stringFromCowAllocSym, stringFromCowMemcpySym, stringFromCowHandleErrSym]
    · refine ⟨rfl, rfl, ?_, ?_⟩ <;>
        simp [stringFromCowTplPlacement, LinkPlacement.resolveTarget,
          LinkPlacement.isUndefWeakTarget, stringFromCowNoAllocShimSym,
          stringFromCowAllocSym, stringFromCowMemcpySym, stringFromCowHandleErrSym]
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [stringFromCowTplPlacement, LinkPlacement.resolveTarget,
          stringFromCowNoAllocShimSym, stringFromCowAllocSym, stringFromCowMemcpySym]
      · exact hmemcpy_ndef
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [stringFromCowTplPlacement, LinkPlacement.resolveTarget,
          stringFromCowNoAllocShimSym, stringFromCowAllocSym, stringFromCowMemcpySym,
          stringFromCowHandleErrSym]
      · simp [stringFromCowTplPlacement, LinkPlacement.isUndefWeakTarget]

private theorem string_from_cow_prefix_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (CanAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B)
    (cowPtr sret : BitVec 64) (isOwned : Bool)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (dq : Dfrac) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt stringFromCowPrefixCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded stringFromCowPrefixCanonAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr stringFromCowNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr stringFromCowAllocSym) ctx
      (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block (CanAlloc b)
        allocStackNeed))
    (hmemcpy : isOwned = false → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr stringFromCowMemcpySym) ctx (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr stringFromCowPrefixCanonAtom.id) ctx
      { stackNeed := 48 + allocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = cowPtr ∧ rb.x8 = sret ∧
            sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
            (isOwned = false → 0 < bs.length →
              bs.length ≤ maxReq ∧ bs.length ≤ 2 ^ 62 ∧ CanAlloc b bs.length 1)⌝ ∗
          RustCowStrAt Block cowPtr isOwned cap ptr bs dq maxReq ∗
          ptsToUninit sret 24 ∗
          Heap b
        post := fun _ _ =>
          ptsToUninit cowPtr 24 ∗
          if isOwned then
            RustStringAtPtr Block sret cap ptr bs maxReq ∗
            Heap b
          else
            ptsTo ptr dq bs ∗
            (∃ₛ newPtr : BitVec 64,
              RustStringAtPtr Block sret bs.length newPtr bs maxReq) ∗
            Heap (if 0 < bs.length then afterAlloc b bs.length else b) } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only []
  cases isOwned with
  | true =>
    -- `Cow::Owned`: move 24-byte header (`ldr q0` + `str q0` + `ldr`/`str`), zero allocations
    simp only [RustCowStrAt, ↓reduceIte]
    sym_open_inv [RustStringAtPtr, RustVecU8AtPtr, RustVecAtPtr] as
      ⟨hx0, hx8, hsret_ne, hsret_al, hsret_bnd, _, hcap_lt63, hutf8,
       hcow_ne, hcow_al, hcow_bnd, _⟩
    sym_stack_alloc 48
    stack_frame split (rb0.sp - 48#64) [16, 16, 16]
    sym_block
    sym_branch hbr
    · -- Dead taken arm: `cap + 1 = 0` contradicts `cap < 2^63`
      exfalso
      have hcap_add : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
        intro heq
        have h := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h
        omega
      revert hbr
      bv_solve
    · -- Fallthrough (`0x1c..0x38`): move `[cowPtr..cowPtr+24)` to `[sret..sret+24)`
      sep_rw [ptsTo_u128_of_pair_u64_cow cowPtr (BitVec.ofNat 64 cap) ptr]
      stack_frame split sret [16, 8]
      sym_block
      stack_frame join (rb0.sp - 48#64)
      sym_stack_free
      have hcow_reclaim :
          (ptsTo cowPtr .full (leBytes128 (ptr ++ BitVec.ofNat 64 cap)) ∗
            ptsToU64 (cowPtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢
          |==> ptsToUninit cowPtr 24 := by
        rw [← ptsTo_u128_of_pair_u64_cow cowPtr (BitVec.ofNat 64 cap) ptr]
        exact Entails.trans (by sep_perm)
          (ptsToU64_triple_reclaim_uninit cowPtr (BitVec.ofNat 64 cap) ptr
            (BitVec.ofNat 64 bs.length))
      sym_bupd hcow_reclaim
      sym_ret
      · refine Entails.trans ?_ (bupd_intro _)
        rw [← ptsTo_u128_of_pair_u64_cow sret (BitVec.ofNat 64 cap) ptr]
        have h16 : ptsTo (sret + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) =
            ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) := rfl
        rw [h16]
        dsimp only [RustStringAtPtr, RustVecU8AtPtr, RustVecAtPtr]
        refine pure_sepConj_intro_left hutf8 ?_
        refine pure_sepConj_intro_left ⟨hsret_ne, hsret_al, hsret_bnd, by omega⟩ ?_
        sep_perm
  | false =>
    -- `Cow::Borrowed`: tag `0xffffffffffffffff#64`, `b.eq` taken (`0x3c`)
    simp only [RustCowStrAt, Bool.false_eq_true, ↓reduceIte]
    sym_open_inv [] as
      ⟨hx0, hx8, hsret_ne, hsret_al, hsret_bnd, halloc_pre,
       hutf8, hcow_ne, hcow_al, hcow_bnd, hptr_ne, hptr_bnd, hlen_lt63⟩
    have hlen_lt64 : bs.length < 2 ^ 64 := by omega
    have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64]
    sym_stack_alloc 48
    stack_frame split (rb0.sp - 48#64) [16, 16, 16]
    sym_block
    -- `0x40`: `cbz x19, +0x88`
    sym_branch hbr
    · -- Taken (`0x88..0xa0`): `bs.length = 0`, emit dangling `(0, 1, 0)`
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
      sym_bupd (ptsToU64_triple_reclaim_uninit cowPtr 0xffffffffffffffff#64 ptr
        (BitVec.ofNat 64 bs.length))
      sym_ret
      · refine Entails.trans ?_ (bupd_intro _)
        simp only [hnot_pos, ↓reduceIte]
        have hdst_pack :
            (ptsToU64 sret .full 0#64 ∗
              ptsToU64 (sret + 8#64) .full 1#64 ∗
              ptsToU64 (sret + 16#64) .full 0#64) ⊢
            (∃ₛ newPtr : BitVec 64,
              RustStringAtPtr Block sret bs.length newPtr bs maxReq) := by
          refine Entails.trans ?_ (sepExists_intro _ 1#64)
          subst hbs_nil
          exact rustStringAtPtr_new_empty hsret_ne hsret_al hsret_bnd
        have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        rw [h1, ptsTo_pair_u64_cow]
        have h16 : ptsTo (sret + 16#64) .full (leBytes64 0#64) =
            ptsToU64 (sret + 16#64) .full 0#64 := rfl
        rw [hlen0_bv, h16]
        exact Entails.trans (by sep_perm) (sepConj_mono hdst_pack Entails.rfl)
    · -- Fallthrough (`0x44..0x84`): `0 < bs.length`, allocate `bs.length` bytes and `memcpy`
      have hlen_ne0_bv : BitVec.ofNat 64 bs.length ≠ 0#64 := beq_eq_false_iff_ne.mp hbr
      have hlen_pos : 0 < bs.length := by
        cases h0 : bs.length with
        | zero => exact absurd (by simp [h0]) hlen_ne0_bv
        | succ _ => omega
      obtain ⟨hlen_max, hlen_le62, hcan_alloc⟩ := halloc_pre trivial hlen_pos
      have hv76 : pl.veneerAt stringFromCowPrefixCanonAtom.id 76 = none := hven 76
      have hv88 : pl.veneerAt stringFromCowPrefixCanonAtom.id 88 = none := hven 88
      have hv108 : pl.veneerAt stringFromCowPrefixCanonAtom.id 108 = none := hven 108
      have hcan_alloc' :
          CanAlloc b (BitVec.ofNat 64 bs.length).toNat
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
        simpa [hlen_toNat] using hcan_alloc
      sym_block
      sym_call hshim
      sym_block
      sym_call halloc
      sym_open_inv [] as ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩
      rw [hlen_toNat] at hnew_va hnew_bnd
      simp only [hlen_toNat]
      sym_branch hnull
      · exact False.elim (hnew_ne (beq_iff_eq.mp hnull))
      · sym_block
        sym_call (hmemcpy rfl hlen_pos)
        sym_open_inv [] as ⟨_⟩
        stack_frame split sret [16, 8]
        sym_block
        stack_frame join (rb0.sp - 48#64)
        sym_stack_free
        sym_bupd (ptsToU64_triple_reclaim_uninit cowPtr 0xffffffffffffffff#64 ptr
          (BitVec.ofNat 64 bs.length))
        sym_ret
        · refine Entails.trans ?_ (bupd_intro _)
          simp only [hlen_pos, ↓reduceIte]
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
                RustStringAtPtr Block sret bs.length newPtr' bs maxReq) := by
            intro newPtr hne hal hva hbnd
            refine Entails.trans ?_ (sepExists_intro _ newPtr)
            dsimp only [RustStringAtPtr, RustVecU8AtPtr, RustVecAtPtr, RustVecBufOwn]
            simp only [hlen_pos, ↓reduceIte, Nat.one_mul, Nat.sub_self, ptsToUninit_zero]
            refine pure_sepConj_intro_left hutf8 ?_
            refine pure_sepConj_intro_left ⟨hsret_ne, hsret_al, hsret_bnd, trivial⟩ ?_
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
            have hlt63 : newPtr.toNat < 2 ^ 63 := by unfold USER_VA_LIMIT at hva; omega
            refine pure_sepConj_intro_left
              ⟨Nat.le_refl _, hlen_max, hne, hlt63, fun _ => ⟨hal, hva, hbnd⟩⟩ ?_
            sep_perm
          rw [ptsTo_pair_u64_cow]
          have h16 : ptsTo (sret + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) =
              ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) := rfl
          rw [h16]
          exact Entails.trans (by sep_perm)
            (sepConj_mono (hdst_pack _ hnew_ne hnew_al hnew_va hnew_bnd) Entails.rfl)

/-! ## 4. Public Verification Theorem -/

/-- Pool-polymorphic verification of ANY carved 176-byte `<String as From<Cow<str>>>::from` atom
    against `stringFromCowPoolSpec` (`RustCowStrAt` → `RustStringAtPtr`). -/
theorem string_from_cow_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl)
    (fromCowAtom : CodeAtom)
    (handleErrorTarget : TargetRef := .sym rawVecHandleErrorSym false)
    (memcpyTarget : TargetRef := .sym "memcpy" false)
    (hok : StringFromCowAtomOk handleErrorTarget memcpyTarget fromCowAtom)
    (hven : ∀ off, pl.veneerAt fromCowAtom.id off = none)
    (cowPtr sret : BitVec 64) (isOwned : Bool)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (b : B) (dq : Dfrac := .full)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded fromCowAtom pl)
    (hmemcpy : isOwned = false → 0 < bs.length →
      AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx (memcpyUninitSpec dq bs))
    (hmemcpy_ndef : pl.isUndefWeakTarget memcpyTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr fromCowAtom.id) ctx
      (stringFromCowPoolSpec ops cowPtr sret isOwned cap ptr bs b dq maxReq) := by
  let pl' := stringFromCowTplPlacement pl fromCowAtom.id memcpyTarget handleErrorTarget
  have hcode_full : ctx ⊢ CodeAtomLoaded stringFromCowFullCanonAtom pl' :=
    (string_from_cow_loaded_eq pl fromCowAtom handleErrorTarget memcpyTarget hok
      hmemcpy_ndef hven) ▸ hcode
  have hcode' : ctx ⊢ CodeAtomLoaded stringFromCowPrefixCanonAtom pl' :=
    hcode_full.trans (string_from_cow_full_to_prefix pl')
  have hshim' :
      AbiCallOk onExit (pl'.symAddr stringFromCowNoAllocShimSym) ctx rustNoAllocShimSpec := by
    have hsym : pl'.symAddr stringFromCowNoAllocShimSym =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
      simp [pl', stringFromCowTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok
  have halloc' : AbiCallOk onExit (pl'.symAddr stringFromCowAllocSym) ctx
      (rustAllocPoolSpec (ops.Heap b) (fun req => ops.Heap (ops.afterAlloc b req)) ops.Block
        (ops.CanAlloc b) ops.allocStackNeed) := by
    have hsym : pl'.symAddr stringFromCowAllocSym =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
      simp [pl', stringFromCowTplPlacement, stringFromCowNoAllocShimSym, stringFromCowAllocSym]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b)
  have hmemcpy' : isOwned = false → 0 < bs.length →
      AbiCallOk onExit (pl'.symAddr stringFromCowMemcpySym) ctx (memcpyUninitSpec dq bs) := by
    intro hown hpos
    have hsym : pl'.symAddr stringFromCowMemcpySym = pl.resolveTarget memcpyTarget 0 := by
      simp [pl', stringFromCowTplPlacement, stringFromCowNoAllocShimSym, stringFromCowAllocSym,
        stringFromCowMemcpySym]
    rw [hsym]
    exact hmemcpy hown hpos
  have haddr : pl'.atomAddr stringFromCowPrefixCanonAtom.id = pl.atomAddr fromCowAtom.id := by
    simp [pl', stringFromCowTplPlacement, stringFromCowPrefixCanonAtom]
  rw [← haddr]
  exact string_from_cow_prefix_canon_ok ops.Heap ops.Block ops.allocStackNeed ops.CanAlloc
    ops.afterAlloc cowPtr sret isOwned cap ptr bs b dq maxReq (fun _ => rfl) hcode' hshim'
    halloc' hmemcpy'

end VerifiedLibraries.RustStd

end
