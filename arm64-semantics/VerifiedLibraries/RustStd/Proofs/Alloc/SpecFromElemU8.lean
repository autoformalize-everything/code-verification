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

/-!
# Canonical Byte-Matched `<u8 as SpecFromElem>::from_elem` (`VerifiedLibraries.RustStd.Proofs.Alloc.SpecFromElemU8`)

Pool-polymorphic, byte-matched verifications of all four compiled variants of
`<u8 as alloc::vec::spec_from_elem::SpecFromElem>::from_elem::<alloc::alloc::Global>`, lifted to
arbitrary carved `CodeAtom`s via `codeAtomLoaded_branch26_map_eq`:
1. **`80` B (`20` insns, `32`-byte frame)**: zero-specialized (`0u8`), no `isize` check
   (`spec_from_elem_u8_zero80_atom_ok`);
2. **`108` B (`27` insns, `48`-byte frame)**: zero-specialized (`0u8`) with `tbz x0, #63` capacity
   guard (`spec_from_elem_u8_zero108_atom_ok`);
3. **`104` B (`26` insns, `48`-byte frame)**: zero-specialized (`0u8`) with `tbnz x0, #63` capacity
   guard (`spec_from_elem_u8_zero104_atom_ok`);
4. **`192` B (`48` insns, `48`-byte frame)**: generic `elem : BitVec 8` supporting both
   `elem = 0#8` (`__rust_alloc_zeroed`) and `elem ≠ 0#8` (`__rust_alloc` + `memset`)
   (`spec_from_elem_u8_gen192_atom_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Canonical Template Words, Bytes, Relocations, & Shape Predicates -/

/-- Canonical 20-word zero-specialized `<u8 as SpecFromElem>::from_elem` (`80` B, `32`-byte frame,
    no `isize::MAX` guard). -/
@[expose] def specFromElemU8Zero80Words : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xaa0003f3#32,
    0xaa0803f4#32, 0xb4000120#32, 0x94000000#32, 0xaa1303e0#32,
    0x52800021#32, 0x94000000#32, 0xb50000a0#32, 0x52800020#32,
    0xaa1303e1#32, 0x94000000#32, 0x52800020#32, 0xa9000293#32,
    0xf9000a93#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]

/-- Byte representation of `specFromElemU8Zero80Words` (`80` B). -/
@[expose] def specFromElemU8Zero80Bytes : List (BitVec 8) :=
  wordsToBytes specFromElemU8Zero80Words

/-- Canonical `.call26` relocations for the `80`-byte zero-specialized variant. -/
@[expose] def specFromElemU8Zero80Relocs : List RelocSite :=
  [ { offset := 0x18, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x24, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" false,
      addend := 0 },
    { offset := 0x34, kind := .call26,
      target := .sym rawVecHandleErrorSym false,
      addend := 0 } ]

/-- Shape-matching predicate for a carved `80`-byte zero-specialized
    `<u8 as SpecFromElem>::from_elem` atom. -/
structure SpecFromElemU8Zero80AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = specFromElemU8Zero80Bytes := by decide
  relocs_ok : atom.relocs = specFromElemU8Zero80Relocs := by rfl

/-- Canonical 27-word zero-specialized `<u8 as SpecFromElem>::from_elem` (`108` B, `48`-byte frame,
    `tbz x0, #63` guard). -/
@[expose] def specFromElemU8Zero108Words : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xf9000bf5#32, 0xa9024ff4#32, 0x910003fd#32,
    0xaa0003f3#32, 0xb6f800a0#32, 0xaa1f03f4#32, 0xaa1403e0#32,
    0xaa1303e1#32, 0x94000000#32, 0xb4000153#32, 0xaa0803f5#32,
    0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x52800034#32,
    0x94000000#32, 0xb4fffec0#32, 0xaa1503e8#32, 0x14000002#32,
    0x52800020#32, 0xa9000113#32, 0xf9000913#32, 0xa9424ff4#32,
    0xf9400bf5#32, 0xa8c37bfd#32, 0xd65f03c0#32 ]

/-- Byte representation of `specFromElemU8Zero108Words` (`108` B). -/
@[expose] def specFromElemU8Zero108Bytes : List (BitVec 8) :=
  wordsToBytes specFromElemU8Zero108Words

/-- Canonical `.call26` relocations for the `108`-byte zero-specialized variant. -/
@[expose] def specFromElemU8Zero108Relocs : List RelocSite :=
  [ { offset := 0x24, kind := .call26,
      target := .sym rawVecHandleErrorSym false,
      addend := 0 },
    { offset := 0x30, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x40, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" false,
      addend := 0 } ]

/-- Shape-matching predicate for a carved `108`-byte zero-specialized
    `<u8 as SpecFromElem>::from_elem` atom. -/
structure SpecFromElemU8Zero108AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = specFromElemU8Zero108Bytes := by decide
  relocs_ok : atom.relocs = specFromElemU8Zero108Relocs := by rfl

/-- Canonical 26-word zero-specialized `<u8 as SpecFromElem>::from_elem` (`104` B, `48`-byte frame,
    `tbnz x0, #63` guard). -/
@[expose] def specFromElemU8Zero104Words : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xf9000bf5#32, 0xa9024ff4#32, 0x910003fd#32,
    0xaa0003f3#32, 0xb7f80220#32, 0xaa0803f4#32, 0xb4000113#32,
    0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x52800035#32,
    0x94000000#32, 0xb5000060#32, 0x14000009#32, 0x52800020#32,
    0xa9000293#32, 0xf9000a93#32, 0xa9424ff4#32, 0xf9400bf5#32,
    0xa8c37bfd#32, 0xd65f03c0#32, 0xaa1f03f5#32, 0xaa1503e0#32,
    0xaa1303e1#32, 0x94000000#32 ]

/-- Byte representation of `specFromElemU8Zero104Words` (`104` B). -/
@[expose] def specFromElemU8Zero104Bytes : List (BitVec 8) :=
  wordsToBytes specFromElemU8Zero104Words

/-- Canonical `.call26` relocations for the `104`-byte zero-specialized variant. -/
@[expose] def specFromElemU8Zero104Relocs : List RelocSite :=
  [ { offset := 0x20, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x30, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" false,
      addend := 0 },
    { offset := 0x64, kind := .call26,
      target := .sym rawVecHandleErrorSym false,
      addend := 0 } ]

/-- Shape-matching predicate for a carved `104`-byte zero-specialized
    `<u8 as SpecFromElem>::from_elem` atom. -/
structure SpecFromElemU8Zero104AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = specFromElemU8Zero104Bytes := by decide
  relocs_ok : atom.relocs = specFromElemU8Zero104Relocs := by rfl

/-- Canonical 48-word generic `<u8 as SpecFromElem>::from_elem` (`192` B, `48`-byte frame,
    runtime `elem : u8` dispatch). -/
@[expose] def specFromElemU8Gen192Words : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32,
    0xaa0103f3#32, 0x72001c1f#32, 0xaa0803f4#32, 0x540000c0#32,
    0xb6f80153#32, 0xaa1f03f6#32, 0xaa1603e0#32, 0xaa1303e1#32,
    0x94000000#32, 0xb6f801d3#32, 0xaa1f03f5#32, 0xaa1503e0#32,
    0xaa1303e1#32, 0x94000000#32, 0x2a0003f5#32, 0xb4000213#32,
    0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x52800036#32,
    0x94000000#32, 0xb5000160#32, 0x17fffff0#32, 0xb40001d3#32,
    0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x52800035#32,
    0x94000000#32, 0xb5000120#32, 0x17ffffed#32, 0x52800020#32,
    0x2a1503e1#32, 0xaa1303e2#32, 0xa9000293#32, 0x94000000#32,
    0x14000003#32, 0x52800020#32, 0xa9000293#32, 0xf9000a93#32,
    0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32 ]

/-- Byte representation of `specFromElemU8Gen192Words` (`192` B). -/
@[expose] def specFromElemU8Gen192Bytes : List (BitVec 8) :=
  wordsToBytes specFromElemU8Gen192Words

/-- Canonical `.call26` relocations for the `192`-byte generic `elem : u8` variant. -/
@[expose] def specFromElemU8Gen192Relocs : List RelocSite :=
  [ { offset := 0x30, kind := .call26, target := .sym rawVecHandleErrorSym false, addend := 0 },
    { offset := 0x44, kind := .call26, target := .sym rawVecHandleErrorSym false, addend := 0 },
    { offset := 0x50, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x60, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x70, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x80, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" false,
      addend := 0 },
    { offset := 0x9c, kind := .call26, target := .sym "memset" false, addend := 0 } ]

/-- Shape-matching predicate for a carved `192`-byte generic `<u8 as SpecFromElem>::from_elem`
    atom. -/
structure SpecFromElemU8Gen192AtomOk (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = specFromElemU8Gen192Bytes := by decide
  relocs_ok : atom.relocs = specFromElemU8Gen192Relocs := by rfl

/-! ## 2. Pool-Polymorphic `AbiSpec`s -/

/-- Pool-polymorphic `AbiSpec` for zero-specialized `<u8 as SpecFromElem>::from_elem(0u8, n)`
    (`x0 = n`, `x8 = sretPtr`), parameterized by stack frame size `frameBytes` (`32` for the
    `80`-byte variant, `48` for the `104`- and `108`-byte variants). Produces an exact-capacity
    zero-filled `RustVecU8AtPtr` (`cap = n`, `bs = List.replicate n 0#8`) at `sretPtr`. -/
@[expose] def specFromElemU8ZeroPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl) (frameBytes : Nat)
    (sretPtr : BitVec 64) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameBytes + ops.allocZeroedStackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      n ≤ maxReq ∧ n ≤ 2 ^ 62 ∧
      (0 < n → ops.CanAllocZeroed b n 1)⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ops.Heap b
  post := fun _ _ =>
    (∃ₛ ptr : BitVec 64,
      RustVecU8AtPtr ops.Block sretPtr n ptr (List.replicate n 0#8) maxReq) ∗
    ops.Heap (if 0 < n then ops.afterAllocZeroed b n else b)

#derive_abi_frames specFromElemU8ZeroPoolSpec

/-- Pool-polymorphic `AbiSpec` for generic `<u8 as SpecFromElem>::from_elem(elem, n)`
    (`x0.truncate 8 = elem`, `x1 = n`, `x8 = sretPtr`), handling both `elem = 0#8`
    (`__rust_alloc_zeroed`) and `elem ≠ 0#8` (`__rust_alloc` + `memset`) across both `n = 0` and
    `0 < n`. -/
@[expose] def specFromElemU8GenPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (sretPtr : BitVec 64) (elem : BitVec 8) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + if elem = 0#8 then ops.allocZeroedStackNeed else ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = elem ∧ rb.x1 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      n ≤ maxReq ∧ n ≤ 2 ^ 62 ∧
      (0 < n → if elem = 0#8 then ops.CanAllocZeroed b n 1 else ops.CanAlloc b n 1)⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ops.Heap b
  post := fun _ _ =>
    (∃ₛ ptr : BitVec 64,
      RustVecU8AtPtr ops.Block sretPtr n ptr (List.replicate n elem) maxReq) ∗
    ops.Heap
      (if 0 < n then (if elem = 0#8 then ops.afterAllocZeroed b n else ops.afterAlloc b n) else b)

#derive_abi_frames specFromElemU8GenPoolSpec

/-! ## 3. Shared Canonical Placement & Postcondition Packing Helpers -/

private def specFromElemAtomId (idx : Nat) : AtomId := ⟨"__ruststd_spec_from_elem_u8_tpl", idx⟩

private def specFromElemCanonPlacement (pl : LinkPlacement) (canonId actualId : AtomId) :
    LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem reaches_pure_4th_sfe {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_contradict_false_sfe {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem bv64_getLsbD_63_false_of_le62 {n : Nat} (hle : n ≤ 2 ^ 62) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  have hlt63 : n < 2 ^ 63 := by omega
  have hlt64 : n < 2 ^ 64 := by omega
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  exact Nat.testBit_lt_two_pow hlt63

private theorem sfe_pack_zero_sret (Block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (elem : BitVec 8) (maxReq : Nat)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 0#64)) ⊢
      ∃ₛ ptr : BitVec 64,
        RustVecU8AtPtr Block sretPtr 0 ptr (List.replicate 0 elem) maxReq := by
  refine Entails.trans ?_ (sepExists_intro _ (1#64 : BitVec 64))
  unfold RustVecU8AtPtr RustVecAtPtr
  simp only [List.replicate_zero, List.length_nil]
  rw [RustVecBufOwn.zero_eq]
  have h1_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  rw [h1_eq, ptsTo_append (by simp)]
  simp only [length_leBytes64]
  have h1_lt : (1#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  have h1_nz : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h0_eq : BitVec.ofNat 64 0 = 0#64 := rfl
  rw [h0_eq]
  unfold ptsToU64
  sep_cancel
  exact ⟨Nat.le_refl 0, Nat.zero_le maxReq, h1_nz, h1_lt, fun h => absurd h (Nat.lt_irrefl 0)⟩

private theorem sfe_pack_pos_sret (Block : BitVec 64 → Nat → SepProp)
    (sretPtr ptr : BitVec 64) (n maxReq : Nat) (bs : List (BitVec 8))
    (hn_pos : 0 < n) (hbs_len : bs.length = n) (hmax : n ≤ maxReq)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_va : ptr.toNat + n ≤ USER_VA_LIMIT) (hptr_bnd : ptr.toNat + n ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 ptr) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
     ptsTo ptr .full bs ∗ Block ptr n) ⊢
      ∃ₛ p : BitVec 64, RustVecU8AtPtr Block sretPtr n p bs maxReq := by
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  unfold RustVecU8AtPtr RustVecAtPtr
  rw [RustVecBufOwn.pos_eq hn_pos, ptsTo_append (by simp)]
  simp only [length_leBytes64, hbs_len, Nat.one_mul, Nat.sub_self, ptsToUninit_zero]
  have hlt63 : ptr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hptr_va
  unfold ptsToU64
  sep_cancel
  exact ⟨Nat.le_refl n, hmax, hptr_nz, hlt63, fun _ => ⟨hptr_al, hptr_va, hptr_bnd⟩⟩

/-! ## 4. Variant 1: `80` B (`20` insns, zero-specialized, `32`-byte frame) -/

private def specFromElemU8Zero80CanonAtom : CodeAtom where
  id := specFromElemAtomId 0
  debugName := ".text.spec_from_elem_u8_zero80_template"
  align := 4
  bytes := specFromElemU8Zero80Bytes
  relocs := specFromElemU8Zero80Relocs

private theorem spec_from_elem_u8_zero80_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (CanAllocZeroed : B → Nat → Nat → Prop) (afterAllocZeroed : B → Nat → B)
    (allocZeroedStackNeed : Nat) (sretPtr : BitVec 64) (n : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt specFromElemU8Zero80CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded specFromElemU8Zero80CanonAtom pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (hallocz : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed") ctx
      (rustAllocZeroedPoolSpec (Heap b) (fun req => Heap (afterAllocZeroed b req)) Block
        (CanAllocZeroed b) allocZeroedStackNeed)) :
    AbiCallOk onExit (pl.atomAddr specFromElemU8Zero80CanonAtom.id) ctx
      { stackNeed := 32 + allocZeroedStackNeed
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            n ≤ maxReq ∧ n ≤ 2 ^ 62 ∧ (0 < n → CanAllocZeroed b n 1)⌝ ∗
          ptsToUninit sretPtr 24 ∗ Heap b
        post := fun _ _ =>
          (∃ₛ ptr : BitVec 64,
            RustVecU8AtPtr Block sretPtr n ptr (List.replicate n 0#8) maxReq) ∗
          Heap (if 0 < n then afterAllocZeroed b n else b) } := by
  have _hven18 := hven 0x18
  have _hven24 := hven 0x24
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_sfe fun ⟨hx0, hx8, hsret_nz, hsret_al, hsret_bnd, hmax, hn62, hcan⟩ => ?_
  subst hx8
  have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 32
  sym_steps
  rw [hx0]
  sym_branch hzero
  · have hn0 : n = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
      rw [hn_toNat] at ht; exact ht
    subst hn0
    simp only [Nat.lt_irrefl, ↓reduceIte]
    sym_steps
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    have hpack := sfe_pack_zero_sret Block rb.x8 0#8 maxReq hsret_nz hsret_al hsret_bnd
    sep_apply hpack
    sep_cancel
  · have hn_pos : 0 < n := by
      by_cases h0 : n = 0
      · exfalso; subst h0; simp at hzero
      · omega
    simp only [hn_pos, ↓reduceIte]
    sym_call hshim
    sym_steps
    have hpre_az :
        1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ 2 ^ 62 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
        CanAllocZeroed b (BitVec.ofNat 64 n).toNat
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
      have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      rw [hn_toNat, h1]
      exact ⟨hn_pos, hn62, by omega, hn_pos, hcan hn_pos⟩
    sym_call hallocz
    rw [hn_toNat]
    sym_branch hnz
    · refine Reaches.mono_pre
        (by sep_perm : _ ⊢
          ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
            rb_ret.x0.toNat + n ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + n ≤ 2 ^ 64⌝ ∗ _) ?_
      refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
      generalize rb_ret.x0 = ptr at hnp_nz hnp_al hnp_va hnp_bnd ⊢
      sym_steps
      sym_stack_free
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      have hpack := sfe_pack_pos_sret Block rb.x8 ptr n maxReq (List.replicate n 0#8)
        hn_pos (List.length_replicate) hmax hsret_nz hsret_al hsret_bnd hnp_nz hnp_al hnp_va hnp_bnd
      sep_apply hpack
      sep_cancel
    · have h0 : rb_ret.x0 = 0#64 := by simpa [bne_eq_false_iff_eq] using hnz
      simp only [h0, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false_sfe (by sep_cancel)

private theorem spec_from_elem_u8_zero80_loaded_eq (pl : LinkPlacement) (atom : CodeAtom)
    (hok : SpecFromElemU8Zero80AtomOk atom) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded specFromElemU8Zero80CanonAtom
        (specFromElemCanonPlacement pl specFromElemU8Zero80CanonAtom.id atom.id) := by
  refine codeAtomLoaded_branch26_map_eq atom specFromElemU8Zero80CanonAtom pl
    (specFromElemCanonPlacement pl specFromElemU8Zero80CanonAtom.id atom.id) id
    hok.align_ok hok.bytes_ok (by simp [specFromElemCanonPlacement, specFromElemU8Zero80CanonAtom])
    (by rw [hok.relocs_ok]; rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Zero80Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact Or.inl rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Zero80Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    hven (fun _ => rfl)

/-- Pool-polymorphic verification of any carved `80`-byte zero-specialized
    `<u8 as SpecFromElem>::from_elem` atom over `AllocZeroedPoolOps`. -/
theorem spec_from_elem_u8_zero80_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (hok : SpecFromElemU8Zero80AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (specFromElemU8ZeroPoolSpec ops 32 sretPtr n b maxReq) := by
  let pl' := specFromElemCanonPlacement pl specFromElemU8Zero80CanonAtom.id atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded specFromElemU8Zero80CanonAtom pl' :=
    (spec_from_elem_u8_zero80_loaded_eq pl atom hok hven) ▸ hcode
  have haddr : pl'.atomAddr specFromElemU8Zero80CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', specFromElemCanonPlacement, specFromElemU8Zero80CanonAtom]
  rw [← haddr]
  exact spec_from_elem_u8_zero80_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAllocZeroed ops.afterAllocZeroed ops.allocZeroedStackNeed sretPtr n b maxReq
    (fun _ => rfl) hcode'
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_zeroed_ok b))

/-- Symbol-addressed convenience wrapper around `spec_from_elem_u8_zero80_atom_ok`. -/
theorem spec_from_elem_u8_zero80_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (sym : String) (hok : SpecFromElemU8Zero80AtomOk atom)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (specFromElemU8ZeroPoolSpec ops 32 sretPtr n b maxReq) :=
  hsym ▸ spec_from_elem_u8_zero80_atom_ok ops atom hok hven sretPtr n b maxReq hops_ctx hcode

/-! ## 5. Variant 2: `108` B (`27` insns, zero-specialized + `tbz #63`, `48`-byte frame) -/

private def specFromElemU8Zero108CanonAtom : CodeAtom where
  id := specFromElemAtomId 1
  debugName := ".text.spec_from_elem_u8_zero108_template"
  align := 4
  bytes := specFromElemU8Zero108Bytes
  relocs := specFromElemU8Zero108Relocs

private theorem spec_from_elem_u8_zero108_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (CanAllocZeroed : B → Nat → Nat → Prop) (afterAllocZeroed : B → Nat → B)
    (allocZeroedStackNeed : Nat) (sretPtr : BitVec 64) (n : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt specFromElemU8Zero108CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded specFromElemU8Zero108CanonAtom pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (hallocz : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed") ctx
      (rustAllocZeroedPoolSpec (Heap b) (fun req => Heap (afterAllocZeroed b req)) Block
        (CanAllocZeroed b) allocZeroedStackNeed)) :
    AbiCallOk onExit (pl.atomAddr specFromElemU8Zero108CanonAtom.id) ctx
      { stackNeed := 48 + allocZeroedStackNeed
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            n ≤ maxReq ∧ n ≤ 2 ^ 62 ∧ (0 < n → CanAllocZeroed b n 1)⌝ ∗
          ptsToUninit sretPtr 24 ∗ Heap b
        post := fun _ _ =>
          (∃ₛ ptr : BitVec 64,
            RustVecU8AtPtr Block sretPtr n ptr (List.replicate n 0#8) maxReq) ∗
          Heap (if 0 < n then afterAllocZeroed b n else b) } := by
  have _hven30 := hven 0x30
  have _hven40 := hven 0x40
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_sfe fun ⟨hx0, hx8, hsret_nz, hsret_al, hsret_bnd, hmax, hn62, hcan⟩ => ?_
  subst hx8
  have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbit63 : (BitVec.ofNat 64 n).getLsbD 63 = false := bv64_getLsbD_63_false_of_le62 hn62
  sym_stack_alloc 48
  sym_steps
  rw [hx0]
  sym_branch
  sym_branch hzero
  · have hn0 : n = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
      rw [hn_toNat] at ht; exact ht
    subst hn0
    simp only [Nat.lt_irrefl, ↓reduceIte]
    sym_steps
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    have hpack := sfe_pack_zero_sret Block rb.x8 0#8 maxReq hsret_nz hsret_al hsret_bnd
    sep_apply hpack
    sep_cancel
  · have hn_pos : 0 < n := by
      by_cases h0 : n = 0
      · exfalso; subst h0; simp at hzero
      · omega
    simp only [hn_pos, ↓reduceIte]
    sym_steps
    sym_call hshim
    sym_steps
    have hpre_az :
        1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ 2 ^ 62 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
        CanAllocZeroed b (BitVec.ofNat 64 n).toNat
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
      have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      rw [hn_toNat, h1]
      exact ⟨hn_pos, hn62, by omega, hn_pos, hcan hn_pos⟩
    sym_call hallocz
    rw [hn_toNat]
    sym_branch hbr_z
    · simp only [beq_iff_eq] at hbr_z
      simp only [hbr_z, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false_sfe (by sep_cancel)
    · refine Reaches.mono_pre
        (by sep_perm : _ ⊢
          ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
            rb_ret.x0.toNat + n ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + n ≤ 2 ^ 64⌝ ∗ _) ?_
      refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
      generalize rb_ret.x0 = ptr at hnp_nz hnp_al hnp_va hnp_bnd ⊢
      sym_steps
      sym_stack_free
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      have hpack := sfe_pack_pos_sret Block rb.x8 ptr n maxReq (List.replicate n 0#8)
        hn_pos (List.length_replicate) hmax hsret_nz hsret_al hsret_bnd hnp_nz hnp_al hnp_va hnp_bnd
      sep_apply hpack
      sep_cancel

private theorem spec_from_elem_u8_zero108_loaded_eq (pl : LinkPlacement) (atom : CodeAtom)
    (hok : SpecFromElemU8Zero108AtomOk atom) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded specFromElemU8Zero108CanonAtom
        (specFromElemCanonPlacement pl specFromElemU8Zero108CanonAtom.id atom.id) := by
  refine codeAtomLoaded_branch26_map_eq atom specFromElemU8Zero108CanonAtom pl
    (specFromElemCanonPlacement pl specFromElemU8Zero108CanonAtom.id atom.id) id
    hok.align_ok hok.bytes_ok (by simp [specFromElemCanonPlacement, specFromElemU8Zero108CanonAtom])
    (by rw [hok.relocs_ok]; rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Zero108Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact Or.inl rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Zero108Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    hven (fun _ => rfl)

/-- Pool-polymorphic verification of any carved `108`-byte zero-specialized
    `<u8 as SpecFromElem>::from_elem` atom (`tbz #63`) over `AllocZeroedPoolOps`. -/
theorem spec_from_elem_u8_zero108_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (hok : SpecFromElemU8Zero108AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (specFromElemU8ZeroPoolSpec ops 48 sretPtr n b maxReq) := by
  let pl' := specFromElemCanonPlacement pl specFromElemU8Zero108CanonAtom.id atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded specFromElemU8Zero108CanonAtom pl' :=
    (spec_from_elem_u8_zero108_loaded_eq pl atom hok hven) ▸ hcode
  have haddr : pl'.atomAddr specFromElemU8Zero108CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', specFromElemCanonPlacement, specFromElemU8Zero108CanonAtom]
  rw [← haddr]
  exact spec_from_elem_u8_zero108_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAllocZeroed ops.afterAllocZeroed ops.allocZeroedStackNeed sretPtr n b maxReq
    (fun _ => rfl) hcode'
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_zeroed_ok b))

/-- Symbol-addressed convenience wrapper around `spec_from_elem_u8_zero108_atom_ok`. -/
theorem spec_from_elem_u8_zero108_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (sym : String) (hok : SpecFromElemU8Zero108AtomOk atom)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (specFromElemU8ZeroPoolSpec ops 48 sretPtr n b maxReq) :=
  hsym ▸ spec_from_elem_u8_zero108_atom_ok ops atom hok hven sretPtr n b maxReq hops_ctx hcode

/-! ## 6. Variant 3: `104` B (`26` insns, zero-specialized + `tbnz #63`, `48`-byte frame) -/

private def specFromElemU8Zero104CanonAtom : CodeAtom where
  id := specFromElemAtomId 2
  debugName := ".text.spec_from_elem_u8_zero104_template"
  align := 4
  bytes := specFromElemU8Zero104Bytes
  relocs := specFromElemU8Zero104Relocs

private theorem spec_from_elem_u8_zero104_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (CanAllocZeroed : B → Nat → Nat → Prop) (afterAllocZeroed : B → Nat → B)
    (allocZeroedStackNeed : Nat) (sretPtr : BitVec 64) (n : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt specFromElemU8Zero104CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded specFromElemU8Zero104CanonAtom pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (hallocz : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed") ctx
      (rustAllocZeroedPoolSpec (Heap b) (fun req => Heap (afterAllocZeroed b req)) Block
        (CanAllocZeroed b) allocZeroedStackNeed)) :
    AbiCallOk onExit (pl.atomAddr specFromElemU8Zero104CanonAtom.id) ctx
      { stackNeed := 48 + allocZeroedStackNeed
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            n ≤ maxReq ∧ n ≤ 2 ^ 62 ∧ (0 < n → CanAllocZeroed b n 1)⌝ ∗
          ptsToUninit sretPtr 24 ∗ Heap b
        post := fun _ _ =>
          (∃ₛ ptr : BitVec 64,
            RustVecU8AtPtr Block sretPtr n ptr (List.replicate n 0#8) maxReq) ∗
          Heap (if 0 < n then afterAllocZeroed b n else b) } := by
  have _hven20 := hven 0x20
  have _hven30 := hven 0x30
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_sfe fun ⟨hx0, hx8, hsret_nz, hsret_al, hsret_bnd, hmax, hn62, hcan⟩ => ?_
  subst hx8
  have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbit63 : (BitVec.ofNat 64 n).getLsbD 63 = false := bv64_getLsbD_63_false_of_le62 hn62
  sym_stack_alloc 48
  sym_steps
  rw [hx0]
  sym_branch
  sym_steps
  sym_branch hzero
  · have hn0 : n = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
      rw [hn_toNat] at ht; exact ht
    subst hn0
    simp only [Nat.lt_irrefl, ↓reduceIte]
    sym_steps
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    have hpack := sfe_pack_zero_sret Block rb.x8 0#8 maxReq hsret_nz hsret_al hsret_bnd
    sep_apply hpack
    sep_cancel
  · have hn_pos : 0 < n := by
      by_cases h0 : n = 0
      · exfalso; subst h0; simp at hzero
      · omega
    simp only [hn_pos, ↓reduceIte]
    sym_call hshim
    sym_steps
    have hpre_az :
        1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ 2 ^ 62 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
        CanAllocZeroed b (BitVec.ofNat 64 n).toNat
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
      have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      rw [hn_toNat, h1]
      exact ⟨hn_pos, hn62, by omega, hn_pos, hcan hn_pos⟩
    sym_call hallocz
    rw [hn_toNat]
    sym_branch hnz
    · refine Reaches.mono_pre
        (by sep_perm : _ ⊢
          ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
            rb_ret.x0.toNat + n ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + n ≤ 2 ^ 64⌝ ∗ _) ?_
      refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
      generalize rb_ret.x0 = ptr at hnp_nz hnp_al hnp_va hnp_bnd ⊢
      sym_steps
      sym_stack_free
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      have hpack := sfe_pack_pos_sret Block rb.x8 ptr n maxReq (List.replicate n 0#8)
        hn_pos (List.length_replicate) hmax hsret_nz hsret_al hsret_bnd hnp_nz hnp_al hnp_va hnp_bnd
      sep_apply hpack
      sep_cancel
    · have h0 : rb_ret.x0 = 0#64 := by simpa [bne_eq_false_iff_eq] using hnz
      simp only [h0, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false_sfe (by sep_cancel)

private theorem spec_from_elem_u8_zero104_loaded_eq (pl : LinkPlacement) (atom : CodeAtom)
    (hok : SpecFromElemU8Zero104AtomOk atom) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded specFromElemU8Zero104CanonAtom
        (specFromElemCanonPlacement pl specFromElemU8Zero104CanonAtom.id atom.id) := by
  refine codeAtomLoaded_branch26_map_eq atom specFromElemU8Zero104CanonAtom pl
    (specFromElemCanonPlacement pl specFromElemU8Zero104CanonAtom.id atom.id) id
    hok.align_ok hok.bytes_ok (by simp [specFromElemCanonPlacement, specFromElemU8Zero104CanonAtom])
    (by rw [hok.relocs_ok]; rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Zero104Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact Or.inl rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Zero104Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    hven (fun _ => rfl)

/-- Pool-polymorphic verification of any carved `104`-byte zero-specialized
    `<u8 as SpecFromElem>::from_elem` atom (`tbnz #63`) over `AllocZeroedPoolOps`. -/
theorem spec_from_elem_u8_zero104_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (hok : SpecFromElemU8Zero104AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (specFromElemU8ZeroPoolSpec ops 48 sretPtr n b maxReq) := by
  let pl' := specFromElemCanonPlacement pl specFromElemU8Zero104CanonAtom.id atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded specFromElemU8Zero104CanonAtom pl' :=
    (spec_from_elem_u8_zero104_loaded_eq pl atom hok hven) ▸ hcode
  have haddr : pl'.atomAddr specFromElemU8Zero104CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', specFromElemCanonPlacement, specFromElemU8Zero104CanonAtom]
  rw [← haddr]
  exact spec_from_elem_u8_zero104_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAllocZeroed ops.afterAllocZeroed ops.allocZeroedStackNeed sretPtr n b maxReq
    (fun _ => rfl) hcode'
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_zeroed_ok b))

/-- Symbol-addressed convenience wrapper around `spec_from_elem_u8_zero104_atom_ok`. -/
theorem spec_from_elem_u8_zero104_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (sym : String) (hok : SpecFromElemU8Zero104AtomOk atom)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (specFromElemU8ZeroPoolSpec ops 48 sretPtr n b maxReq) :=
  hsym ▸ spec_from_elem_u8_zero104_atom_ok ops atom hok hven sretPtr n b maxReq hops_ctx hcode

/-! ## 7. Variant 4: `192` B (`48` insns, generic `elem : BitVec 8`, `48`-byte frame) -/

private def specFromElemU8Gen192CanonAtom : CodeAtom where
  id := specFromElemAtomId 3
  debugName := ".text.spec_from_elem_u8_gen192_template"
  align := 4
  bytes := specFromElemU8Gen192Bytes
  relocs := specFromElemU8Gen192Relocs

private theorem tst_w0_ff_iff_trunc8_zero (x0 : BitVec 64) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 1095216660735#64) ==
      0#32) = (x0.truncate 8 == 0#8) := by
  bv_solve

private theorem trunc8_w21_roundtrip (x0 : BitVec 64) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 x0)))))) =
      x0.truncate 8 := by
  bv_solve

private theorem readSlice16_leBytes64_pair (a b : BitVec 64) :
    Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Pure.readSlice
  rw [List.drop_zero, List.take_of_length_le (by simp)]

private theorem spec_from_elem_u8_gen192_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (CanAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B) (allocStackNeed : Nat)
    (CanAllocZeroed : B → Nat → Nat → Prop) (afterAllocZeroed : B → Nat → B)
    (allocZeroedStackNeed : Nat)
    (sretPtr : BitVec 64) (elem : BitVec 8) (n : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt specFromElemU8Gen192CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded specFromElemU8Gen192CanonAtom pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block
        (CanAlloc b) allocStackNeed))
    (hallocz : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed") ctx
      (rustAllocZeroedPoolSpec (Heap b) (fun req => Heap (afterAllocZeroed b req)) Block
        (CanAllocZeroed b) allocZeroedStackNeed))
    (hmemset : elem ≠ 0#8 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr specFromElemU8Gen192CanonAtom.id) ctx
      { stackNeed := 48 + if elem = 0#8 then allocZeroedStackNeed else allocStackNeed
        pre := fun rb =>
          ⌜rb.x0.truncate 8 = elem ∧ rb.x1 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            n ≤ maxReq ∧ n ≤ 2 ^ 62 ∧
            (0 < n → if elem = 0#8 then CanAllocZeroed b n 1 else CanAlloc b n 1)⌝ ∗
          ptsToUninit sretPtr 24 ∗ Heap b
        post := fun _ _ =>
          (∃ₛ ptr : BitVec 64,
            RustVecU8AtPtr Block sretPtr n ptr (List.replicate n elem) maxReq) ∗
          Heap (if 0 < n then (if elem = 0#8 then afterAllocZeroed b n else afterAlloc b n) else b) } := by
  have _hven50 := hven 0x50
  have _hven60 := hven 0x60
  have _hven70 := hven 0x70
  have _hven80 := hven 0x80
  have _hven9c := hven 0x9c
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_sfe fun ⟨hx0, hx1, hx8, hsret_nz, hsret_al, hsret_bnd, hmax, hn62, hcan⟩ => ?_
  subst hx8
  have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbit63 : (BitVec.ofNat 64 n).getLsbD 63 = false := bv64_getLsbD_63_false_of_le62 hn62
  sym_stack_alloc 48
  sym_steps
  rw [hx1]
  sym_branch hbeq0
  · -- Taken (`b.eq +0x34`): `elem = 0#8` (`__rust_alloc_zeroed` path)
    have helem0 : elem = 0#8 := by
      have h := hbeq0
      rw [tst_w0_ff_iff_trunc8_zero, hx0, beq_iff_eq] at h
      exact h
    subst helem0
    simp only [↓reduceIte]
    sym_steps
    sym_branch hzero
    · have hn0 : n = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
        rw [hn_toNat] at ht; exact ht
      subst hn0
      simp only [Nat.lt_irrefl, ↓reduceIte]
      sym_steps
      sym_stack_free
      simp only [readSlice16_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      have hpack := sfe_pack_zero_sret Block rb.x8 0#8 maxReq hsret_nz hsret_al hsret_bnd
      sep_apply hpack
      sep_cancel
    · have hn_pos : 0 < n := by
        by_cases h0 : n = 0
        · exfalso; subst h0; simp at hzero
        · omega
      simp only [hn_pos, ↓reduceIte]
      sym_call hshim
      sym_steps
      have hpre_az :
          1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ 2 ^ 62 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
          CanAllocZeroed b (BitVec.ofNat 64 n).toNat
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
        have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
        rw [hn_toNat, h1]
        exact ⟨hn_pos, hn62, by omega, hn_pos, by simpa using hcan hn_pos⟩
      sym_call hallocz
      rw [hn_toNat]
      sym_branch hnz
      · refine Reaches.mono_pre
          (by sep_perm : _ ⊢
            ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
              rb_ret.x0.toNat + n ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + n ≤ 2 ^ 64⌝ ∗ _) ?_
        refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
        generalize rb_ret.x0 = ptr at hnp_nz hnp_al hnp_va hnp_bnd ⊢
        sym_steps
        sym_stack_free
        simp only [readSlice16_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
          word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
        sym_ret
        refine Entails.trans ?_ (bupd_intro _)
        have hpack := sfe_pack_pos_sret Block rb.x8 ptr n maxReq (List.replicate n 0#8)
          hn_pos (List.length_replicate) hmax hsret_nz hsret_al hsret_bnd hnp_nz hnp_al hnp_va hnp_bnd
        sep_apply hpack
        sep_cancel
      · have h0 : rb_ret.x0 = 0#64 := by simpa [bne_eq_false_iff_eq] using hnz
        simp only [h0, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false_sfe (by sep_cancel)
  · -- Fallthrough (`+0x20`): `elem ≠ 0#8` (`__rust_alloc` + `memset` path)
    have helem_ne : elem ≠ 0#8 := by
      have h := hbeq0
      rw [tst_w0_ff_iff_trunc8_zero, hx0, beq_eq_false_iff_ne] at h
      exact h
    simp only [helem_ne, ↓reduceIte]
    have hms := hmemset helem_ne
    sym_branch
    sym_steps
    sym_branch hzero
    · have hn0 : n = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
        rw [hn_toNat] at ht; exact ht
      subst hn0
      simp only [Nat.lt_irrefl, ↓reduceIte]
      sym_steps
      have hpre_ms0 :
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat +
            (BitVec.ofNat 64 0).toNat ≤ 2 ^ 64 := by decide
      have hu0 : emp ⊢ ptsToUninit (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))
          (BitVec.ofNat 64 0).toNat := by
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, ptsToUninit_zero]; exact Entails.rfl
      refine Reaches.mono_pre (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (sepConj_mono_right _ hu0)) ?_
      sym_call hms
      sym_steps
      sym_stack_free
      simp only [readSlice16_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      have hpack := sfe_pack_zero_sret Block rb.x8 elem maxReq hsret_nz hsret_al hsret_bnd
      simp only [ptsTo_nil]
      sep_apply hpack
      sep_cancel
    · have hn_pos : 0 < n := by
        by_cases h0 : n = 0
        · exfalso; subst h0; simp at hzero
        · omega
      simp only [hn_pos, ↓reduceIte]
      sym_call hshim
      sym_steps
      have hpre_al :
          1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ 2 ^ 62 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
          CanAlloc b (BitVec.ofNat 64 n).toNat
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
        have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
        rw [hn_toNat, h1]
        exact ⟨hn_pos, hn62, by omega, hn_pos, by simpa [helem_ne] using hcan hn_pos⟩
      sym_call halloc
      rw [hn_toNat]
      sym_branch hnz
      · refine Reaches.mono_pre
          (by sep_perm : _ ⊢
            ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
              rb_ret.x0.toNat + n ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + n ≤ 2 ^ 64⌝ ∗ _) ?_
        refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
        generalize rb_ret.x0 = ptr at hnp_nz hnp_al hnp_va hnp_bnd ⊢
        sym_steps
        have hpre_ms : ptr.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
          rw [hn_toNat]; exact hnp_bnd
        sep_rw [show ptsToUninit ptr n = ptsToUninit ptr (BitVec.ofNat 64 n).toNat by
          rw [hn_toNat]]
        sym_call hms
        rw [hn_toNat, trunc8_w21_roundtrip, hx0]
        sym_steps
        sym_stack_free
        simp only [readSlice16_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
          word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
        sym_ret
        refine Entails.trans ?_ (bupd_intro _)
        have hpack := sfe_pack_pos_sret Block rb.x8 ptr n maxReq (List.replicate n elem)
          hn_pos (List.length_replicate) hmax hsret_nz hsret_al hsret_bnd
          hnp_nz hnp_al hnp_va hnp_bnd
        sep_apply hpack
        sep_cancel
      · have h0 : rb_ret.x0 = 0#64 := by simpa [bne_eq_false_iff_eq] using hnz
        simp only [h0, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false_sfe (by sep_cancel)

private theorem spec_from_elem_u8_gen192_loaded_eq (pl : LinkPlacement) (atom : CodeAtom)
    (hok : SpecFromElemU8Gen192AtomOk atom) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded specFromElemU8Gen192CanonAtom
        (specFromElemCanonPlacement pl specFromElemU8Gen192CanonAtom.id atom.id) := by
  refine codeAtomLoaded_branch26_map_eq atom specFromElemU8Gen192CanonAtom pl
    (specFromElemCanonPlacement pl specFromElemU8Gen192CanonAtom.id atom.id) id
    hok.align_ok hok.bytes_ok (by simp [specFromElemCanonPlacement, specFromElemU8Gen192CanonAtom])
    (by rw [hok.relocs_ok]; rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Gen192Relocs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [specFromElemU8Gen192Relocs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    hven (fun _ => rfl)

/-- Pool-polymorphic verification of any carved `192`-byte generic
    `<u8 as SpecFromElem>::from_elem` atom over `AllocZeroedPoolOps` and `memsetUninitSpec`
    (covering both `elem = 0#8` and `elem ≠ 0#8`, and both `n = 0` and `0 < n`). -/
theorem spec_from_elem_u8_gen192_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (hok : SpecFromElemU8Gen192AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (elem : BitVec 8) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemset : elem ≠ 0#8 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (specFromElemU8GenPoolSpec ops sretPtr elem n b maxReq) := by
  let pl' := specFromElemCanonPlacement pl specFromElemU8Gen192CanonAtom.id atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded specFromElemU8Gen192CanonAtom pl' :=
    (spec_from_elem_u8_gen192_loaded_eq pl atom hok hven) ▸ hcode
  have haddr : pl'.atomAddr specFromElemU8Gen192CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', specFromElemCanonPlacement, specFromElemU8Gen192CanonAtom]
  rw [← haddr]
  exact spec_from_elem_u8_gen192_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAlloc ops.afterAlloc ops.allocStackNeed
    ops.CanAllocZeroed ops.afterAllocZeroed ops.allocZeroedStackNeed
    sretPtr elem n b maxReq (fun _ => rfl) hcode'
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_zeroed_ok b))
    hmemset

/-- Symbol-addressed convenience wrapper around `spec_from_elem_u8_gen192_atom_ok`. -/
theorem spec_from_elem_u8_gen192_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl)
    (atom : CodeAtom) (sym : String) (hok : SpecFromElemU8Gen192AtomOk atom)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr : BitVec 64) (elem : BitVec 8) (n : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemset : elem ≠ 0#8 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (specFromElemU8GenPoolSpec ops sretPtr elem n b maxReq) :=
  hsym ▸ spec_from_elem_u8_gen192_atom_ok ops atom hok hven sretPtr elem n b maxReq
    hops_ctx hcode hmemset

end VerifiedLibraries.RustStd

end
