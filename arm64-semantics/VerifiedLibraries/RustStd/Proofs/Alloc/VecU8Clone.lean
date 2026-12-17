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
# Canonical Byte-Matched `<Vec<u8> as Clone>::clone` (`VerifiedLibraries.RustStd.Proofs.Alloc.VecU8Clone`)

Pool-polymorphic, byte-matched verification of `<alloc::vec::Vec<u8> as core::clone::Clone>::clone`
(`116` B, `29` instructions, `48`-byte stack frame + `allocStackNeed`), lifted to arbitrary carved
`CodeAtom`s via `codeAtomLoaded_branch26_map_eq`:
- `bs = []`: writes dangling `(cap := 0, ptr := 1, len := 0)` to `sretPtr` with zero heap
  allocations;
- `0 < bs.length`: invokes `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc(bs.length, 1)`, and
  `memcpy(newPtr, srcDataPtr, bs.length)`, returning an exact-capacity `RustVecU8AtPtr`
  (`cap = bs.length`) at `sretPtr`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Canonical `<Vec<u8> as Clone>::clone` Template (`116` B, `29` insns) -/

/-- Canonical 29-word `<alloc::vec::Vec<u8> as core::clone::Clone>::clone` instruction sequence
    (`116` B). -/
@[expose] def vecU8CloneTemplateWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xf9000bf5#32, 0xa9024ff4#32, 0x910003fd#32,
    0xf9400814#32, 0xaa0803f3#32, 0xb40001b4#32, 0xf9400415#32,
    0x94000000#32, 0xaa1403e0#32, 0x52800021#32, 0x94000000#32,
    0xb40001c0#32, 0xaa1503e1#32, 0xaa1403e2#32, 0xa9000274#32,
    0x94000000#32, 0xf9000a74#32, 0x14000004#32, 0x52800028#32,
    0xf9000a7f#32, 0xa900227f#32, 0xa9424ff4#32, 0xf9400bf5#32,
    0xa8c37bfd#32, 0xd65f03c0#32, 0x52800020#32, 0xaa1403e1#32,
    0x94000000#32 ]

/-- Byte representation of `vecU8CloneTemplateWords` (`116` B). -/
@[expose] def vecU8CloneTemplateBytes : List (BitVec 8) :=
  wordsToBytes vecU8CloneTemplateWords

/-- Canonical `.call26` relocations of `<alloc::vec::Vec<u8> as core::clone::Clone>::clone`. -/
@[expose] def vecU8CloneCanonRelocs : List RelocSite :=
  [ { offset := 0x20, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x2c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
      addend := 0 },
    { offset := 0x40, kind := .call26,
      target := .sym "memcpy" false,
      addend := 0 },
    { offset := 0x70, kind := .call26,
      target := .sym rawVecHandleErrorSym false,
      addend := 0 } ]

/-- Shape-matching predicate for a carved `116`-byte `<Vec<u8> as Clone>::clone` atom. -/
structure VecU8CloneAtomOk (cloneAtom : CodeAtom) : Prop where
  align_ok : cloneAtom.align = 4 := by rfl
  bytes_ok : cloneAtom.bytes = vecU8CloneTemplateBytes := by decide
  relocs_ok : cloneAtom.relocs = vecU8CloneCanonRelocs := by rfl

/-! ## 2. Pool-Polymorphic `AbiSpec` -/

/-- Pool-polymorphic `AbiSpec` for `<alloc::vec::Vec<u8> as core::clone::Clone>::clone(&Vec<u8>)
    -> Vec<u8>` (`x0 = srcVecPtr`, `x8 = sretPtr`, `stackNeed := 48 + ops.allocStackNeed`),
    covering both empty (`bs = []`, zero allocations, dangling `ptr = 1#64`) and non-empty
    (`0 < bs.length`, exact-capacity `cap = bs.length`) vectors. -/
@[expose] def vecU8ClonePoolSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AllocOnlyPoolOps B onExit pl)
    (srcVecPtr srcDataPtr sretPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = srcVecPtr ∧ rb.x8 = sretPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcDataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ maxReq ∧ bs.length ≤ 2 ^ 62 ∧
      (0 < bs.length → ops.CanAlloc b bs.length 1)⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsToU64 (srcVecPtr + 8#64) dqSrc srcDataPtr ∗
    ptsToU64 (srcVecPtr + 16#64) dqSrc (BitVec.ofNat 64 bs.length) ∗
    ptsTo srcDataPtr dqSrc bs ∗
    ops.Heap b
  post := fun _ _ =>
    (∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block sretPtr bs.length newPtr bs maxReq) ∗
    ptsToU64 (srcVecPtr + 8#64) dqSrc srcDataPtr ∗
    ptsToU64 (srcVecPtr + 16#64) dqSrc (BitVec.ofNat 64 bs.length) ∗
    ptsTo srcDataPtr dqSrc bs ∗
    ops.Heap (if 0 < bs.length then ops.afterAlloc b bs.length else b)

#derive_abi_frames vecU8ClonePoolSpec

/-! ## 3. Canonical Atom Verification & `LinkPlacement` Lifting -/

private def vecU8CloneCanonAtomId : AtomId := ⟨"__ruststd_vec_u8_clone_tpl", 0⟩

private def vecU8CloneCanonAtom : CodeAtom where
  id := vecU8CloneCanonAtomId
  debugName := ".text.vec_u8_clone_template"
  align := 4
  bytes := vecU8CloneTemplateBytes
  relocs := vecU8CloneCanonRelocs

private def vecU8CloneCanonPlacement (pl : LinkPlacement) (actualId : AtomId) :
    LinkPlacement where
  atomAddr id := if id == vecU8CloneCanonAtomId then pl.atomAddr actualId else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem reaches_pure_4th_clone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_contradict_false_clone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem vec_u8_clone_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (CanAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B) (allocStackNeed : Nat)
    (srcVecPtr srcDataPtr sretPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt vecU8CloneCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded vecU8CloneCanonAtom pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block
        (CanAlloc b) allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs)) :
    AbiCallOk onExit (pl.atomAddr vecU8CloneCanonAtom.id) ctx
      { stackNeed := 48 + allocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = srcVecPtr ∧ rb.x8 = sretPtr ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            srcDataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ maxReq ∧ bs.length ≤ 2 ^ 62 ∧
            (0 < bs.length → CanAlloc b bs.length 1)⌝ ∗
          ptsToUninit sretPtr 24 ∗
          ptsToU64 (srcVecPtr + 8#64) dqSrc srcDataPtr ∗
          ptsToU64 (srcVecPtr + 16#64) dqSrc (BitVec.ofNat 64 bs.length) ∗
          ptsTo srcDataPtr dqSrc bs ∗
          Heap b
        post := fun _ _ =>
          (∃ₛ newPtr : BitVec 64,
            RustVecU8AtPtr Block sretPtr bs.length newPtr bs maxReq) ∗
          ptsToU64 (srcVecPtr + 8#64) dqSrc srcDataPtr ∗
          ptsToU64 (srcVecPtr + 16#64) dqSrc (BitVec.ofNat 64 bs.length) ∗
          ptsTo srcDataPtr dqSrc bs ∗
          Heap (if 0 < bs.length then afterAlloc b bs.length else b) } := by
  have _hven_shim := hven 0x20
  have _hven_alloc := hven 0x2c
  have _hven_memcpy := hven 0x40
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_clone fun ⟨hx0, hx8, hsret_nz, hsret_al, hsret_bnd, hsrc_bnd, hmax, hlen62, hcan⟩ => ?_
  subst hx0; subst hx8
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps
  sym_branch hzero
  · have hlen0 : bs.length = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
      rw [hlen_toNat] at ht; exact ht
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hbs_nil
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
    sym_steps
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ (1#64 : BitVec 64))
    unfold RustVecU8AtPtr RustVecAtPtr
    rw [RustVecBufOwn.zero_eq]
    have h1_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    rw [h1_eq, ptsTo_append (by simp)]
    simp only [length_leBytes64]
    have h1_lt : (1#64 : BitVec 64).toNat < 2 ^ 63 := by decide
    have h1_nz : (1#64 : BitVec 64) ≠ 0#64 := by decide
    unfold ptsToU64
    sep_cancel
    exact ⟨Nat.le_refl 0, Nat.zero_le _, h1_nz, h1_lt, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · have hlen_pos : 0 < bs.length := by
      by_cases h0 : bs.length = 0
      · exfalso; rw [h0] at hzero; simp at hzero
      · omega
    simp only [hlen_pos, ↓reduceIte]
    sym_steps
    sym_call hshim
    sym_steps
    have hpre_alloc :
        1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧ (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 62 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
        CanAlloc b (BitVec.ofNat 64 bs.length).toNat
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
      have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      rw [hlen_toNat, h1]
      exact ⟨hlen_pos, hlen62, by omega, hlen_pos, hcan hlen_pos⟩
    sym_call halloc
    rw [hlen_toNat]
    sym_branch hbr_nz
    · simp only [beq_iff_eq] at hbr_nz
      simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false_clone (by sep_cancel)
    · refine Reaches.mono_pre
        (by sep_perm : _ ⊢
          ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
            rb_ret.x0.toNat + bs.length ≤ USER_VA_LIMIT ∧
            rb_ret.x0.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
      refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
      generalize rb_ret.x0 = newPtr at hnp_nz hnp_al hnp_va hnp_bnd ⊢
      sym_steps
      sym_call hmemcpy
      sym_steps
      sym_stack_free
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      unfold RustVecU8AtPtr RustVecAtPtr
      rw [RustVecBufOwn.pos_eq hlen_pos, ptsTo_append (by simp)]
      simp only [length_leBytes64, Nat.one_mul, Nat.sub_self, ptsToUninit_zero]
      have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnp_va
      unfold ptsToU64
      sep_cancel
      exact ⟨Nat.le_refl _, hmax, hnp_nz, hnew_lt63, fun _ => ⟨hnp_al, hnp_va, hnp_bnd⟩⟩

private theorem vec_u8_clone_loaded_eq (pl : LinkPlacement) (cloneAtom : CodeAtom)
    (hok : VecU8CloneAtomOk cloneAtom) (hven : ∀ off, pl.veneerAt cloneAtom.id off = none) :
    CodeAtomLoaded cloneAtom pl =
      CodeAtomLoaded vecU8CloneCanonAtom (vecU8CloneCanonPlacement pl cloneAtom.id) := by
  refine codeAtomLoaded_branch26_map_eq cloneAtom vecU8CloneCanonAtom pl
    (vecU8CloneCanonPlacement pl cloneAtom.id) id
    hok.align_ok hok.bytes_ok (by simp [vecU8CloneCanonPlacement, vecU8CloneCanonAtom])
    (by rw [hok.relocs_ok]; rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [vecU8CloneCanonRelocs] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> exact Or.inl rfl)
    (by rw [hok.relocs_ok]; intro r hr; simp [vecU8CloneCanonRelocs] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    hven (fun _ => rfl)

/-- Pool-polymorphic verification of any carved `116`-byte `<Vec<u8> as Clone>::clone` atom over
    any `ops : AllocOnlyPoolOps B onExit pl` and `memcpyUninitSpec`. -/
theorem vec_u8_clone_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl)
    (cloneAtom : CodeAtom) (hok : VecU8CloneAtomOk cloneAtom)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none)
    (srcVecPtr srcDataPtr sretPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded cloneAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs)) :
    AbiCallOk onExit (pl.atomAddr cloneAtom.id) ctx
      (vecU8ClonePoolSpec ops srcVecPtr srcDataPtr sretPtr dqSrc bs b maxReq) := by
  let pl' := vecU8CloneCanonPlacement pl cloneAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded vecU8CloneCanonAtom pl' :=
    (vec_u8_clone_loaded_eq pl cloneAtom hok hven) ▸ hcode
  have haddr : pl'.atomAddr vecU8CloneCanonAtom.id = pl.atomAddr cloneAtom.id := by
    simp [pl', vecU8CloneCanonPlacement, vecU8CloneCanonAtom]
  rw [← haddr]
  exact vec_u8_clone_canon_ok (pl := pl') ops.Heap ops.Block ops.CanAlloc ops.afterAlloc
    ops.allocStackNeed srcVecPtr srcDataPtr sretPtr dqSrc bs b maxReq (fun _ => rfl) hcode'
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
    hmemcpy

/-- Symbol-addressed convenience wrapper around `vec_u8_clone_atom_ok`. -/
theorem vec_u8_clone_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl)
    (cloneAtom : CodeAtom) (sym : String)
    (hok : VecU8CloneAtomOk cloneAtom)
    (hsym : pl.symAddr sym = pl.atomAddr cloneAtom.id)
    (hven : ∀ off, pl.veneerAt cloneAtom.id off = none)
    (srcVecPtr srcDataPtr sretPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded cloneAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (vecU8ClonePoolSpec ops srcVecPtr srcDataPtr sretPtr dqSrc bs b maxReq) :=
  hsym ▸ vec_u8_clone_atom_ok ops cloneAtom hok hven srcVecPtr srcDataPtr sretPtr dqSrc bs b
    maxReq hops_ctx hcode hmemcpy

end VerifiedLibraries.RustStd

end
