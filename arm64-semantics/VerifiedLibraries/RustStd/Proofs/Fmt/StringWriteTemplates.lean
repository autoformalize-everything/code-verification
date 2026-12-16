/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `<String as core::fmt::Write>` Byte-Matched Templates & `liballoc` Instantiations

Reusable byte-matched AArch64 templates (via `wordsToBytes`, `codeAtomLoaded_branch26_map_eq`, and
`CodeAtomLoaded.eq_of_transport`) for `<alloc::string::String as core::fmt::Write>` methods over
pool-polymorphic `RawVecPoolOps B onExit pl`:
1. `write_str`: `124` B (3-arg `do_reserve_and_handle`) and `132` B (5-arg `do_reserve_and_handle`);
2. `write_char`: `284` B (`liballoc` inline slow path), `272` B (3-arg out-of-line slow path), and
   `280` B (5-arg out-of-line slow path), proving full 1–4 byte RFC 3629 UTF-8 encoding
   (`Pure.utf8Char c`) for arbitrary `c : Char`;
3. `write_fmt`: `20` B (`ADRP+ADD` vtable + tail-call `B core::fmt::write`);
4. Turnkey instantiations and `@[fn_spec]` exports for `liballoc`'s extracted `RustStdAtoms`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Capacity-Growth Helpers & Pool-Polymorphic `String` `fmt::Write` Specs -/

/-- Post-write capacity of a `u8` `RawVec`/`String` after appending `addLen` bytes at length
    `curLen`: grows via `Pure.rawVecGrowCap` iff `oldCap - curLen < addLen`. -/
@[expose] def optGrowU8Cap (oldCap curLen addLen : Nat) : Nat :=
  if oldCap - curLen < addLen then Pure.rawVecGrowCap oldCap (curLen + addLen) else oldCap

/-- Pool budget precondition for appending `addLen` bytes to a `u8` `String`/`Vec<u8>` of capacity
    `oldCap` and length `curLen`: only required on the slow path `oldCap - curLen < addLen`. -/
@[expose] def RawVecPoolOps.CanWriteU8 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (oldCap curLen addLen : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : Prop :=
  oldCap - curLen < addLen →
    let newCap := Pure.rawVecGrowCap oldCap (curLen + addLen)
    newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ ops.CanGrow b 1 1 oldCap newCap

/-- Post-write pool state after appending `addLen` bytes to a `u8` `String`/`Vec<u8>`. -/
@[expose] def RawVecPoolOps.afterWriteU8 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (oldCap curLen addLen : Nat) : B :=
  if oldCap - curLen < addLen then
    ops.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (curLen + addLen))
  else b

/-- Pool-polymorphic `<String as core::fmt::Write>::write_str(self, s_ptr, s_len)` contract over
    `RustVecU8AtPtr`, parameterized by the callee `do_reserve_and_handle` stack requirement. -/
@[expose] def stringWriteStrPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (doReserveStackNeed : Nat)
    (strPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + doReserveStackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
      bs.length + srcBs.length < 2 ^ 64 ∧
      ops.CanWriteU8 b oldCap bs.length srcBs.length maxReq⌝ ∗
    RustVecU8AtPtr ops.Block strPtr oldCap oldPtr bs maxReq ∗
    ptsTo srcPtr dqSrc srcBs ∗ ops.Heap b
  post := fun _ rb' =>
    let newCap := optGrowU8Cap oldCap bs.length srcBs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0#64⌝ ∗
      RustVecU8AtPtr ops.Block strPtr newCap newPtr (bs ++ srcBs) maxReq ∗
      ptsTo srcPtr dqSrc srcBs ∗
      ops.Heap (ops.afterWriteU8 b oldCap bs.length srcBs.length)

#derive_abi_frames stringWriteStrPoolSpec

/-- Pool-polymorphic `<String as core::fmt::Write>::write_char(self, c)` contract over
    `RustVecU8AtPtr` for arbitrary Unicode scalar values `c : Char` (full 1–4 byte UTF-8 via
    `Pure.utf8Char c`). -/
@[expose] def stringWriteCharPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (doReserveStackNeed : Nat)
    (strPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (c : Char) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + doReserveStackNeed
  pre := fun rb =>
    let chBs := Pure.utf8Char c
    ⌜rb.x0 = strPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 c.toNat ∧
      bs.length + chBs.length < 2 ^ 64 ∧
      ops.CanWriteU8 b oldCap bs.length chBs.length maxReq⌝ ∗
    RustVecU8AtPtr ops.Block strPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun _ rb' =>
    let chBs := Pure.utf8Char c
    let newCap := optGrowU8Cap oldCap bs.length chBs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0#64⌝ ∗
      RustVecU8AtPtr ops.Block strPtr newCap newPtr (bs ++ chBs) maxReq ∗
      ops.Heap (ops.afterWriteU8 b oldCap bs.length chBs.length)

#derive_abi_frames stringWriteCharPoolSpec

/-- Generic `<String as core::fmt::Write>::write_fmt(self, tpl, args)` contract lifting any
    `core::fmt::write` contract `fwSpec` by shifting `(x1, x2) ↦ (x2, x3)` and inserting
    `x1 := vtablePtr`. -/
@[expose] def stringWriteFmtSpec (vtablePtr : BitVec 64) (fwSpec : AbiSpec) : AbiSpec where
  stackNeed := fwSpec.stackNeed
  pre := fun rb => fwSpec.pre { rb with x1 := vtablePtr, x2 := rb.x1, x3 := rb.x2 }
  post := fun rb rb' => fwSpec.post { rb with x1 := vtablePtr, x2 := rb.x1, x3 := rb.x2 } rb'

theorem stringWriteFmtSpec_frameX16 (vtablePtr : BitVec 64) (fwSpec : AbiSpec)
    (h : fwSpec.FrameX16) : (stringWriteFmtSpec vtablePtr fwSpec).FrameX16 :=
  ⟨fun rb v => by simpa [stringWriteFmtSpec] using h.1 { rb with x1 := vtablePtr, x2 := rb.x1, x3 := rb.x2 } v,
   fun rb rb' v => by simpa [stringWriteFmtSpec] using h.2 { rb with x1 := vtablePtr, x2 := rb.x1, x3 := rb.x2 } rb' v⟩

theorem stringWriteFmtSpec_frameX30 (vtablePtr : BitVec 64) (fwSpec : AbiSpec)
    (h : fwSpec.FrameX30) : (stringWriteFmtSpec vtablePtr fwSpec).FrameX30 :=
  ⟨fun rb v => by simpa [stringWriteFmtSpec] using h.1 { rb with x1 := vtablePtr, x2 := rb.x1, x3 := rb.x2 } v,
   fun rb rb' v => by simpa [stringWriteFmtSpec] using h.2 { rb with x1 := vtablePtr, x2 := rb.x1, x3 := rb.x2 } rb' v⟩

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  allocDoReservePoolSpec_frameX16 allocDoReservePoolSpec_frameX30
  doReservePoolSpec_frameX16 doReservePoolSpec_frameX30
  stringWriteStrPoolSpec_frameX16 stringWriteStrPoolSpec_frameX30
  stringWriteCharPoolSpec_frameX16 stringWriteCharPoolSpec_frameX30

/-! ## Shared Private Spatial, Placement, & UTF-8 Bitvector Helpers -/

private theorem reaches_pure_4th_sw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.pure_left hk)

private theorem bv64_sub_ofNat_sw {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hadd : BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [← hadd, BitVec.add_sub_cancel]

private theorem bv64_add_ofNat_sw {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem bv64_ofNat_lt_iff_sw {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem rustVecBufOwn_extract_bounds {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecBufOwn block 1 cap ptr bs maxReq ⊢
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 64 ∧ cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝ ∗
      RustVecBufOwn block 1 cap ptr bs maxReq := by
  unfold RustVecBufOwn
  refine pure_sepConj_elim_left fun hbuf => ?_
  have ⟨hlen_le, hcap_max, hptr_nz, hptr_63, hpos_f⟩ := hbuf
  simp only [Nat.one_mul] at hlen_le hcap_max
  have hcap64 : cap < 2 ^ 64 := by
    by_cases h0 : 0 < cap
    · have hptr_pos : 0 < ptr.toNat := Nat.pos_of_ne_zero fun hz =>
        hptr_nz (BitVec.eq_of_toNat_eq (by simpa using hz))
      have hb64 := (hpos_f h0).2.2; simp only [Nat.one_mul] at hb64; omega
    · omega
  exact pure_sepConj_intro_left ⟨hlen_le, hcap64, hcap_max, hptr_nz, hptr_63⟩
    (pure_sepConj_intro_left hbuf Entails.rfl)

private theorem vecU8AtPtr_to_rawVec {block : BitVec 64 → Nat → SepProp}
    {strPtr ptr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecU8AtPtr block strPtr cap ptr bs maxReq ⊢
      ⌜strPtr ≠ 0#64 ∧ strPtr.toNat % 8 = 0 ∧ strPtr.toNat + 24 ≤ 2 ^ 64 ∧
        bs.length ≤ cap ∧ cap < 2 ^ 64 ∧ cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝ ∗
      RustRawVecAt block 1 strPtr cap ptr bs maxReq ∗
      ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) := by
  unfold RustVecU8AtPtr RustVecAtPtr RustRawVecAt
  refine pure_sepConj_elim_left fun ⟨hnz, hal, hbnd, _⟩ => ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (rustVecBufOwn_extract_bounds (block := block))))) ?_
  refine Entails.trans
    (by sep_perm :
      ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
        ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (⌜bs.length ≤ cap ∧ cap < 2 ^ 64 ∧ cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝ ∗
          RustVecBufOwn block 1 cap ptr bs maxReq) ⊢
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 64 ∧ cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝ ∗
        ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
          RustVecBufOwn block 1 cap ptr bs maxReq) ∗
         ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length))) ?_
  refine pure_sepConj_elim_left fun ⟨hlen_le, hcap64, hcap_max, hptr_nz, hptr_63⟩ => ?_
  refine pure_sepConj_intro_left ⟨hnz, hal, hbnd, hlen_le, hcap64, hcap_max, hptr_nz, hptr_63⟩ ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hnz, hal, by omega⟩ Entails.rfl)

private theorem rawVec_to_vecU8AtPtr {block : BitVec 64 → Nat → SepProp}
    {strPtr ptr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} {maxReq : Nat}
    (hstr_bnd : strPtr.toNat + 24 ≤ 2 ^ 64) :
    (RustRawVecAt block 1 strPtr cap ptr bs maxReq ∗
      ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      RustVecU8AtPtr block strPtr cap ptr bs maxReq := by
  unfold RustRawVecAt RustVecU8AtPtr RustVecAtPtr
  refine Entails.trans
    (by sep_perm :
      (⌜strPtr ≠ 0#64 ∧ strPtr.toNat % 8 = 0 ∧ strPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
        RustVecBufOwn block 1 cap ptr bs maxReq) ∗
      ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ⊢
      ⌜strPtr ≠ 0#64 ∧ strPtr.toNat % 8 = 0 ∧ strPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
        ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        RustVecBufOwn block 1 cap ptr bs maxReq) ?_
  refine pure_sepConj_elim_left fun ⟨hnz, hal, _⟩ => ?_
  exact pure_sepConj_intro_left ⟨hnz, hal, hstr_bnd, by simp⟩ Entails.rfl

private theorem rawVec_carve_uninit {block : BitVec 64 → Nat → SepProp}
    {strPtr ptr : BitVec 64} {cap extraLen : Nat} {bs : List (BitVec 8)} {maxReq : Nat}
    (hpos : 0 < cap) (hfit : bs.length + extraLen ≤ cap) :
    RustRawVecAt block 1 strPtr cap ptr bs maxReq ⊢
      ⌜cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
      ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) extraLen ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + extraLen)) (cap - (bs.length + extraLen)) ∗
      block ptr cap := by
  unfold RustRawVecAt; rw [RustVecBufOwn.pos_eq hpos]; simp only [Nat.one_mul]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans
    (by sep_perm :
      ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
        (⌜bs.length ≤ cap ∧ cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
          (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64)⌝ ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block ptr cap) ⊢
      ⌜bs.length ≤ cap ∧ cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64)⌝ ∗
        ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block ptr cap) ?_
  refine pure_sepConj_elim_left fun ⟨_, hcap_max, hptr_nz, hptr_63, hpos_f⟩ => ?_
  obtain ⟨hal, hva, hbnd⟩ := hpos_f hpos
  have hsplit : ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) =
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) extraLen ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + extraLen)) (cap - (bs.length + extraLen))) := by
    have hsum : extraLen + (cap - (bs.length + extraLen)) = cap - bs.length := by omega
    have h1 := ptsToUninit_add (addr := ptr + BitVec.ofNat 64 bs.length)
      (m := extraLen) (n := cap - (bs.length + extraLen)) (by omega)
    have haddr : (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 extraLen =
        ptr + BitVec.ofNat 64 (bs.length + extraLen) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hsum, haddr] at h1; exact h1
  rw [hsplit]
  refine pure_sepConj_intro_left ⟨hcap_max, hptr_nz, hptr_63, hal, hva, hbnd⟩ ?_
  sep_perm

private theorem rawVec_pack_append {block : BitVec 64 → Nat → SepProp}
    {strPtr ptr : BitVec 64} {cap : Nat} {bs extra : List (BitVec 8)} {maxReq : Nat}
    (hstr_nz : strPtr ≠ 0#64) (hstr_al : strPtr.toNat % 8 = 0)
    (hstr_bnd : strPtr.toNat + 24 ≤ 2 ^ 64)
    (hpos : 0 < cap) (hfit : bs.length + extra.length ≤ cap)
    (hcap_max : cap ≤ maxReq) (hptr_nz : ptr ≠ 0#64) (hptr_63 : ptr.toNat < 2 ^ 63)
    (hal : ptr.toNat % 16 = 0) (hva : ptr.toNat + cap ≤ USER_VA_LIMIT)
    (hbnd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
      ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + extra.length)) ∗
      ptsTo ptr .full bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + extra.length)) (cap - (bs.length + extra.length)) ∗
      block ptr cap) ⊢
      RustVecU8AtPtr block strPtr cap ptr (bs ++ extra) maxReq := by
  have hmerge : (ptsTo ptr .full bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra) =
      ptsTo ptr .full (bs ++ extra) :=
    (ptsTo_append (addr := ptr) (dq := .full) (bs1 := bs) (bs2 := extra) (by omega)).symm
  unfold RustVecU8AtPtr RustVecAtPtr; rw [RustVecBufOwn.pos_eq hpos]
  simp only [Nat.one_mul, List.length_append]
  refine pure_sepConj_intro_left ⟨hstr_nz, hstr_al, hstr_bnd, by simp⟩ ?_
  refine Entails.trans
    (by sep_perm :
      ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
        ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + extra.length)) ∗
        ptsTo ptr .full bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + extra.length)) (cap - (bs.length + extra.length)) ∗
        block ptr cap ⊢
      ptsToU64 strPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (strPtr + 8#64) .full ptr ∗
        ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + extra.length)) ∗
        ((ptsTo ptr .full bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + extra.length)) (cap - (bs.length + extra.length)) ∗
          block ptr cap)) ?_
  rw [hmerge]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left ⟨hfit, hcap_max, hptr_nz, hptr_63, fun _ => ⟨hal, hva, hbnd⟩⟩ Entails.rfl

private theorem ptr_add_len_toNat_sw {ptr : BitVec 64} {len extra cap : Nat}
    (hfit : len + extra ≤ cap) (hva : ptr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptr + BitVec.ofNat 64 len).toNat + extra ≤ 2 ^ 64 := by
  have hva_lt : USER_VA_LIMIT < 2 ^ 64 := by decide
  have h1 : (ptr + BitVec.ofNat 64 len).toNat = ptr.toNat + len := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem rawVecGrowCap_bounds_sw (oldCap curLen addLen : Nat) :
    8 ≤ Pure.rawVecGrowCap oldCap (curLen + addLen) ∧
    curLen + addLen ≤ Pure.rawVecGrowCap oldCap (curLen + addLen) := by
  simp only [Pure.rawVecGrowCap, Pure.MIN_NON_ZERO_CAP_U8]
  exact ⟨Nat.le_max_right _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)⟩

private theorem word64_readSlice16_lo_sw (a b : BitVec 64) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 0 = a := by
  have h : AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16 =
      Arm64.leBytes64 a ++ Arm64.leBytes64 b := by simp [AtomSep.Pure.readSlice, Arm64.leBytes64]
  rw [h, AtomSep.word64OfBytesLE_append_leBytes64_zero]

private theorem word64_readSlice16_hi_sw (a b : BitVec 64) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 8 = b := by
  have h : AtomSep.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16 =
      Arm64.leBytes64 a ++ Arm64.leBytes64 b := by simp [AtomSep.Pure.readSlice, Arm64.leBytes64]
  rw [h, AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_leBytes64]

private theorem rawVecGrowCap_eq_gen1_sw (oldCap req : Nat) :
    Pure.rawVecGrowCap oldCap req = Pure.rawVecGrowCapGen 1 oldCap req := by
  simp [Pure.rawVecGrowCap, Pure.rawVecGrowCapGen, Pure.MIN_NON_ZERO_CAP_U8,
    Pure.rawVecMinNonZeroCap]

private def opsRebindPl {B : Type} {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl)
    (hsym_shim : pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" =
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by rfl)
    (hsym_alloc : pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" =
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by rfl)
    (hsym_realloc : pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" =
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" := by rfl) :
    RawVecPoolOps B onExit pl' where
  Ctx := ops.Ctx; Heap := ops.Heap; Block := ops.Block
  allocStackNeed := ops.allocStackNeed; reallocStackNeed := ops.reallocStackNeed
  CanAlloc := ops.CanAlloc; afterAlloc := ops.afterAlloc
  CanRealloc := ops.CanRealloc; afterRealloc := ops.afterRealloc
  no_alloc_shim_ok := by rw [hsym_shim]; exact ops.no_alloc_shim_ok
  rust_alloc_ok := fun b => by rw [hsym_alloc]; exact ops.rust_alloc_ok b
  rust_realloc_ok := fun oldPtr bs oldReq b => by rw [hsym_realloc]; exact ops.rust_realloc_ok oldPtr bs oldReq b

private theorem reaches_mono_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R1 R2 : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (C ∗ regsOwn rbCur ∗ R2) post) (hperm : R1 ⊢ R2) :
    Reaches onExit pc (C ∗ regsOwn rbCur ∗ R1) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

private theorem sp_sub48_add16_add16 (sp : BitVec 64) :
    sp - 48#64 + 16#64 + 16#64 = sp - 48#64 + 32#64 := by bv_omega

private theorem ptsToUninit_split2_sw (p : BitVec 64) :
    ptsToUninit p 2 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1) :=
  ptsToUninit_add (addr := p) (m := 1) (n := 1) (by decide)

private theorem ptsToUninit_split3_sw (p : BitVec 64) :
    ptsToUninit p 3 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1) := by
  have h1 := ptsToUninit_add (addr := p) (m := 1) (n := 2) (by decide)
  have h2 := ptsToUninit_add (addr := p + 1#64) (m := 1) (n := 1) (by decide)
  have ha : (p + 1#64) + 1#64 = p + 2#64 := by bv_omega
  rw [ha] at h2; simpa [h2] using h1

private theorem ptsToUninit_split4_sw (p : BitVec 64) :
    ptsToUninit p 4 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1) := by
  have h1 := ptsToUninit_add (addr := p) (m := 1) (n := 3) (by decide)
  have h2 := ptsToUninit_split3_sw (p + 1#64)
  have ha2 : (p + 1#64) + 1#64 = p + 2#64 := by bv_omega
  have ha3 : (p + 1#64) + 2#64 = p + 3#64 := by bv_omega
  rw [ha2, ha3] at h2; simpa [h2] using h1

private theorem ptsTo_pair2_sw (p : BitVec 64) (b0 b1 : BitVec 8) :
    (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1]) = ptsTo p .full [b0, b1] := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)
  simpa using h.symm

private theorem ptsTo_triple3_sw (p : BitVec 64) (b0 b1 b2 : BitVec 8) :
    (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗ ptsTo (p + 2#64) .full [b2]) =
      ptsTo p .full [b0, b1, b2] := by
  have h1 := ptsTo_pair2_sw (p + 1#64) b1 b2
  have ha : (p + 1#64) + 1#64 = p + 2#64 := by bv_omega
  rw [ha] at h1
  have h2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1, b2]) (by simp)).symm
  simpa [List.length_singleton, h1] using h2

private theorem ptsTo_quad4_sw (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗
      ptsTo (p + 2#64) .full [b2] ∗ ptsTo (p + 3#64) .full [b3]) =
      ptsTo p .full [b0, b1, b2, b3] := by
  have h3 := ptsTo_triple3_sw (p + 1#64) b1 b2 b3
  have ha2 : (p + 1#64) + 1#64 = p + 2#64 := by bv_omega
  have ha3 : (p + 1#64) + 2#64 = p + 3#64 := by bv_omega
  rw [ha2, ha3] at h3
  have h4 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1, b2, b3]) (by simp)).symm
  simpa [List.length_singleton, h3] using h4

/-! ### Full 1–4 Byte UTF-8 Register Encoding Lemmas (`Char.toNat < 0x110000`) -/

private theorem char_toNat_lt_110000 (c : Char) : c.toNat < 0x110000 := by
  have hv := c.valid
  rcases hv with h | ⟨_, h⟩ <;> change c.val.toNat < 0x110000 <;> omega

private theorem utf8Char_length_pos (c : Char) : 0 < (Pure.utf8Char c).length := by
  by_cases h1 : c.toNat < 0x80
  · simp [Pure.utf8Char, h1]
  · by_cases h2 : c.toNat < 0x800
    · simp [Pure.utf8Char, h1, h2]
    · by_cases h3 : c.toNat < 0x10000 <;> simp [Pure.utf8Char, h1, h2, h3]

private theorem utf8Char_length_le4 (c : Char) : (Pure.utf8Char c).length ≤ 4 := by
  by_cases h1 : c.toNat < 0x80
  · simp [Pure.utf8Char, h1]
  · by_cases h2 : c.toNat < 0x800
    · simp [Pure.utf8Char, h1, h2]
    · by_cases h3 : c.toNat < 0x10000 <;> simp [Pure.utf8Char, h1, h2, h3]

private theorem ze64_trunc32_idem (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  congr 1; exact BitVec.setWidth_setWidth_of_le (BitVec.truncate 32 x) (by decide)

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x :=
  BitVec.setWidth_setWidth_of_le x (by decide)

private theorem trunc32_or_zero_zext64 (x : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)).truncate 32 =
      x.truncate 32 := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  exact trunc32_zext64 _

private theorem trunc32_or_zero_zext64' (x : BitVec 64) :
    (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)).truncate 32 = x.truncate 32 := by
  rw [BitVec.zero_or]
  exact trunc32_zext64 _

private theorem mov_wzr_eq_zero_sw :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 := rfl

private theorem bv32_ge_iff_nat {x : BitVec 64} {c : Char} {k : Nat}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k ≤ x.truncate 32) ↔ k ≤ c.toNat := by
  have hc := char_toNat_lt_110000 c
  rw [hx, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]

private theorem utf8_byte1_eq {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) (h1 : c.toNat < 0x80) :
    [x.truncate 8] = Pure.utf8Char c := by
  have htr : x.truncate 8 = BitVec.ofNat 8 c.toNat := by
    have h8 : (x.truncate 32).truncate 8 = (BitVec.ofNat 32 c.toNat).truncate 8 := congrArg (BitVec.truncate 8) hx
    simpa [BitVec.truncate] using h8
  simp [Pure.utf8Char, h1, htr]

private theorem utf8_cont_byte_eq {n s : Nat} (hn : n < 0x110000) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (0xffffff80#64 |||
            BitVec.zeroExtend 64 (BitVec.ofNat 32 n) >>> s &&& 0x3f#64))) =
      BitVec.ofNat 8 (0x80 + n / 2 ^ s % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    show (0x3f : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,
    show (0xffffff80 : Nat) % 2 ^ 64 = 2 ^ 6 * (0xffffff80 / 64) by decide]
  rw [← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide) : n / 2 ^ s % 64 < 2 ^ 6)]
  omega

private theorem utf8_b_low6 {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffffffffffff80#64) &&&
              ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&&
              BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      BitVec.ofNat 8 (0x80 + c.toNat % 64) := by
  rw [hx]
  have hc := char_toNat_lt_110000 c
  have hm : BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = 0x3f#64 := rfl
  rw [hm]
  have h80 : BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffffffffffff80#64) &&& ~~~0x3f#64 =
      0xffffff80#64 := by decide
  rw [h80]
  simpa only [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] using
    utf8_cont_byte_eq (n := c.toNat) (s := 0) hc

private theorem utf8_b_mid6_6 {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffffffffffff80#64) &&&
              ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 x) >>> 6 &&&
              BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64) := by
  rw [hx]
  have hc := char_toNat_lt_110000 c
  have hm : BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = 0x3f#64 := rfl
  rw [hm]
  have h80 : BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffffffffffff80#64) &&& ~~~0x3f#64 =
      0xffffff80#64 := by decide
  rw [h80]
  exact utf8_cont_byte_eq (n := c.toNat) (s := 6) hc

private theorem utf8_b_mid6_12 {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffffffffffff80#64) &&&
              ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 x) >>> 12 &&&
              BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64) := by
  rw [hx]
  have hc := char_toNat_lt_110000 c
  have hm : BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = 0x3f#64 := rfl
  rw [hm]
  have h80 : BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffffffffffff80#64) &&& ~~~0x3f#64 =
      0xffffff80#64 := by decide
  rw [h80]
  exact utf8_cont_byte_eq (n := c.toNat) (s := 12) hc

private theorem utf8_b2_lead {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) (hlo : 0x80 ≤ c.toNat) (hhi : c.toNat < 0x800) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) >>> 6)) |||
            0xc0000000c0#64))) =
      BitVec.ofNat 8 (0xc0 + c.toNat / 64) := by
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c.toNat / 64 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat / 64 < 2 ^ 64),
    show (0xc0000000c0 : Nat) % 2 ^ 64 = 2 ^ 5 * (0xc0000000c0 / 32) by decide]
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : c.toNat / 64 < 2 ^ 5)]
  omega

private theorem utf8_b3_lead {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) (hlo : 0x800 ≤ c.toNat) (hhi : c.toNat < 0x10000) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) >>> 12)) |||
            0xe0000000e0#64))) =
      BitVec.ofNat 8 (0xe0 + c.toNat / 4096) := by
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c.toNat / 4096 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat / 4096 < 2 ^ 64),
    show (0xe0000000e0 : Nat) % 2 ^ 64 = 2 ^ 4 * (0xe0000000e0 / 16) by decide]
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : c.toNat / 4096 < 2 ^ 4)]
  omega

private theorem utf8_b4_lead {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) (hlo : 0x10000 ≤ c.toNat) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) >>> 18)) |||
            0xfffffff0fffffff0#64))) =
      BitVec.ofNat 8 (0xf0 + c.toNat / 262144) := by
  have hc := char_toNat_lt_110000 c
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c.toNat / 262144 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat / 262144 < 2 ^ 64),
    show (0xfffffff0fffffff0 : Nat) % 2 ^ 64 = 2 ^ 3 * (0xfffffff0fffffff0 / 8) by decide]
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : c.toNat / 262144 < 2 ^ 3)]
  omega

private theorem utf8_lsr16_eq_zero_iff {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) >>> 16) == 0#32) =
      decide (c.toNat < 0x10000) := by
  have hc := char_toNat_lt_110000 c
  rw [hx]
  by_cases h : c.toNat < 0x10000
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have htn := congrArg BitVec.toNat heq
    have hshr : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 c.toNat) >>> 16)).toNat =
        c.toNat / 0x10000 := by
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64)]
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hshr] at htn; change c.toNat / 0x10000 = 0 at htn; omega

/-! ## 2. `<String as core::fmt::Write>::write_str` Templates (`124` B & `132` B) -/

private def swStrAtomId : AtomId := ⟨"__ruststd_sw_tpl", 0⟩

/-- Shared 23-instruction prefix (`+0x00..+0x5c`) of `124` B and `132` B `String::write_str`. -/
@[expose] def stringWriteStrPrefixWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32
  , 0xf9400815#32, 0xf9400008#32, 0xaa0203f4#32, 0xaa0003f3#32
  , 0xcb150108#32, 0xeb08005f#32, 0x540001a8#32, 0xb40000b4#32
  , 0xf9400668#32, 0xaa1403e2#32, 0x8b150100#32, 0x94000000#32
  , 0x8b1402a8#32, 0x2a1f03e0#32, 0xf9000a68#32, 0xa9424ff4#32
  , 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32 ]

/-- Canonical 31-instruction (`124` B) `<String as core::fmt::Write>::write_str` word sequence
    calling a 3-arg `u8`-specialized `do_reserve_and_handle` at `+0x6c`. -/
@[expose] def stringWriteStr124TemplateWords : List (BitVec 32) :=
  stringWriteStrPrefixWords ++
  [ 0xaa1303e0#32, 0xaa0103f6#32, 0xaa1503e1#32, 0xaa1403e2#32
  , 0x94000000#32, 0xf9400a75#32, 0xaa1603e1#32, 0x17ffffee#32 ]

/-- Byte sequence of `stringWriteStr124TemplateWords` (`124` bytes). -/
@[expose] def stringWriteStr124TemplateBytes : List (BitVec 8) :=
  wordsToBytes stringWriteStr124TemplateWords

/-- Canonical 33-instruction (`132` B) `<String as core::fmt::Write>::write_str` word sequence
    calling a 5-arg layout-parametric `do_reserve_and_handle` (`w3 = 1, w4 = 1`) at `+0x74`. -/
@[expose] def stringWriteStr132TemplateWords : List (BitVec 32) :=
  stringWriteStrPrefixWords ++
  [ 0xaa1303e0#32, 0xaa0103f6#32, 0xaa1503e1#32, 0xaa1403e2#32
  , 0x52800023#32, 0x52800024#32, 0x94000000#32, 0xf9400a75#32
  , 0xaa1603e1#32, 0x17ffffec#32 ]

/-- Byte sequence of `stringWriteStr132TemplateWords` (`132` bytes). -/
@[expose] def stringWriteStr132TemplateBytes : List (BitVec 8) :=
  wordsToBytes stringWriteStr132TemplateWords

/-- Structural certificate that `wsAtom` matches the `124` B 3-arg `String::write_str` template. -/
structure StringWriteStr124AtomOk (drTarget : TargetRef) (wsAtom : CodeAtom) : Prop where
  align_eq : wsAtom.align = 4
  bytes_eq : wsAtom.bytes = stringWriteStr124TemplateBytes
  relocs_eq : wsAtom.relocs =
    [ { offset := 0x3c, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    , { offset := 0x6c, kind := .call26, target := drTarget, addend := 0 } ]

/-- Structural certificate that `wsAtom` matches the `132` B 5-arg `String::write_str` template. -/
structure StringWriteStr132AtomOk (drTarget : TargetRef) (wsAtom : CodeAtom) : Prop where
  align_eq : wsAtom.align = 4
  bytes_eq : wsAtom.bytes = stringWriteStr132TemplateBytes
  relocs_eq : wsAtom.relocs =
    [ { offset := 0x3c, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    , { offset := 0x74, kind := .call26, target := drTarget, addend := 0 } ]

private def swStrPrefixAtom : CodeAtom :=
  { id := swStrAtomId, debugName := "__ruststd_sw_prefix", align := 4
    bytes := wordsToBytes stringWriteStrPrefixWords
    relocs := [{ offset := 0x3c, kind := .call26, target := .sym "memcpy" false, addend := 0 }] }

private def sw124CanonAtom : CodeAtom :=
  { id := swStrAtomId, debugName := "__ruststd_string_write_str_124_canon", align := 4
    bytes := stringWriteStr124TemplateBytes
    relocs :=
      [ { offset := 0x3c, kind := .call26, target := .sym "memcpy" false, addend := 0 }
      , { offset := 0x6c, kind := .call26, target := .sym "__tpl_do_reserve_3" false, addend := 0 } ] }

private def sw132CanonAtom : CodeAtom :=
  { id := swStrAtomId, debugName := "__ruststd_string_write_str_132_canon", align := 4
    bytes := stringWriteStr132TemplateBytes
    relocs :=
      [ { offset := 0x3c, kind := .call26, target := .sym "memcpy" false, addend := 0 }
      , { offset := 0x74, kind := .call26, target := .sym "__tpl_do_reserve_5" false, addend := 0 } ] }

private theorem sw124_slice_prefix (pl : LinkPlacement) :
    CodeAtomLoaded sw124CanonAtom pl ⊢ CodeAtomRangeLoaded swStrPrefixAtom pl 0x0 0x5c :=
  CodeAtomLoaded.sliceRangeLoaded (parent := sw124CanonAtom) (sub := swStrPrefixAtom)
    (startOff := 0x0) (endOff := 0x5c) (by decide +kernel)

private theorem sw132_slice_prefix (pl : LinkPlacement) :
    CodeAtomLoaded sw132CanonAtom pl ⊢ CodeAtomRangeLoaded swStrPrefixAtom pl 0x0 0x5c :=
  CodeAtomLoaded.sliceRangeLoaded (parent := sw132CanonAtom) (sub := swStrPrefixAtom)
    (startOff := 0x0) (endOff := 0x5c) (by decide +kernel)

/-- Shared `+0x30..+0x58` memcpy + length-update + epilogue continuation for both `124` B and
    `132` B `String::write_str` templates. -/
private theorem sw_str_memcpy_epilogue_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (doReserveStackNeed : Nat)
    (rb rbCur : MachineRegs) (srcPtr curPtr : BitVec 64) (dqSrc : Dfrac)
    (curCap : Nat) (bs srcBs : List (BitVec 8)) (bOut : B) (maxReq : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hstr_nz : rb.x0 ≠ 0#64) (hstr_al : rb.x0.toNat % 8 = 0) (hstr_bnd : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hsrc_bnd : srcPtr.toNat + srcBs.length ≤ 2 ^ 64) (hsum_lt64 : bs.length + srcBs.length < 2 ^ 64)
    (hcur_pos : 0 < curCap) (hfit : bs.length + srcBs.length ≤ curCap)
    (hreg_x1 : rbCur.x1 = srcPtr) (hreg_x19 : rbCur.x19 = rb.x0)
    (hreg_x20 : rbCur.x20 = BitVec.ofNat 64 srcBs.length)
    (hreg_x21 : rbCur.x21 = BitVec.ofNat 64 bs.length)
    (hreg_sp : rbCur.sp = rb.sp - 48#64) (hcs : CalleeSavedPreservedFor .sysv rb { rbCur with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x29 := rb.x29, x30 := rb.x30, sp := rb.sp })
    (hcode : ctx ⊢ CodeAtomRangeLoaded swStrPrefixAtom pl 0x0 0x5c)
    (hven_mc : pl.veneerAt swStrPrefixAtom.id 0x3c = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs)) :
    Reaches onExit (pl.atomAddr swStrPrefixAtom.id + 0x30#64)
      (ctx ∗ regsOwn rbCur ∗ StackBelow (rb.sp - 48#64) doReserveStackNeed ∗
        ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        RustRawVecAt ops.Block 1 rb.x0 curCap curPtr bs maxReq ∗
        ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo srcPtr dqSrc srcBs ∗ ops.Heap bOut)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (48 + doReserveStackNeed) ∗
        ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0#64⌝ ∗
          RustVecU8AtPtr ops.Block rb.x0 curCap newPtr (bs ++ srcBs) maxReq ∗
          ptsTo srcPtr dqSrc srcBs ∗ ops.Heap bOut) := by
  have hsrc_toNat : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sep_apply (rawVec_carve_uninit (block := ops.Block) (extraLen := srcBs.length) hcur_pos hfit)
  refine Reaches.pure_left fun ⟨hcap_max, hptr_nz, hptr_63, hptr_al, hptr_va, hptr_64⟩ => ?_
  have hrbCur : rbCur = { rbCur with
      x1 := srcPtr, x19 := rb.x0, x20 := BitVec.ofNat 64 srcBs.length,
      x21 := BitVec.ofNat 64 bs.length, sp := rb.sp - 48#64 } := by
    cases rbCur; dsimp at hreg_x1 hreg_x19 hreg_x20 hreg_x21 hreg_sp
    subst hreg_x1 hreg_x19 hreg_x20 hreg_x21 hreg_sp; rfl
  rw [hrbCur]
  sym_steps
  have hdst_bnd := ptr_add_len_toNat_sw hfit hptr_va
  have hpre_mc :
      srcBs.length = (BitVec.ofNat 64 srcBs.length).toNat ∧
      (curPtr + BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 ∧
      srcPtr.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
    rw [hsrc_toNat]; exact ⟨rfl, hdst_bnd, hsrc_bnd⟩
  have huninit_mc : ptsToUninit (curPtr + BitVec.ofNat 64 bs.length) srcBs.length =
      ptsToUninit (curPtr + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 srcBs.length).toNat := by
    rw [hsrc_toNat]
  rw [huninit_mc]
  sym_call hmemcpy
  sym_steps
  simp only [bv64_add_ofNat_sw]
  sep_apply (rawVec_pack_append (block := ops.Block) (bs := bs) (extra := srcBs)
    hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64)
  sym_stack_free
  sym_ret
  sym_pack_post [curPtr]

/-- Shared `write_str` prologue + capacity check + fast path (`+0x00..+0x58`), delegating only
    the slow path at `+0x5c` to `hslow_cont`. -/
private theorem sw_str_body_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (doReserveStackNeed : Nat)
    (strPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hcode : ctx ⊢ CodeAtomRangeLoaded swStrPrefixAtom pl 0x0 0x5c)
    (hven_mc : pl.veneerAt swStrPrefixAtom.id 0x3c = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hslow_cont : ∀ (rb rbSlow : MachineRegs),
      rb.x0 = strPtr → rb.sp.toNat % 16 = 0 → 48 ≤ rb.sp.toNat →
      strPtr ≠ 0#64 → strPtr.toNat % 8 = 0 → strPtr.toNat + 24 ≤ 2 ^ 64 →
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 → bs.length + srcBs.length < 2 ^ 64 →
      oldCap - bs.length < srcBs.length →
      let newCap := Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)
      newCap ≤ maxReq → newCap ≤ 2 ^ 62 → ops.CanGrow b 1 1 oldCap newCap →
      rbSlow.x1 = srcPtr → rbSlow.x19 = strPtr →
      rbSlow.x20 = BitVec.ofNat 64 srcBs.length →
      rbSlow.x21 = BitVec.ofNat 64 bs.length →
      rbSlow.sp = rb.sp - 48#64 →
      CalleeSavedPreservedFor .sysv rb { rbSlow with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x29 := rb.x29, x30 := rb.x30, sp := rb.sp } →
      Reaches onExit (pl.atomAddr swStrPrefixAtom.id + 0x5c#64)
        (ctx ∗ regsOwn rbSlow ∗
          StackBelow (rb.sp - 48#64) doReserveStackNeed ∗
          ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          RustRawVecAt ops.Block 1 strPtr oldCap oldPtr bs maxReq ∗
          ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo srcPtr dqSrc srcBs ∗ ops.Heap b)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (48 + doReserveStackNeed) ∗
          ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0#64⌝ ∗
            RustVecU8AtPtr ops.Block strPtr newCap newPtr (bs ++ srcBs) maxReq ∗
            ptsTo srcPtr dqSrc srcBs ∗ ops.Heap (ops.afterGrow b 1 oldCap newCap))) :
    AbiCallOk onExit (pl.atomAddr swStrPrefixAtom.id) ctx
      (stringWriteStrPoolSpec ops doReserveStackNeed strPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stringWriteStrPoolSpec]
  refine reaches_pure_4th_sw fun ⟨hx0, hx1, hx2, hsrc_bnd, hsum_lt64, hcan⟩ => ?_
  subst hx0
  sep_apply (vecU8AtPtr_to_rawVec (block := ops.Block))
  refine Reaches.pure_left fun ⟨hstr_nz, hstr_al, hstr_bnd, hlen_le, hcap64, _, _, _⟩ => ?_
  have hsrc64 : srcBs.length < 2 ^ 64 := by omega
  have hsrc_toNat : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc64]
  have hsub_eq := bv64_sub_ofNat_sw hlen_le
  sym_stack_alloc 48; norm_regs; rw [hx1, hx2]
  sym_open_inv [RustRawVecAt] as ⟨hrv_nz, hrv_al, hrv_bnd⟩
  have hrv_p : rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64 :=
    ⟨hrv_nz, hrv_al, hrv_bnd⟩
  sym_steps
  rw [hsub_eq]
  have hpack_rv :
      (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
        RustVecBufOwn ops.Block 1 oldCap oldPtr bs maxReq) ⊢
      RustRawVecAt ops.Block 1 rb.x0 oldCap oldPtr bs maxReq :=
    pure_sepConj_intro_left hrv_p Entails.rfl
  sep_apply hpack_rv
  sym_branch hbr_hi
  · have hslow : oldCap - bs.length < srcBs.length := by
      simp only [decide_eq_true_eq] at hbr_hi
      exact (bv64_ofNat_lt_iff_sw (by omega) hsrc64).mp hbr_hi
    obtain ⟨hnew_max, hnew_62, hnew_can⟩ := hcan hslow
    simp only [optGrowU8Cap, RawVecPoolOps.afterWriteU8, hslow, ↓reduceIte]
    rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
    apply reaches_mono_regs
    · exact hslow_cont rb _ rfl hsp (by omega) hstr_nz hstr_al hstr_bnd hsrc_bnd hsum_lt64 hslow
        hnew_max hnew_62 hnew_can rfl rfl rfl rfl rfl (by constructor <;> rfl)
    · sep_perm
  · have hnslow : ¬ (oldCap - bs.length < srcBs.length) := by
      simp only [decide_eq_false_iff_not] at hbr_hi
      exact fun h => hbr_hi ((bv64_ofNat_lt_iff_sw (by omega) hsrc64).mpr h)
    have hfit_old : bs.length + srcBs.length ≤ oldCap := by omega
    simp only [optGrowU8Cap, RawVecPoolOps.afterWriteU8, hnslow, ↓reduceIte]
    sym_branch hbr_z
    · have hsz0 : srcBs.length = 0 := by
        have hz := congrArg BitVec.toNat (beq_iff_eq.mp hbr_z)
        rw [hsrc_toNat] at hz; exact hz
      have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero hsz0
      subst hnil
      sym_steps
      simp only [List.length_nil, List.append_nil, word64_readSlice16_lo_sw, word64_readSlice16_hi_sw]
      sep_apply (rawVec_to_vecU8AtPtr (block := ops.Block) hstr_bnd)
      sym_stack_free; sym_ret; sym_pack_post [oldPtr]
    · have hsrc_pos : 0 < srcBs.length := by
        have hne := beq_eq_false_iff_ne.mp hbr_z
        exact Nat.pos_of_ne_zero fun hz => hne (by rw [hz])
      rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
      apply reaches_mono_regs
      · exact sw_str_memcpy_epilogue_ok ops doReserveStackNeed rb _ srcPtr oldPtr dqSrc oldCap bs srcBs b
          maxReq hsp (by omega) hstr_nz hstr_al hstr_bnd hsrc_bnd hsum_lt64 (by omega) hfit_old
          rfl rfl rfl rfl rfl (by constructor <;> rfl) hcode hven_mc hmemcpy
      · sep_perm

private def swBranchPlacement (pl : LinkPlacement) (canonId realId : AtomId)
    (drSym : String) (drTarget : TargetRef) : LinkPlacement :=
  { atomAddr := fun id => if id == canonId then pl.atomAddr realId else pl.atomAddr id
    symAddr := fun s => if s == drSym then pl.resolveTarget drTarget 0 else pl.symAddr s
    undefWeak := fun s => if s == drSym then pl.isUndefWeakTarget drTarget else pl.undefWeak s
    gotSlot := pl.gotSlot
    veneerAt := fun id off => if id == canonId then none else pl.veneerAt id off }

/-- Byte-matched template proof for ANY `124` B 3-arg `<String as core::fmt::Write>::write_str`
    atom (covering `liballoc` and crate-emitted copies). -/
theorem string_write_str_124_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (drTarget : TargetRef) (wsAtom : CodeAtom)
    (hok : StringWriteStr124AtomOk drTarget wsAtom)
    (hven : ∀ off, pl.veneerAt wsAtom.id off = none)
    (strPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded wsAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hdo_reserve : AbiCallOk onExit (pl.resolveTarget drTarget 0) ctx
      (allocDoReservePoolSpec ops strPtr oldPtr oldCap bs b maxReq))
    (hnweak_dr : pl.isUndefWeakTarget drTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr wsAtom.id) ctx
      (stringWriteStrPoolSpec ops (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        strPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) := by
  let pl' := swBranchPlacement pl swStrAtomId wsAtom.id "__tpl_do_reserve_3" drTarget
  let f : RelocSite → RelocSite := fun r =>
    if r.offset == 0x3c then r
    else { offset := 0x6c, kind := .call26, target := .sym "__tpl_do_reserve_3" false, addend := 0 }
  have hEq : CodeAtomLoaded wsAtom pl = CodeAtomLoaded sw124CanonAtom pl' := by
    refine codeAtomLoaded_branch26_map_eq wsAtom sw124CanonAtom pl pl' f
      hok.align_eq hok.bytes_eq rfl (by rw [hok.relocs_eq]; rfl) ?_ ?_ hven (fun _ => rfl)
    · rw [hok.relocs_eq]; intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Or.inl rfl
    · rw [hok.relocs_eq]; intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp [f, pl', swBranchPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        · simpa [f, LinkPlacement.isUndefWeakTarget] using hnweak_dr
  let ops' := opsRebindPl (pl' := pl') ops
  have hcode' : ctx ⊢ CodeAtomLoaded sw124CanonAtom pl' := by rw [← hEq]; exact hcode
  have hpref : ctx ⊢ CodeAtomRangeLoaded swStrPrefixAtom pl' 0x0 0x5c :=
    Entails.trans hcode' (sw124_slice_prefix pl')
  have hven_dr : pl'.veneerAt sw124CanonAtom.id 0x6c = none := rfl
  have hmc' : AbiCallOk onExit (pl'.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs) := hmemcpy
  have hdr' : AbiCallOk onExit (pl'.symAddr "__tpl_do_reserve_3") ctx
      (allocDoReservePoolSpec ops' strPtr oldPtr oldCap bs b maxReq) := by
    simpa [pl', swBranchPlacement, ops', opsRebindPl, allocDoReservePoolSpec,
      RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hdo_reserve
  have hres := sw_str_body_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
    strPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq hpref rfl hmc'
    (fun rb rbSlow hx0 hsp hsp_b hstr_nz hstr_al hstr_bnd hsrc_bnd hsum_lt64 _ hnew_max hnew_62 hnew_can
        hrx1 hrx19 hrx20 hrx21 hrsp hcsSlow => by
      subst hx0
      have hrbSlow : rbSlow = { rbSlow with
          x1 := srcPtr, x19 := rb.x0, x20 := BitVec.ofNat 64 srcBs.length,
          x21 := BitVec.ofNat 64 bs.length, sp := rb.sp - 48#64 } := by
        cases rbSlow; dsimp at hrx1 hrx19 hrx20 hrx21 hrsp
        subst hrx1 hrx19 hrx20 hrx21 hrsp; rfl
      rw [hrbSlow]
      have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsrc_toNat : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_steps
      have hpre_dr :
          True ∧
          Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ maxReq ∧
          Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ 2 ^ 62 ∧
          ops'.CanGrow b 1 1 oldCap
            (Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat)) := by
        rw [hlen_toNat, hsrc_toNat]; exact ⟨trivial, hnew_max, hnew_62, hnew_can⟩
      sym_call hdr'
      sym_open_inv as ⟨newPtr⟩
      rw [hlen_toNat, hsrc_toNat]
      obtain ⟨h8_le, hfit_new⟩ := rawVecGrowCap_bounds_sw oldCap bs.length srcBs.length
      sym_steps
      apply reaches_mono_regs
      · exact sw_str_memcpy_epilogue_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
          rb _ srcPtr newPtr dqSrc (Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)) bs srcBs
          (ops'.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)))
          maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsrc_bnd hsum_lt64 (by omega) hfit_new
          rfl rfl rfl rfl rfl (by
            rcases hcsSlow with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
            rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h8, h9, h10, h11, h12, h13, h14, h15⟩
            exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
              rfl, rfl, h8.trans sv8, h9.trans sv9, h10.trans sv10, h11.trans sv11,
              h12.trans sv12, h13.trans sv13, h14.trans sv14, h15.trans sv15⟩)
          hpref rfl hmc'
      · sep_perm)
  simpa [pl', swBranchPlacement, swStrPrefixAtom, ops', opsRebindPl, stringWriteStrPoolSpec,
    RawVecPoolOps.CanWriteU8, RawVecPoolOps.afterWriteU8,
    RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hres

/-- Byte-matched template proof for ANY `132` B 5-arg `<String as core::fmt::Write>::write_str`
    atom (covering `libstd` and crate-emitted copies). -/
theorem string_write_str_132_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (drTarget : TargetRef) (wsAtom : CodeAtom)
    (hok : StringWriteStr132AtomOk drTarget wsAtom)
    (hven : ∀ off, pl.veneerAt wsAtom.id off = none)
    (strPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded wsAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hdo_reserve : AbiCallOk onExit (pl.resolveTarget drTarget 0) ctx
      (doReservePoolSpec ops strPtr oldPtr 1 1 oldCap bs b maxReq))
    (hnweak_dr : pl.isUndefWeakTarget drTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr wsAtom.id) ctx
      (stringWriteStrPoolSpec ops (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        strPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) := by
  let pl' := swBranchPlacement pl swStrAtomId wsAtom.id "__tpl_do_reserve_5" drTarget
  let f : RelocSite → RelocSite := fun r =>
    if r.offset == 0x3c then r
    else { offset := 0x74, kind := .call26, target := .sym "__tpl_do_reserve_5" false, addend := 0 }
  have hEq : CodeAtomLoaded wsAtom pl = CodeAtomLoaded sw132CanonAtom pl' := by
    refine codeAtomLoaded_branch26_map_eq wsAtom sw132CanonAtom pl pl' f
      hok.align_eq hok.bytes_eq rfl (by rw [hok.relocs_eq]; rfl) ?_ ?_ hven (fun _ => rfl)
    · rw [hok.relocs_eq]; intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Or.inl rfl
    · rw [hok.relocs_eq]; intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp [f, pl', swBranchPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        · simpa [f, LinkPlacement.isUndefWeakTarget] using hnweak_dr
  let ops' := opsRebindPl (pl' := pl') ops
  have hcode' : ctx ⊢ CodeAtomLoaded sw132CanonAtom pl' := by rw [← hEq]; exact hcode
  have hpref : ctx ⊢ CodeAtomRangeLoaded swStrPrefixAtom pl' 0x0 0x5c :=
    Entails.trans hcode' (sw132_slice_prefix pl')
  have hven_dr : pl'.veneerAt sw132CanonAtom.id 0x74 = none := rfl
  have hmc' : AbiCallOk onExit (pl'.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs) := hmemcpy
  have hdr' : AbiCallOk onExit (pl'.symAddr "__tpl_do_reserve_5") ctx
      (doReservePoolSpec ops' strPtr oldPtr 1 1 oldCap bs b maxReq) := by
    simpa [pl', swBranchPlacement, ops', opsRebindPl, doReservePoolSpec,
      RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hdo_reserve
  have hres := sw_str_body_ok ops' (112 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
    strPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq hpref rfl hmc'
    (fun rb rbSlow hx0 hsp hsp_b hstr_nz hstr_al hstr_bnd hsrc_bnd hsum_lt64 _ hnew_max hnew_62 hnew_can
        hrx1 hrx19 hrx20 hrx21 hrsp hcsSlow => by
      subst hx0
      have hrbSlow : rbSlow = { rbSlow with
          x1 := srcPtr, x19 := rb.x0, x20 := BitVec.ofNat 64 srcBs.length,
          x21 := BitVec.ofNat 64 bs.length, sp := rb.sp - 48#64 } := by
        cases rbSlow; dsimp at hrx1 hrx19 hrx20 hrx21 hrsp
        subst hrx1 hrx19 hrx20 hrx21 hrsp; rfl
      rw [hrbSlow]
      have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsrc_toNat : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_steps
      have hpre_dr_can :
          ops'.CanGrow b 1 1 oldCap
            (Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat)) := by
        rw [hlen_toNat, hsrc_toNat, ← rawVecGrowCap_eq_gen1_sw]; exact hnew_can
      have hpre_dr :
          True ∧ BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
          BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
          1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
          1 * Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ maxReq ∧
          1 * Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 srcBs.length).toNat) ≤ 2 ^ 62 := by
        rw [hlen_toNat, hsrc_toNat, ← rawVecGrowCap_eq_gen1_sw, Nat.one_mul]
        exact ⟨trivial, rfl, rfl, by decide, by decide, by decide, hnew_max, hnew_62⟩
      sym_call hdr'
      sym_open_inv as ⟨newPtr⟩
      rw [hlen_toNat, hsrc_toNat, ← rawVecGrowCap_eq_gen1_sw]
      obtain ⟨h8_le, hfit_new⟩ := rawVecGrowCap_bounds_sw oldCap bs.length srcBs.length
      sym_steps
      apply reaches_mono_regs
      · exact sw_str_memcpy_epilogue_ok ops' (112 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
          rb _ srcPtr newPtr dqSrc (Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)) bs srcBs
          (ops'.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (bs.length + srcBs.length)))
          maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsrc_bnd hsum_lt64 (by omega) hfit_new
          rfl rfl rfl rfl rfl (by
            rcases hcsSlow with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
            rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h8, h9, h10, h11, h12, h13, h14, h15⟩
            exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
              rfl, rfl, h8.trans sv8, h9.trans sv9, h10.trans sv10, h11.trans sv11,
              h12.trans sv12, h13.trans sv13, h14.trans sv14, h15.trans sv15⟩)
          hpref rfl hmc'
      · sep_perm)
  simpa [pl', swBranchPlacement, swStrPrefixAtom, ops', opsRebindPl, stringWriteStrPoolSpec,
    RawVecPoolOps.CanWriteU8, RawVecPoolOps.afterWriteU8,
    RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hres

/-! ## 3. `<String as core::fmt::Write>::write_char` Templates (`284` B, `272` B, `280` B) -/

private def wc284AtomId : AtomId := ⟨"__ruststd_sw_tpl", 3⟩
private def wcOolAtomId : AtomId := ⟨"__ruststd_sw_tpl", 4⟩

/-- Canonical 71-instruction (`284` B) `liballoc` `<String as core::fmt::Write>::write_char` word
    sequence (inline 3-arg `do_reserve_and_handle` at `+0x7c`). -/
@[expose] def stringWriteChar284TemplateWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32
  , 0xf9400814#32, 0xaa0003f3#32, 0x7102003f#32, 0x54000062#32
  , 0x52800035#32, 0x14000008#32, 0x7120003f#32, 0x54000062#32
  , 0x52800055#32, 0x14000004#32, 0x7140403f#32, 0x52800068#32
  , 0x9a883515#32, 0xf9400268#32, 0xcb140108#32, 0xeb0802bf#32
  , 0x540000e8#32, 0xf9400668#32, 0x7102003f#32, 0x8b140108#32
  , 0x540001a2#32, 0x39000101#32, 0x14000026#32, 0xaa1303e0#32
  , 0x2a0103f6#32, 0xaa1403e1#32, 0xaa1503e2#32, 0x94000000#32
  , 0x2a1603e1#32, 0xf9400668#32, 0x710202df#32, 0x8b140108#32
  , 0x54fffea3#32, 0x12800fe9#32, 0x7120003f#32, 0x12800fea#32
  , 0x33001429#32, 0x540000c2#32, 0x53067c2a#32, 0x39000509#32
  , 0x321a054a#32, 0x3900010a#32, 0x14000012#32, 0x12800feb#32
  , 0x53107c2c#32, 0x33062c2b#32, 0x350000ec#32, 0x530c7c2a#32
  , 0x3900050b#32, 0x39000909#32, 0x321b094a#32, 0x3900010a#32
  , 0x14000008#32, 0x53127c2c#32, 0x330c442a#32, 0x3900090b#32
  , 0x39000d09#32, 0x321c6d8b#32, 0x3900050a#32, 0x3900010b#32
  , 0x8b1402a8#32, 0x2a1f03e0#32, 0xf9000a68#32, 0xa9424ff4#32
  , 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32 ]

/-- Byte sequence of `stringWriteChar284TemplateWords` (`284` bytes). -/
@[expose] def stringWriteChar284TemplateBytes : List (BitVec 8) :=
  wordsToBytes stringWriteChar284TemplateWords

/-- Shared 61-instruction prefix (`+0x00..+0xf4`) of `272` B and `280` B out-of-line
    `String::write_char` templates. -/
@[expose] def stringWriteCharOolPrefixWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32
  , 0xf9400814#32, 0xaa0003f3#32, 0x7102003f#32, 0x54000062#32
  , 0x52800035#32, 0x14000008#32, 0x7120003f#32, 0x54000062#32
  , 0x52800055#32, 0x14000004#32, 0x7140403f#32, 0x52800068#32
  , 0x9a883515#32, 0xf9400268#32, 0xcb140108#32, 0xeb0802bf#32
  , 0x54000528#32, 0xf9400668#32, 0x7102003f#32, 0x8b140108#32
  , 0x54000062#32, 0x39000101#32, 0x1400001c#32, 0x12800fe9#32
  , 0x7120003f#32, 0x12800fea#32, 0x33001429#32, 0x540000c2#32
  , 0x53067c2a#32, 0x39000509#32, 0x321a054a#32, 0x3900010a#32
  , 0x14000012#32, 0x12800feb#32, 0x53107c2c#32, 0x33062c2b#32
  , 0x350000ec#32, 0x530c7c2a#32, 0x3900050b#32, 0x39000909#32
  , 0x321b094a#32, 0x3900010a#32, 0x14000008#32, 0x53127c2c#32
  , 0x330c442a#32, 0x3900090b#32, 0x39000d09#32, 0x321c6d8b#32
  , 0x3900050a#32, 0x3900010b#32, 0x8b1402a8#32, 0x2a1f03e0#32
  , 0xf9000a68#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32
  , 0xd65f03c0#32 ]

/-- Canonical 68-instruction (`272` B) crate-emitted `<String as core::fmt::Write>::write_char`
    word sequence (out-of-line 3-arg `do_reserve_and_handle` at `+0x104`). -/
@[expose] def stringWriteChar272TemplateWords : List (BitVec 32) :=
  stringWriteCharOolPrefixWords ++
  [ 0xaa1303e0#32, 0x2a0103f6#32, 0xaa1403e1#32, 0xaa1503e2#32
  , 0x94000000#32, 0x2a1603e1#32, 0x17ffffd2#32 ]

/-- Byte sequence of `stringWriteChar272TemplateWords` (`272` bytes). -/
@[expose] def stringWriteChar272TemplateBytes : List (BitVec 8) :=
  wordsToBytes stringWriteChar272TemplateWords

/-- Canonical 70-instruction (`280` B) crate-emitted `<String as core::fmt::Write>::write_char`
    word sequence (out-of-line 5-arg `do_reserve_and_handle` at `+0x10c`). -/
@[expose] def stringWriteChar280TemplateWords : List (BitVec 32) :=
  stringWriteCharOolPrefixWords ++
  [ 0xaa1303e0#32, 0x2a0103f6#32, 0xaa1403e1#32, 0xaa1503e2#32
  , 0x52800023#32, 0x52800024#32, 0x94000000#32, 0x2a1603e1#32
  , 0x17ffffd0#32 ]

/-- Byte sequence of `stringWriteChar280TemplateWords` (`280` bytes). -/
@[expose] def stringWriteChar280TemplateBytes : List (BitVec 8) :=
  wordsToBytes stringWriteChar280TemplateWords

/-- Structural certificate that `wcAtom` matches the `284` B `liballoc` `String::write_char` template. -/
structure StringWriteChar284AtomOk (drTarget : TargetRef) (wcAtom : CodeAtom) : Prop where
  align_eq : wcAtom.align = 4
  bytes_eq : wcAtom.bytes = stringWriteChar284TemplateBytes
  relocs_eq : wcAtom.relocs =
    [{ offset := 0x7c, kind := .call26, target := drTarget, addend := 0 }]

/-- Structural certificate that `wcAtom` matches the `272` B 3-arg `String::write_char` template. -/
structure StringWriteChar272AtomOk (drTarget : TargetRef) (wcAtom : CodeAtom) : Prop where
  align_eq : wcAtom.align = 4
  bytes_eq : wcAtom.bytes = stringWriteChar272TemplateBytes
  relocs_eq : wcAtom.relocs =
    [{ offset := 0x104, kind := .call26, target := drTarget, addend := 0 }]

/-- Structural certificate that `wcAtom` matches the `280` B 5-arg `String::write_char` template. -/
structure StringWriteChar280AtomOk (drTarget : TargetRef) (wcAtom : CodeAtom) : Prop where
  align_eq : wcAtom.align = 4
  bytes_eq : wcAtom.bytes = stringWriteChar280TemplateBytes
  relocs_eq : wcAtom.relocs =
    [{ offset := 0x10c, kind := .call26, target := drTarget, addend := 0 }]

private def wc284CanonAtom : CodeAtom :=
  { id := wc284AtomId, debugName := "__ruststd_string_write_char_284_canon", align := 4
    bytes := stringWriteChar284TemplateBytes
    relocs := [{ offset := 0x7c, kind := .call26, target := .sym "__tpl_do_reserve_3" false, addend := 0 }] }

private def wcOolPrefixAtom : CodeAtom :=
  { id := wcOolAtomId, debugName := "__ruststd_wc_ool_prefix", align := 4
    bytes := wordsToBytes stringWriteCharOolPrefixWords, relocs := [] }

private def wc272CanonAtom : CodeAtom :=
  { id := wcOolAtomId, debugName := "__ruststd_string_write_char_272_canon", align := 4
    bytes := stringWriteChar272TemplateBytes
    relocs := [{ offset := 0x104, kind := .call26, target := .sym "__tpl_do_reserve_3" false, addend := 0 }] }

private def wc280CanonAtom : CodeAtom :=
  { id := wcOolAtomId, debugName := "__ruststd_string_write_char_280_canon", align := 4
    bytes := stringWriteChar280TemplateBytes
    relocs := [{ offset := 0x10c, kind := .call26, target := .sym "__tpl_do_reserve_5" false, addend := 0 }] }

private theorem wc272_slice_prefix (pl : LinkPlacement) :
    CodeAtomLoaded wc272CanonAtom pl ⊢ CodeAtomRangeLoaded wcOolPrefixAtom pl 0x0 0xf4 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := wc272CanonAtom) (sub := wcOolPrefixAtom)
    (startOff := 0x0) (endOff := 0xf4) rfl rfl (by decide +kernel) rfl (by decide +kernel)

private theorem wc280_slice_prefix (pl : LinkPlacement) :
    CodeAtomLoaded wc280CanonAtom pl ⊢ CodeAtomRangeLoaded wcOolPrefixAtom pl 0x0 0xf4 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := wc280CanonAtom) (sub := wcOolPrefixAtom)
    (startOff := 0x0) (endOff := 0xf4) rfl rfl (by decide +kernel) rfl (by decide +kernel)

/-- Shared 1–4 byte UTF-8 write & epilogue for `wc284CanonAtom` starting at `+0x64` (1-byte) or
    `+0x94` (2/3/4-byte) once `x8 = curPtr + bs.length`, `x19 = strPtr`, `x20 = bs.length`,
    `x21 = (Pure.utf8Char c).length`, and `w1 = c.toNat`. -/
private theorem wc284_encode_finish_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (doReserveStackNeed : Nat)
    (rb rbCur : MachineRegs) (curPtr : BitVec 64) (curCap : Nat)
    (bs : List (BitVec 8)) (c : Char) (bOut : B) (maxReq : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hstr_nz : rb.x0 ≠ 0#64) (hstr_al : rb.x0.toNat % 8 = 0) (hstr_bnd : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (_hsum_lt64 : bs.length + (Pure.utf8Char c).length < 2 ^ 64)
    (hcur_pos : 0 < curCap) (hfit : bs.length + (Pure.utf8Char c).length ≤ curCap)
    (hx1 : rbCur.x1.truncate 32 = BitVec.ofNat 32 c.toNat)
    (hx8 : rbCur.x8 = curPtr + BitVec.ofNat 64 bs.length)
    (hx19 : rbCur.x19 = rb.x0) (hx20 : rbCur.x20 = BitVec.ofNat 64 bs.length)
    (hx21 : rbCur.x21 = BitVec.ofNat 64 (Pure.utf8Char c).length)
    (hsp_cur : rbCur.sp = rb.sp - 48#64)
    (hcs : CalleeSavedPreservedFor .sysv rb { rbCur with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x29 := rb.x29, x30 := rb.x30, sp := rb.sp })
    (hcode : ctx ⊢ CodeAtomLoaded wc284CanonAtom pl) :
    Reaches onExit (pl.atomAddr wc284AtomId + if c.toNat < 0x80 then 0x64#64 else 0x94#64)
      (ctx ∗ regsOwn rbCur ∗ StackBelow (rb.sp - 48#64) doReserveStackNeed ∗
        ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        RustRawVecAt ops.Block 1 rb.x0 curCap curPtr bs maxReq ∗
        ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ops.Heap bOut)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (48 + doReserveStackNeed) ∗
        ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0#64⌝ ∗
          RustVecU8AtPtr ops.Block rb.x0 curCap newPtr (bs ++ Pure.utf8Char c) maxReq ∗
          ops.Heap bOut) := by
  sep_apply (rawVec_carve_uninit (block := ops.Block) (extraLen := (Pure.utf8Char c).length) hcur_pos hfit)
  refine Reaches.pure_left fun ⟨hcap_max, hptr_nz, hptr_63, hptr_al, hptr_va, hptr_64⟩ => ?_
  have hrbCur : rbCur = { rbCur with
      x8 := curPtr + BitVec.ofNat 64 bs.length, x19 := rb.x0, x20 := BitVec.ofNat 64 bs.length,
      x21 := BitVec.ofNat 64 (Pure.utf8Char c).length, sp := rb.sp - 48#64 } := by
    cases rbCur; dsimp at hx8 hx19 hx20 hx21 hsp_cur
    subst hx8 hx19 hx20 hx21 hsp_cur; rfl
  rw [hrbCur]
  by_cases h1 : c.toNat < 0x80
  · simp only [h1, ↓reduceIte]
    have hlen1 : (Pure.utf8Char c).length = 1 := by simp [Pure.utf8Char, h1]
    rw [hlen1]
    sym_steps
    rw [utf8_byte1_eq hx1 h1]
    rw [BitVec.add_comm 1#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
    have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
      hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
    rw [hlen1] at hpack; sep_apply hpack
    sym_stack_free; sym_ret; sym_pack_post [curPtr]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c.toNat < 0x800
    · have hlen2 : (Pure.utf8Char c).length = 2 := by simp [Pure.utf8Char, h1, h2]
      rw [hlen2]; sep_rw [ptsToUninit_split2_sw (curPtr + BitVec.ofNat 64 bs.length)]
      generalize hdst : curPtr + BitVec.ofNat 64 bs.length = dstPtr
      sym_steps
      sym_branch hbr800
      · exfalso; simp only [decide_eq_true_eq] at hbr800
        have := (bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mp hbr800; omega
      · sym_steps; subst hdst
        have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
        simp only [hubfm, ↓reduceIte, ze64_trunc32_idem]
        rw [utf8_b2_lead hx1 (by omega) h2, utf8_b_low6 hx1]
        sep_rw [ptsTo_pair2_sw (curPtr + BitVec.ofNat 64 bs.length)
          (BitVec.ofNat 8 (0xc0 + c.toNat / 64)) (BitVec.ofNat 8 (0x80 + c.toNat % 64))]
        have hch2 : [BitVec.ofNat 8 (0xc0 + c.toNat / 64), BitVec.ofNat 8 (0x80 + c.toNat % 64)] =
            Pure.utf8Char c := by simp [Pure.utf8Char, h1, h2]
        rw [hch2, BitVec.add_comm 2#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
        have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
          hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
        rw [hlen2] at hpack; sep_apply hpack
        sym_stack_free; sym_ret; sym_pack_post [curPtr]
    · by_cases h3 : c.toNat < 0x10000
      · have hlen3 : (Pure.utf8Char c).length = 3 := by simp [Pure.utf8Char, h1, h2, h3]
        rw [hlen3]; sep_rw [ptsToUninit_split3_sw (curPtr + BitVec.ofNat 64 bs.length)]
        generalize hdst : curPtr + BitVec.ofNat 64 bs.length = dstPtr
        sym_steps
        sym_branch hbr800
        · sym_steps
          have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
          simp only [hubfm, ↓reduceIte]
          sym_branch hbr16
          · exfalso
            have hz := utf8_lsr16_eq_zero_iff hx1
            simp only [h3, decide_true, beq_iff_eq] at hz
            rw [bne_iff_ne] at hbr16; exact hbr16 hz
          · sym_steps; subst hdst
            simp only [ze64_trunc32_idem]
            rw [utf8_b3_lead hx1 (by omega) h3, utf8_b_mid6_6 hx1, utf8_b_low6 hx1]
            sep_rw [ptsTo_triple3_sw (curPtr + BitVec.ofNat 64 bs.length)
              (BitVec.ofNat 8 (0xe0 + c.toNat / 4096))
              (BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64))
              (BitVec.ofNat 8 (0x80 + c.toNat % 64))]
            have hch3 : [BitVec.ofNat 8 (0xe0 + c.toNat / 4096),
                BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64), BitVec.ofNat 8 (0x80 + c.toNat % 64)] =
                Pure.utf8Char c := by simp [Pure.utf8Char, h1, h2, h3]
            rw [hch3, BitVec.add_comm 3#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
            have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
              hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
            rw [hlen3] at hpack; sep_apply hpack
            sym_stack_free; sym_ret; sym_pack_post [curPtr]
        · exfalso; simp only [decide_eq_false_iff_not] at hbr800
          exact hbr800 ((bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mpr (by omega))
      · have hlen4 : (Pure.utf8Char c).length = 4 := by simp [Pure.utf8Char, h1, h2, h3]
        rw [hlen4]; sep_rw [ptsToUninit_split4_sw (curPtr + BitVec.ofNat 64 bs.length)]
        generalize hdst : curPtr + BitVec.ofNat 64 bs.length = dstPtr
        sym_steps
        sym_branch hbr800
        · sym_steps
          have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
          simp only [hubfm, ↓reduceIte]
          sym_branch hbr16
          · sym_steps; subst hdst
            rw [utf8_b4_lead hx1 (by omega), utf8_b_mid6_12 hx1, utf8_b_mid6_6 hx1, utf8_b_low6 hx1]
            sep_rw [ptsTo_quad4_sw (curPtr + BitVec.ofNat 64 bs.length)
              (BitVec.ofNat 8 (0xf0 + c.toNat / 262144))
              (BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64))
              (BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64))
              (BitVec.ofNat 8 (0x80 + c.toNat % 64))]
            have hch4 : [BitVec.ofNat 8 (0xf0 + c.toNat / 262144),
                BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64),
                BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64),
                BitVec.ofNat 8 (0x80 + c.toNat % 64)] =
                Pure.utf8Char c := by simp [Pure.utf8Char, h1, h2, h3]
            rw [hch4, BitVec.add_comm 4#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
            have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
              hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
            rw [hlen4] at hpack; sep_apply hpack
            sym_stack_free; sym_ret; sym_pack_post [curPtr]
          · exfalso
            have hz := utf8_lsr16_eq_zero_iff hx1
            simp only [h3, decide_false, beq_eq_false_iff_ne] at hz
            rw [bne_eq_false_iff_eq] at hbr16; exact hz hbr16
        · exfalso; simp only [decide_eq_false_iff_not] at hbr800
          exact hbr800 ((bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mpr (by omega))

/-- Shared `write_char` width-computation (`+0x00..+0x44`) helper proving the register `x21` equals
    `(Pure.utf8Char c).length` in all 4 UTF-8 width buckets (`1..4`). -/
private theorem char_width_cinc_eq {x : BitVec 64} {c : Char}
    (hx : x.truncate 32 = BitVec.ofNat 32 c.toNat) (h1 : ¬ c.toNat < 0x80) (h2 : ¬ c.toNat < 0x800) :
    (if decide (x.truncate 32 < 0x10000#32) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) + 1#64) =
      BitVec.ofNat 64 (Pure.utf8Char c).length := by
  have hc := char_toNat_lt_110000 c
  by_cases h3 : c.toNat < 0x10000
  · have hlt : x.truncate 32 < 0x10000#32 := by
      rw [hx, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)]; exact h3
    simp [Pure.utf8Char, h1, h2, h3, hlt]
  · have hnlt : ¬ x.truncate 32 < 0x10000#32 := by
      rw [hx, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)]; omega
    simp [Pure.utf8Char, h1, h2, h3, hnlt]

/-- Byte-matched template proof for ANY `284` B `liballoc` `<String as core::fmt::Write>::write_char`
    atom (full 1–4 byte RFC 3629 UTF-8 encoding). -/
theorem string_write_char_284_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (drTarget : TargetRef) (wcAtom : CodeAtom)
    (hok : StringWriteChar284AtomOk drTarget wcAtom)
    (hven : ∀ off, pl.veneerAt wcAtom.id off = none)
    (strPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (c : Char) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded wcAtom pl)
    (hdo_reserve : AbiCallOk onExit (pl.resolveTarget drTarget 0) ctx
      (allocDoReservePoolSpec ops strPtr oldPtr oldCap bs b maxReq))
    (hnweak_dr : pl.isUndefWeakTarget drTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr wcAtom.id) ctx
      (stringWriteCharPoolSpec ops (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        strPtr oldPtr oldCap bs c b maxReq) := by
  let pl' := swBranchPlacement pl wc284AtomId wcAtom.id "__tpl_do_reserve_3" drTarget
  let f : RelocSite → RelocSite := fun _ =>
    { offset := 0x7c, kind := .call26, target := .sym "__tpl_do_reserve_3" false, addend := 0 }
  have hEq : CodeAtomLoaded wcAtom pl = CodeAtomLoaded wc284CanonAtom pl' := by
    refine codeAtomLoaded_branch26_map_eq wcAtom wc284CanonAtom pl pl' f
      hok.align_eq hok.bytes_eq rfl (by rw [hok.relocs_eq]; rfl) ?_ ?_ hven (fun _ => rfl)
    · rw [hok.relocs_eq]; intro r hr; simp at hr; subst hr; exact Or.inl rfl
    · rw [hok.relocs_eq]; intro r hr; simp at hr; subst hr
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [f, pl', swBranchPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · simpa [f, LinkPlacement.isUndefWeakTarget] using hnweak_dr
  let ops' := opsRebindPl (pl' := pl') ops
  have hcode' : ctx ⊢ CodeAtomLoaded wc284CanonAtom pl' := by rw [← hEq]; exact hcode
  have hven_dr : pl'.veneerAt wc284CanonAtom.id 0x7c = none := rfl
  have hdr' : AbiCallOk onExit (pl'.symAddr "__tpl_do_reserve_3") ctx
      (allocDoReservePoolSpec ops' strPtr oldPtr oldCap bs b maxReq) := by
    simpa [pl', swBranchPlacement, ops', opsRebindPl, allocDoReservePoolSpec,
      RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hdo_reserve
  suffices hmain : AbiCallOk onExit (pl'.atomAddr wc284AtomId) ctx
      (stringWriteCharPoolSpec ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
        strPtr oldPtr oldCap bs c b maxReq) by
    simpa [pl', swBranchPlacement, ops', opsRebindPl, stringWriteCharPoolSpec,
      RawVecPoolOps.CanWriteU8, RawVecPoolOps.afterWriteU8,
      RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hmain
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stringWriteCharPoolSpec]
  refine reaches_pure_4th_sw fun ⟨hx0, hx1, hsum_lt64, hcan⟩ => ?_
  subst hx0
  sep_apply (vecU8AtPtr_to_rawVec (block := ops'.Block))
  refine Reaches.pure_left fun ⟨hstr_nz, hstr_al, hstr_bnd, hlen_le, hcap64, _, _, _⟩ => ?_
  have hch_len_le4 : (Pure.utf8Char c).length ≤ 4 := utf8Char_length_le4 c
  have hch_len_pos : 0 < (Pure.utf8Char c).length := utf8Char_length_pos c
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hch_toNat : (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat = (Pure.utf8Char c).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub_eq := bv64_sub_ofNat_sw hlen_le
  -- Factor the capacity check at `+0x44` once `x21 = (Pure.utf8Char c).length`
  have hAt44 : ∀ (rb44 : MachineRegs),
      48 ≤ rb.sp.toNat →
      rb44.x1.truncate 32 = BitVec.ofNat 32 c.toNat → rb44.x19 = rb.x0 →
      rb44.x20 = BitVec.ofNat 64 bs.length → rb44.x21 = BitVec.ofNat 64 (Pure.utf8Char c).length →
      rb44.sp = rb.sp - 48#64 →
      CalleeSavedPreservedFor .sysv rb { rb44 with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x29 := rb.x29, x30 := rb.x30, sp := rb.sp } →
      Reaches onExit (pl'.atomAddr wc284AtomId + 0x44#64)
        (ctx ∗ regsOwn rb44 ∗ StackBelow (rb.sp - 48#64) (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed) ∗
          ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          RustRawVecAt ops'.Block 1 rb.x0 oldCap oldPtr bs maxReq ∗
          ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ops'.Heap b)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (48 + (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)) ∗
          ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0#64⌝ ∗
            RustVecU8AtPtr ops'.Block rb.x0 (optGrowU8Cap oldCap bs.length (Pure.utf8Char c).length)
              newPtr (bs ++ Pure.utf8Char c) maxReq ∗
            ops'.Heap (ops'.afterWriteU8 b oldCap bs.length (Pure.utf8Char c).length)) := by
    intro rb44 hsp_b h44_x1 h44_x19 h44_x20 h44_x21 h44_sp h44_cs
    sym_open_inv [RustRawVecAt] as ⟨hrv_nz, hrv_al, hrv_bnd⟩
    have hrv_p : rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64 :=
      ⟨hrv_nz, hrv_al, hrv_bnd⟩
    have hrb44 : rb44 = { rb44 with
        x19 := rb.x0, x20 := BitVec.ofNat 64 bs.length,
        x21 := BitVec.ofNat 64 (Pure.utf8Char c).length, sp := rb.sp - 48#64 } := by
      cases rb44; dsimp at h44_x19 h44_x20 h44_x21 h44_sp
      subst h44_x19 h44_x20 h44_x21 h44_sp; rfl
    rw [hrb44]
    sym_steps
    rw [hsub_eq]
    have hpack_rv :
        (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          RustVecBufOwn ops'.Block 1 oldCap oldPtr bs maxReq) ⊢
        RustRawVecAt ops'.Block 1 rb.x0 oldCap oldPtr bs maxReq :=
      pure_sepConj_intro_left hrv_p Entails.rfl
    sep_apply hpack_rv
    sym_branch hbr_hi
    · have hslow : oldCap - bs.length < (Pure.utf8Char c).length := by
        simp only [decide_eq_true_eq] at hbr_hi
        exact (bv64_ofNat_lt_iff_sw (by omega) (by omega)).mp hbr_hi
      obtain ⟨hnew_max, hnew_62, hnew_can⟩ := hcan hslow
      simp only [optGrowU8Cap, RawVecPoolOps.afterWriteU8, hslow, ↓reduceIte]
      sym_steps
      have hpre_dr :
          True ∧
          Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat) ≤ maxReq ∧
          Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat) ≤ 2 ^ 62 ∧
          ops'.CanGrow b 1 1 oldCap
            (Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat)) := by
        rw [hlen_toNat, hch_toNat]; exact ⟨trivial, hnew_max, hnew_62, hnew_can⟩
      sym_call hdr'
      sym_open_inv as ⟨newPtr⟩
      rw [hlen_toNat, hch_toNat]
      obtain ⟨h8_le, hfit_new⟩ := rawVecGrowCap_bounds_sw oldCap bs.length (Pure.utf8Char c).length
      sym_open_inv [RustRawVecAt] as ⟨hnrv_nz, hnrv_al, hnrv_bnd⟩
      sym_steps
      have hpack_rv2 :
          (ptsToU64 rb.x0 .full (BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length))) ∗
            ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
            RustVecBufOwn ops'.Block 1 (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)) newPtr bs maxReq) ⊢
          RustRawVecAt ops'.Block 1 rb.x0 (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)) newPtr bs maxReq :=
        pure_sepConj_intro_left ⟨hnrv_nz, hnrv_al, hnrv_bnd⟩ Entails.rfl
      sep_apply hpack_rv2
      have htr_w22 : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb44.x1)).truncate 32 =
          BitVec.ofNat 32 c.toNat := by
        rw [trunc32_or_zero_zext64, h44_x1]
      have hx1_mov : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb44.x1)))))).truncate 32 =
          BitVec.ofNat 32 c.toNat := by
        rw [trunc32_zext64, trunc32_or_zero_zext64, trunc32_or_zero_zext64, h44_x1]
      sym_branch hbr_lo
      · have h1 : c.toNat < 0x80 := by
          simp only [decide_eq_true_eq] at hbr_lo
          have hn : ¬ (0x80#32 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb44.x1)).truncate 32) := by
            rw [BitVec.not_le]; exact hbr_lo
          have := mt (bv32_ge_iff_nat (k := 0x80) htr_w22 (by decide)).mpr hn; omega
        apply reaches_mono_regs
        · rw [show (0x64#64 : BitVec 64) = (if c.toNat < 0x80 then 0x64#64 else 0x94#64) by simp [h1]]
          exact wc284_encode_finish_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed) rb _ newPtr
            (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)) bs c
            (ops'.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)))
            maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 (by omega) hfit_new
            hx1_mov rfl rfl rfl rfl rfl (by
              rcases h44_cs with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
              rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h8', h9', h10', h11', h12', h13', h14', h15'⟩
              exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
                rfl, rfl, h8'.trans sv8, h9'.trans sv9, h10'.trans sv10, h11'.trans sv11,
                h12'.trans sv12, h13'.trans sv13, h14'.trans sv14, h15'.trans sv15⟩) hcode'
        · sep_perm
      · have h1 : ¬ c.toNat < 0x80 := by
          simp only [decide_eq_false_iff_not, BitVec.not_lt] at hbr_lo
          have := (bv32_ge_iff_nat (k := 0x80) htr_w22 (by decide)).mp hbr_lo; omega
        apply reaches_mono_regs
        · rw [show (0x94#64 : BitVec 64) = (if c.toNat < 0x80 then 0x64#64 else 0x94#64) by simp [h1]]
          exact wc284_encode_finish_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed) rb _ newPtr
            (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)) bs c
            (ops'.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)))
            maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 (by omega) hfit_new
            hx1_mov rfl rfl rfl rfl rfl (by
              rcases h44_cs with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
              rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h8', h9', h10', h11', h12', h13', h14', h15'⟩
              exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
                rfl, rfl, h8'.trans sv8, h9'.trans sv9, h10'.trans sv10, h11'.trans sv11,
                h12'.trans sv12, h13'.trans sv13, h14'.trans sv14, h15'.trans sv15⟩) hcode'
        · sep_perm
    · have hnslow : ¬ (oldCap - bs.length < (Pure.utf8Char c).length) := by
        simp only [decide_eq_false_iff_not] at hbr_hi
        exact fun h => hbr_hi ((bv64_ofNat_lt_iff_sw (by omega) (by omega)).mpr h)
      have hfit_old : bs.length + (Pure.utf8Char c).length ≤ oldCap := by omega
      simp only [optGrowU8Cap, RawVecPoolOps.afterWriteU8, hnslow, ↓reduceIte]
      sym_open_inv [RustRawVecAt] as ⟨horv_nz, horv_al, horv_bnd⟩
      sym_steps
      have hpack_rv2 :
          (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
            RustVecBufOwn ops'.Block 1 oldCap oldPtr bs maxReq) ⊢
          RustRawVecAt ops'.Block 1 rb.x0 oldCap oldPtr bs maxReq :=
        pure_sepConj_intro_left ⟨horv_nz, horv_al, horv_bnd⟩ Entails.rfl
      sep_apply hpack_rv2
      sym_branch hbr_hs
      · have h1 : ¬ c.toNat < 0x80 := by
          simp only [decide_eq_true_eq] at hbr_hs
          have := (bv32_ge_iff_nat (k := 0x80) h44_x1 (by decide)).mp hbr_hs; omega
        apply reaches_mono_regs
        · rw [show (0x94#64 : BitVec 64) = (if c.toNat < 0x80 then 0x64#64 else 0x94#64) by simp [h1]]
          exact wc284_encode_finish_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed) rb _ oldPtr
            oldCap bs c b maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 (by omega) hfit_old
            h44_x1 rfl rfl rfl rfl rfl (by
              rcases h44_cs with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
              exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
                rfl, rfl, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩) hcode'
        · sep_perm
      · have h1 : c.toNat < 0x80 := by
          simp only [decide_eq_false_iff_not] at hbr_hs
          have := mt (bv32_ge_iff_nat (k := 0x80) h44_x1 (by decide)).mpr hbr_hs; omega
        apply reaches_mono_regs
        · rw [show (0x64#64 : BitVec 64) = (if c.toNat < 0x80 then 0x64#64 else 0x94#64) by simp [h1]]
          exact wc284_encode_finish_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed) rb _ oldPtr
            oldCap bs c b maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 (by omega) hfit_old
            h44_x1 rfl rfl rfl rfl rfl (by
              rcases h44_cs with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
              exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
                rfl, rfl, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩) hcode'
        · sep_perm
  -- Prologue + width computation (`+0x00..+0x44`) dispatching directly into `hAt44`
  sym_stack_alloc 48; norm_regs; sym_steps
  sym_branch hbr80
  · have h1 : ¬ c.toNat < 0x80 := by
      simp only [decide_eq_true_eq] at hbr80
      have := (bv32_ge_iff_nat (k := 0x80) hx1 (by decide)).mp hbr80; omega
    sym_steps
    sym_branch hbr800
    · have h2 : ¬ c.toNat < 0x800 := by
        simp only [decide_eq_true_eq] at hbr800
        have := (bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mp hbr800; omega
      sym_steps
      rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
      apply reaches_mono_regs
      · exact hAt44 _ (by omega) hx1 rfl rfl (char_width_cinc_eq hx1 h1 h2) rfl (by constructor <;> rfl)
      · sep_perm
    · have h2 : c.toNat < 0x800 := by
        simp only [decide_eq_false_iff_not] at hbr800
        have := mt (bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mpr hbr800; omega
      sym_steps
      have hw2 : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = BitVec.ofNat 64 (Pure.utf8Char c).length := by
        simp [Pure.utf8Char, h1, h2]
      rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
      apply reaches_mono_regs
      · exact hAt44 _ (by omega) hx1 rfl rfl hw2 rfl (by constructor <;> rfl)
      · sep_perm
  · have h1 : c.toNat < 0x80 := by
      simp only [decide_eq_false_iff_not] at hbr80
      have := mt (bv32_ge_iff_nat (k := 0x80) hx1 (by decide)).mpr hbr80; omega
    sym_steps
    have hw1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = BitVec.ofNat 64 (Pure.utf8Char c).length := by
      simp [Pure.utf8Char, h1]
    rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
    apply reaches_mono_regs
    · exact hAt44 _ (by omega) hx1 rfl rfl hw1 rfl (by constructor <;> rfl)
    · sep_perm

/-- Shared `+0x54..+0xf0` UTF-8 encoder & epilogue for BOTH `272` B and `280` B out-of-line
    `String::write_char` templates (full 1–4 byte RFC 3629 UTF-8). -/
private theorem wcOol_encode_at54_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (doReserveStackNeed : Nat)
    (rb rbCur : MachineRegs) (curPtr : BitVec 64) (curCap : Nat)
    (bs : List (BitVec 8)) (c : Char) (bOut : B) (maxReq : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hstr_nz : rb.x0 ≠ 0#64) (hstr_al : rb.x0.toNat % 8 = 0) (hstr_bnd : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (_hsum_lt64 : bs.length + (Pure.utf8Char c).length < 2 ^ 64)
    (hcur_pos : 0 < curCap) (hfit : bs.length + (Pure.utf8Char c).length ≤ curCap)
    (hx1 : rbCur.x1.truncate 32 = BitVec.ofNat 32 c.toNat)
    (hx19 : rbCur.x19 = rb.x0) (hx20 : rbCur.x20 = BitVec.ofNat 64 bs.length)
    (hx21 : rbCur.x21 = BitVec.ofNat 64 (Pure.utf8Char c).length)
    (hsp_cur : rbCur.sp = rb.sp - 48#64)
    (hcs : CalleeSavedPreservedFor .sysv rb { rbCur with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x29 := rb.x29, x30 := rb.x30, sp := rb.sp })
    (hcode : ctx ⊢ CodeAtomRangeLoaded wcOolPrefixAtom pl 0x0 0xf4) :
    Reaches onExit (pl.atomAddr wcOolAtomId + 0x54#64)
      (ctx ∗ regsOwn rbCur ∗ StackBelow (rb.sp - 48#64) doReserveStackNeed ∗
        ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        RustRawVecAt ops.Block 1 rb.x0 curCap curPtr bs maxReq ∗
        ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ops.Heap bOut)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (48 + doReserveStackNeed) ∗
        ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0#64⌝ ∗
          RustVecU8AtPtr ops.Block rb.x0 curCap newPtr (bs ++ Pure.utf8Char c) maxReq ∗
          ops.Heap bOut) := by
  sep_apply (rawVec_carve_uninit (block := ops.Block) (extraLen := (Pure.utf8Char c).length) hcur_pos hfit)
  refine Reaches.pure_left fun ⟨hcap_max, hptr_nz, hptr_63, hptr_al, hptr_va, hptr_64⟩ => ?_
  have hrbCur : rbCur = { rbCur with
      x19 := rb.x0, x20 := BitVec.ofNat 64 bs.length,
      x21 := BitVec.ofNat 64 (Pure.utf8Char c).length, sp := rb.sp - 48#64 } := by
    cases rbCur; dsimp at hx19 hx20 hx21 hsp_cur
    subst hx19 hx20 hx21 hsp_cur; rfl
  rw [hrbCur]
  sym_steps
  sym_branch hbr80
  · have h1 : ¬ c.toNat < 0x80 := by
      simp only [decide_eq_true_eq] at hbr80
      have := (bv32_ge_iff_nat (k := 0x80) hx1 (by decide)).mp hbr80; omega
    by_cases h2 : c.toNat < 0x800
    · have hlen2 : (Pure.utf8Char c).length = 2 := by simp [Pure.utf8Char, h1, h2]
      rw [hlen2]; sep_rw [ptsToUninit_split2_sw (curPtr + BitVec.ofNat 64 bs.length)]
      generalize hdst : curPtr + BitVec.ofNat 64 bs.length = dstPtr
      sym_steps
      sym_branch hbr800
      · exfalso; simp only [decide_eq_true_eq] at hbr800
        have := (bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mp hbr800; omega
      · sym_steps; subst hdst
        have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
        simp only [hubfm, ↓reduceIte, ze64_trunc32_idem]
        rw [utf8_b2_lead hx1 (by omega) h2, utf8_b_low6 hx1]
        sep_rw [ptsTo_pair2_sw (curPtr + BitVec.ofNat 64 bs.length)
          (BitVec.ofNat 8 (0xc0 + c.toNat / 64)) (BitVec.ofNat 8 (0x80 + c.toNat % 64))]
        have hch2 : [BitVec.ofNat 8 (0xc0 + c.toNat / 64), BitVec.ofNat 8 (0x80 + c.toNat % 64)] =
            Pure.utf8Char c := by simp [Pure.utf8Char, h1, h2]
        rw [hch2, BitVec.add_comm 2#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
        have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
          hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
        rw [hlen2] at hpack; sep_apply hpack
        sym_stack_free; sym_ret; sym_pack_post [curPtr]
    · by_cases h3 : c.toNat < 0x10000
      · have hlen3 : (Pure.utf8Char c).length = 3 := by simp [Pure.utf8Char, h1, h2, h3]
        rw [hlen3]; sep_rw [ptsToUninit_split3_sw (curPtr + BitVec.ofNat 64 bs.length)]
        generalize hdst : curPtr + BitVec.ofNat 64 bs.length = dstPtr
        sym_steps
        sym_branch hbr800
        · sym_steps
          have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
          simp only [hubfm, ↓reduceIte]
          sym_branch hbr16
          · exfalso
            have hz := utf8_lsr16_eq_zero_iff hx1
            simp only [h3, decide_true, beq_iff_eq] at hz
            rw [bne_iff_ne] at hbr16; exact hbr16 hz
          · sym_steps; subst hdst
            simp only [ze64_trunc32_idem]
            rw [utf8_b3_lead hx1 (by omega) h3, utf8_b_mid6_6 hx1, utf8_b_low6 hx1]
            sep_rw [ptsTo_triple3_sw (curPtr + BitVec.ofNat 64 bs.length)
              (BitVec.ofNat 8 (0xe0 + c.toNat / 4096))
              (BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64))
              (BitVec.ofNat 8 (0x80 + c.toNat % 64))]
            have hch3 : [BitVec.ofNat 8 (0xe0 + c.toNat / 4096),
                BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64), BitVec.ofNat 8 (0x80 + c.toNat % 64)] =
                Pure.utf8Char c := by simp [Pure.utf8Char, h1, h2, h3]
            rw [hch3, BitVec.add_comm 3#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
            have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
              hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
            rw [hlen3] at hpack; sep_apply hpack
            sym_stack_free; sym_ret; sym_pack_post [curPtr]
        · exfalso; simp only [decide_eq_false_iff_not] at hbr800
          exact hbr800 ((bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mpr (by omega))
      · have hlen4 : (Pure.utf8Char c).length = 4 := by simp [Pure.utf8Char, h1, h2, h3]
        rw [hlen4]; sep_rw [ptsToUninit_split4_sw (curPtr + BitVec.ofNat 64 bs.length)]
        generalize hdst : curPtr + BitVec.ofNat 64 bs.length = dstPtr
        sym_steps
        sym_branch hbr800
        · sym_steps
          have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
          simp only [hubfm, ↓reduceIte]
          sym_branch hbr16
          · sym_steps; subst hdst
            rw [utf8_b4_lead hx1 (by omega), utf8_b_mid6_12 hx1, utf8_b_mid6_6 hx1, utf8_b_low6 hx1]
            sep_rw [ptsTo_quad4_sw (curPtr + BitVec.ofNat 64 bs.length)
              (BitVec.ofNat 8 (0xf0 + c.toNat / 262144))
              (BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64))
              (BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64))
              (BitVec.ofNat 8 (0x80 + c.toNat % 64))]
            have hch4 : [BitVec.ofNat 8 (0xf0 + c.toNat / 262144),
                BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64),
                BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64),
                BitVec.ofNat 8 (0x80 + c.toNat % 64)] =
                Pure.utf8Char c := by simp [Pure.utf8Char, h1, h2, h3]
            rw [hch4, BitVec.add_comm 4#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
            have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
              hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
            rw [hlen4] at hpack; sep_apply hpack
            sym_stack_free; sym_ret; sym_pack_post [curPtr]
          · exfalso
            have hz := utf8_lsr16_eq_zero_iff hx1
            simp only [h3, decide_false, beq_eq_false_iff_ne] at hz
            rw [bne_eq_false_iff_eq] at hbr16; exact hz hbr16
        · exfalso; simp only [decide_eq_false_iff_not] at hbr800
          exact hbr800 ((bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mpr (by omega))
  · have h1 : c.toNat < 0x80 := by
      simp only [decide_eq_false_iff_not] at hbr80
      have := mt (bv32_ge_iff_nat (k := 0x80) hx1 (by decide)).mpr hbr80; omega
    have hlen1 : (Pure.utf8Char c).length = 1 := by simp [Pure.utf8Char, h1]
    rw [hlen1]; sym_steps
    rw [utf8_byte1_eq hx1 h1, BitVec.add_comm 1#64, bv64_add_ofNat_sw, mov_wzr_eq_zero_sw]
    have hpack := rawVec_pack_append (block := ops.Block) (bs := bs) (extra := Pure.utf8Char c)
      hstr_nz hstr_al hstr_bnd hcur_pos hfit hcap_max hptr_nz hptr_63 hptr_al hptr_va hptr_64
    rw [hlen1] at hpack; sep_apply hpack
    sym_stack_free; sym_ret; sym_pack_post [curPtr]

/-- Shared out-of-line `write_char` prologue, width computation, capacity check, and fast path
    (`+0x00..+0xf0`), delegating only the slow path at `+0xf4` to `hslow_cont`. -/
private theorem wcOol_body_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (doReserveStackNeed : Nat)
    (strPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (c : Char) (b : B)
    (maxReq : Nat)
    (hcode : ctx ⊢ CodeAtomRangeLoaded wcOolPrefixAtom pl 0x0 0xf4)
    (hslow_cont : ∀ (rb rbSlow : MachineRegs),
      rb.x0 = strPtr → rb.sp.toNat % 16 = 0 → 48 ≤ rb.sp.toNat →
      strPtr ≠ 0#64 → strPtr.toNat % 8 = 0 → strPtr.toNat + 24 ≤ 2 ^ 64 →
      bs.length + (Pure.utf8Char c).length < 2 ^ 64 →
      rbSlow.x1.truncate 32 = BitVec.ofNat 32 c.toNat →
      rbSlow.x19 = strPtr → rbSlow.x20 = BitVec.ofNat 64 bs.length →
      rbSlow.x21 = BitVec.ofNat 64 (Pure.utf8Char c).length → rbSlow.sp = rb.sp - 48#64 →
      CalleeSavedPreservedFor .sysv rb { rbSlow with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x29 := rb.x29, x30 := rb.x30, sp := rb.sp } →
      let newCap := Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)
      newCap ≤ maxReq → newCap ≤ 2 ^ 62 → ops.CanGrow b 1 1 oldCap newCap →
      Reaches onExit (pl.atomAddr wcOolAtomId + 0xf4#64)
        (ctx ∗ regsOwn rbSlow ∗ StackBelow (rb.sp - 48#64) doReserveStackNeed ∗
          ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          RustRawVecAt ops.Block 1 strPtr oldCap oldPtr bs maxReq ∗
          ptsToU64 (strPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ops.Heap b)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (48 + doReserveStackNeed) ∗
          ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0#64⌝ ∗
            RustVecU8AtPtr ops.Block strPtr newCap newPtr (bs ++ Pure.utf8Char c) maxReq ∗
            ops.Heap (ops.afterGrow b 1 oldCap newCap))) :
    AbiCallOk onExit (pl.atomAddr wcOolAtomId) ctx
      (stringWriteCharPoolSpec ops doReserveStackNeed strPtr oldPtr oldCap bs c b maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stringWriteCharPoolSpec]
  refine reaches_pure_4th_sw fun ⟨hx0, hx1, hsum_lt64, hcan⟩ => ?_
  subst hx0
  sep_apply (vecU8AtPtr_to_rawVec (block := ops.Block))
  refine Reaches.pure_left fun ⟨hstr_nz, hstr_al, hstr_bnd, hlen_le, hcap64, _, _, _⟩ => ?_
  have hch_len_pos : 0 < (Pure.utf8Char c).length := utf8Char_length_pos c
  have hsub_eq := bv64_sub_ofNat_sw hlen_le
  have hAt44 : ∀ (rb44 : MachineRegs),
      48 ≤ rb.sp.toNat →
      rb44.x1.truncate 32 = BitVec.ofNat 32 c.toNat → rb44.x19 = rb.x0 →
      rb44.x20 = BitVec.ofNat 64 bs.length → rb44.x21 = BitVec.ofNat 64 (Pure.utf8Char c).length →
      rb44.sp = rb.sp - 48#64 →
      CalleeSavedPreservedFor .sysv rb { rb44 with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x29 := rb.x29, x30 := rb.x30, sp := rb.sp } →
      Reaches onExit (pl.atomAddr wcOolAtomId + 0x44#64)
        (ctx ∗ regsOwn rb44 ∗ StackBelow (rb.sp - 48#64) doReserveStackNeed ∗
          ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          RustRawVecAt ops.Block 1 rb.x0 oldCap oldPtr bs maxReq ∗
          ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ops.Heap b)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (48 + doReserveStackNeed) ∗
          ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0#64⌝ ∗
            RustVecU8AtPtr ops.Block rb.x0 (optGrowU8Cap oldCap bs.length (Pure.utf8Char c).length)
              newPtr (bs ++ Pure.utf8Char c) maxReq ∗
            ops.Heap (ops.afterWriteU8 b oldCap bs.length (Pure.utf8Char c).length)) := by
    intro rb44 hsp_b h44_x1 h44_x19 h44_x20 h44_x21 h44_sp h44_cs
    sym_open_inv [RustRawVecAt] as ⟨hrv_nz, hrv_al, hrv_bnd⟩
    have hrb44 : rb44 = { rb44 with
        x19 := rb.x0, x20 := BitVec.ofNat 64 bs.length,
        x21 := BitVec.ofNat 64 (Pure.utf8Char c).length, sp := rb.sp - 48#64 } := by
      cases rb44; dsimp at h44_x19 h44_x20 h44_x21 h44_sp
      subst h44_x19 h44_x20 h44_x21 h44_sp; rfl
    rw [hrb44]; sym_steps; rw [hsub_eq]
    have hpack_rv :
        (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          RustVecBufOwn ops.Block 1 oldCap oldPtr bs maxReq) ⊢
        RustRawVecAt ops.Block 1 rb.x0 oldCap oldPtr bs maxReq :=
      pure_sepConj_intro_left ⟨hrv_nz, hrv_al, hrv_bnd⟩ Entails.rfl
    sep_apply hpack_rv
    sym_branch hbr_hi
    · have hslow : oldCap - bs.length < (Pure.utf8Char c).length := by
        simp only [decide_eq_true_eq] at hbr_hi
        exact (bv64_ofNat_lt_iff_sw (by omega) (by omega)).mp hbr_hi
      obtain ⟨hnew_max, hnew_62, hnew_can⟩ := hcan hslow
      simp only [optGrowU8Cap, RawVecPoolOps.afterWriteU8, hslow, ↓reduceIte]
      apply reaches_mono_regs
      · exact hslow_cont rb _ rfl hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64
          h44_x1 rfl rfl rfl rfl (by
            rcases h44_cs with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
            exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
              rfl, rfl, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩) hnew_max hnew_62 hnew_can
      · sep_perm
    · have hnslow : ¬ (oldCap - bs.length < (Pure.utf8Char c).length) := by
        simp only [decide_eq_false_iff_not] at hbr_hi
        exact fun h => hbr_hi ((bv64_ofNat_lt_iff_sw (by omega) (by omega)).mpr h)
      have hfit_old : bs.length + (Pure.utf8Char c).length ≤ oldCap := by omega
      simp only [optGrowU8Cap, RawVecPoolOps.afterWriteU8, hnslow, ↓reduceIte]
      apply reaches_mono_regs
      · exact wcOol_encode_at54_ok ops doReserveStackNeed rb _ oldPtr oldCap bs c b maxReq hsp hsp_b
          hstr_nz hstr_al hstr_bnd hsum_lt64 (by omega) hfit_old h44_x1 rfl rfl rfl rfl (by
            rcases h44_cs with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
            exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
              rfl, rfl, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩) hcode
      · sep_perm
  sym_stack_alloc 48; norm_regs; sym_steps
  sym_branch hbr80
  · have h1 : ¬ c.toNat < 0x80 := by
      simp only [decide_eq_true_eq] at hbr80
      have := (bv32_ge_iff_nat (k := 0x80) hx1 (by decide)).mp hbr80; omega
    sym_steps
    sym_branch hbr800
    · have h2 : ¬ c.toNat < 0x800 := by
        simp only [decide_eq_true_eq] at hbr800
        have := (bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mp hbr800; omega
      sym_steps
      rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
      apply reaches_mono_regs
      · exact hAt44 _ (by omega) hx1 rfl rfl (char_width_cinc_eq hx1 h1 h2) rfl (by constructor <;> rfl)
      · sep_perm
    · have h2 : c.toNat < 0x800 := by
        simp only [decide_eq_false_iff_not] at hbr800
        have := mt (bv32_ge_iff_nat (k := 0x800) hx1 (by decide)).mpr hbr800; omega
      sym_steps
      rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
      apply reaches_mono_regs
      · exact hAt44 _ (by omega) hx1 rfl rfl (by simp [Pure.utf8Char, h1, h2]) rfl (by constructor <;> rfl)
      · sep_perm
  · have h1 : c.toNat < 0x80 := by
      simp only [decide_eq_false_iff_not] at hbr80
      have := mt (bv32_ge_iff_nat (k := 0x80) hx1 (by decide)).mpr hbr80; omega
    sym_steps
    rw [sp_sub48_add16_add16, Nat.add_sub_cancel_left]
    apply reaches_mono_regs
    · exact hAt44 _ (by omega) hx1 rfl rfl (by simp [Pure.utf8Char, h1]) rfl (by constructor <;> rfl)
    · sep_perm

/-- Byte-matched template proof for ANY `272` B 3-arg `<String as core::fmt::Write>::write_char`
    atom (full 1–4 byte RFC 3629 UTF-8 encoding). -/
theorem string_write_char_272_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (drTarget : TargetRef) (wcAtom : CodeAtom)
    (hok : StringWriteChar272AtomOk drTarget wcAtom)
    (hven : ∀ off, pl.veneerAt wcAtom.id off = none)
    (strPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (c : Char) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded wcAtom pl)
    (hdo_reserve : AbiCallOk onExit (pl.resolveTarget drTarget 0) ctx
      (allocDoReservePoolSpec ops strPtr oldPtr oldCap bs b maxReq))
    (hnweak_dr : pl.isUndefWeakTarget drTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr wcAtom.id) ctx
      (stringWriteCharPoolSpec ops (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        strPtr oldPtr oldCap bs c b maxReq) := by
  let pl' := swBranchPlacement pl wcOolAtomId wcAtom.id "__tpl_do_reserve_3" drTarget
  let f : RelocSite → RelocSite := fun _ =>
    { offset := 0x104, kind := .call26, target := .sym "__tpl_do_reserve_3" false, addend := 0 }
  have hEq : CodeAtomLoaded wcAtom pl = CodeAtomLoaded wc272CanonAtom pl' := by
    refine codeAtomLoaded_branch26_map_eq wcAtom wc272CanonAtom pl pl' f
      hok.align_eq hok.bytes_eq rfl (by rw [hok.relocs_eq]; rfl) ?_ ?_ hven (fun _ => rfl)
    · rw [hok.relocs_eq]; intro r hr; simp at hr; subst hr; exact Or.inl rfl
    · rw [hok.relocs_eq]; intro r hr; simp at hr; subst hr
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [f, pl', swBranchPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · simpa [f, LinkPlacement.isUndefWeakTarget] using hnweak_dr
  let ops' := opsRebindPl (pl' := pl') ops
  have hcode' : ctx ⊢ CodeAtomLoaded wc272CanonAtom pl' := by rw [← hEq]; exact hcode
  have hpref : ctx ⊢ CodeAtomRangeLoaded wcOolPrefixAtom pl' 0x0 0xf4 :=
    Entails.trans hcode' (wc272_slice_prefix pl')
  have hven_dr : pl'.veneerAt wc272CanonAtom.id 0x104 = none := rfl
  have hdr' : AbiCallOk onExit (pl'.symAddr "__tpl_do_reserve_3") ctx
      (allocDoReservePoolSpec ops' strPtr oldPtr oldCap bs b maxReq) := by
    simpa [pl', swBranchPlacement, ops', opsRebindPl, allocDoReservePoolSpec,
      RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hdo_reserve
  have hres := wcOol_body_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
    strPtr oldPtr oldCap bs c b maxReq hpref
    (fun rb rbSlow hx0 hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 hx1 hx19 hx20 hx21 hsp_s hcs_s
         hnew_max hnew_62 hnew_can => by
      subst hx0
      have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hch_toNat : (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat = (Pure.utf8Char c).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hrbSlow : rbSlow = { rbSlow with
          x19 := rb.x0, x20 := BitVec.ofNat 64 bs.length,
          x21 := BitVec.ofNat 64 (Pure.utf8Char c).length, sp := rb.sp - 48#64 } := by
        cases rbSlow; dsimp at hx19 hx20 hx21 hsp_s
        subst hx19 hx20 hx21 hsp_s; rfl
      rw [hrbSlow]; sym_steps
      have hpre_dr :
          True ∧
          Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat) ≤ maxReq ∧
          Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat) ≤ 2 ^ 62 ∧
          ops'.CanGrow b 1 1 oldCap
            (Pure.rawVecGrowCap oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat)) := by
        rw [hlen_toNat, hch_toNat]; exact ⟨trivial, hnew_max, hnew_62, hnew_can⟩
      sym_call hdr'; sym_open_inv as ⟨newPtr⟩
      rw [hlen_toNat, hch_toNat]
      obtain ⟨h8_le, hfit_new⟩ := rawVecGrowCap_bounds_sw oldCap bs.length (Pure.utf8Char c).length
      sym_steps
      have hx1_m : (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rbSlow.x1)))))).truncate 32 =
          BitVec.ofNat 32 c.toNat := by
        rw [trunc32_zext64, trunc32_or_zero_zext64', trunc32_or_zero_zext64', hx1]
      apply reaches_mono_regs
      · exact wcOol_encode_at54_ok ops' (96 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
          rb _ newPtr (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)) bs c
          (ops'.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)))
          maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 (by omega) hfit_new
          hx1_m rfl rfl rfl rfl (by
            rcases hcs_s with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
            rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h8', h9', h10', h11', h12', h13', h14', h15'⟩
            exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
              rfl, rfl, h8'.trans sv8, h9'.trans sv9, h10'.trans sv10, h11'.trans sv11,
              h12'.trans sv12, h13'.trans sv13, h14'.trans sv14, h15'.trans sv15⟩) hpref
      · sep_perm)
  simpa [pl', swBranchPlacement, ops', opsRebindPl, stringWriteCharPoolSpec,
    RawVecPoolOps.CanWriteU8, RawVecPoolOps.afterWriteU8,
    RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hres

/-- Byte-matched template proof for ANY `280` B 5-arg `<String as core::fmt::Write>::write_char`
    atom (full 1–4 byte RFC 3629 UTF-8 encoding). -/
theorem string_write_char_280_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (drTarget : TargetRef) (wcAtom : CodeAtom)
    (hok : StringWriteChar280AtomOk drTarget wcAtom)
    (hven : ∀ off, pl.veneerAt wcAtom.id off = none)
    (strPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (c : Char) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded wcAtom pl)
    (hdo_reserve : AbiCallOk onExit (pl.resolveTarget drTarget 0) ctx
      (doReservePoolSpec ops strPtr oldPtr 1 1 oldCap bs b maxReq))
    (hnweak_dr : pl.isUndefWeakTarget drTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr wcAtom.id) ctx
      (stringWriteCharPoolSpec ops (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        strPtr oldPtr oldCap bs c b maxReq) := by
  let pl' := swBranchPlacement pl wcOolAtomId wcAtom.id "__tpl_do_reserve_5" drTarget
  let f : RelocSite → RelocSite := fun _ =>
    { offset := 0x10c, kind := .call26, target := .sym "__tpl_do_reserve_5" false, addend := 0 }
  have hEq : CodeAtomLoaded wcAtom pl = CodeAtomLoaded wc280CanonAtom pl' := by
    refine codeAtomLoaded_branch26_map_eq wcAtom wc280CanonAtom pl pl' f
      hok.align_eq hok.bytes_eq rfl (by rw [hok.relocs_eq]; rfl) ?_ ?_ hven (fun _ => rfl)
    · rw [hok.relocs_eq]; intro r hr; simp at hr; subst hr; exact Or.inl rfl
    · rw [hok.relocs_eq]; intro r hr; simp at hr; subst hr
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [f, pl', swBranchPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · simpa [f, LinkPlacement.isUndefWeakTarget] using hnweak_dr
  let ops' := opsRebindPl (pl' := pl') ops
  have hcode' : ctx ⊢ CodeAtomLoaded wc280CanonAtom pl' := by rw [← hEq]; exact hcode
  have hpref : ctx ⊢ CodeAtomRangeLoaded wcOolPrefixAtom pl' 0x0 0xf4 :=
    Entails.trans hcode' (wc280_slice_prefix pl')
  have hven_dr : pl'.veneerAt wc280CanonAtom.id 0x10c = none := rfl
  have hdr' : AbiCallOk onExit (pl'.symAddr "__tpl_do_reserve_5") ctx
      (doReservePoolSpec ops' strPtr oldPtr 1 1 oldCap bs b maxReq) := by
    simpa [pl', swBranchPlacement, ops', opsRebindPl, doReservePoolSpec,
      RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hdo_reserve
  have hres := wcOol_body_ok ops' (112 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
    strPtr oldPtr oldCap bs c b maxReq hpref
    (fun rb rbSlow hx0 hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 hx1 hx19 hx20 hx21 hsp_s hcs_s
         hnew_max hnew_62 hnew_can => by
      subst hx0
      have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hch_toNat : (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat = (Pure.utf8Char c).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hrbSlow : rbSlow = { rbSlow with
          x19 := rb.x0, x20 := BitVec.ofNat 64 bs.length,
          x21 := BitVec.ofNat 64 (Pure.utf8Char c).length, sp := rb.sp - 48#64 } := by
        cases rbSlow; dsimp at hx19 hx20 hx21 hsp_s
        subst hx19 hx20 hx21 hsp_s; rfl
      rw [hrbSlow]; sym_steps
      have hpre_dr_can :
          ops'.CanGrow b 1 1 oldCap
            (Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat)) := by
        rw [hlen_toNat, hch_toNat, ← rawVecGrowCap_eq_gen1_sw]; exact hnew_can
      have hpre_dr :
          True ∧ BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
          BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
          1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
          1 * Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat) ≤ maxReq ∧
          1 * Pure.rawVecGrowCapGen 1 oldCap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 (Pure.utf8Char c).length).toNat) ≤ 2 ^ 62 := by
        rw [hlen_toNat, hch_toNat, ← rawVecGrowCap_eq_gen1_sw, Nat.one_mul]
        exact ⟨trivial, rfl, rfl, by decide, by decide, by decide, hnew_max, hnew_62⟩
      sym_call hdr'; sym_open_inv as ⟨newPtr⟩
      rw [hlen_toNat, hch_toNat, ← rawVecGrowCap_eq_gen1_sw]
      obtain ⟨h8_le, hfit_new⟩ := rawVecGrowCap_bounds_sw oldCap bs.length (Pure.utf8Char c).length
      sym_steps
      have hx1_m : (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rbSlow.x1)))))).truncate 32 =
          BitVec.ofNat 32 c.toNat := by
        rw [trunc32_zext64, trunc32_or_zero_zext64', trunc32_or_zero_zext64', hx1]
      apply reaches_mono_regs
      · exact wcOol_encode_at54_ok ops' (112 + Nat.max ops'.allocStackNeed ops'.reallocStackNeed)
          rb _ newPtr (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)) bs c
          (ops'.afterGrow b 1 oldCap (Pure.rawVecGrowCap oldCap (bs.length + (Pure.utf8Char c).length)))
          maxReq hsp hsp_b hstr_nz hstr_al hstr_bnd hsum_lt64 (by omega) hfit_new
          hx1_m rfl rfl rfl rfl (by
            rcases hcs_s with ⟨_, _, _, _, s23, s24, s25, s26, s27, s28, _, _, sv8, sv9, sv10, sv11, sv12, sv13, sv14, sv15⟩
            rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h8', h9', h10', h11', h12', h13', h14', h15'⟩
            exact ⟨rfl, rfl, rfl, rfl, s23, s24, s25, s26, s27, s28,
              rfl, rfl, h8'.trans sv8, h9'.trans sv9, h10'.trans sv10, h11'.trans sv11,
              h12'.trans sv12, h13'.trans sv13, h14'.trans sv14, h15'.trans sv15⟩) hpref
      · sep_perm)
  simpa [pl', swBranchPlacement, ops', opsRebindPl, stringWriteCharPoolSpec,
    RawVecPoolOps.CanWriteU8, RawVecPoolOps.afterWriteU8,
    RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow] using hres

/-! ## 4. `<String as core::fmt::Write>::write_fmt` Template (`20` B) -/

/-- Canonical 5-instruction (`20` B) `<String as core::fmt::Write>::write_fmt` word sequence:
    `mov x3, x2; mov x2, x1; adrp x1, vtable; add x1, x1, :lo12:vtable; b core::fmt::write`. -/
@[expose] def stringWriteFmt20TemplateWords : List (BitVec 32) :=
  [0xaa0203e3#32, 0xaa0103e2#32, 0x90000001#32, 0x91000021#32, 0x14000000#32]

/-- Byte sequence of `stringWriteFmt20TemplateWords` (`20` bytes). -/
@[expose] def stringWriteFmt20TemplateBytes : List (BitVec 8) :=
  wordsToBytes stringWriteFmt20TemplateWords

/-- Structural certificate that `wfAtom` matches the `20` B `String::write_fmt` template. -/
structure StringWriteFmt20AtomOk (vtableTarget fmtWriteTarget : TargetRef) (wfAtom : CodeAtom) :
    Prop where
  align_eq : wfAtom.align = 4
  bytes_eq : wfAtom.bytes = stringWriteFmt20TemplateBytes
  relocs_eq : wfAtom.relocs =
    [ { offset := 0x8, kind := .adrpHi21, target := vtableTarget, addend := 0 }
    , { offset := 0xc, kind := .addLo12, target := vtableTarget, addend := 0 }
    , { offset := 0x10, kind := .jump26, target := fmtWriteTarget, addend := 0 } ]

private def swFmt20CanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_sw_tpl", 2⟩, debugName := "__ruststd_string_write_fmt_20_canon", align := 4
    bytes := stringWriteFmt20TemplateBytes
    relocs :=
      [ { offset := 0x8, kind := .adrpHi21, target := .sym "__tpl_str_vtable" false, addend := 0 }
      , { offset := 0xc, kind := .addLo12, target := .sym "__tpl_str_vtable" false, addend := 0 }
      , { offset := 0x10, kind := .jump26, target := .sym "__tpl_fmt_write" false, addend := 0 } ] }

private def swFmt20Placement (pl : LinkPlacement) (wfId : AtomId)
    (vtableTarget fmtWriteTarget : TargetRef) : LinkPlacement :=
  { atomAddr := fun id => if id == swFmt20CanonAtom.id then pl.atomAddr wfId else pl.atomAddr id
    symAddr := fun s =>
      if s == "__tpl_str_vtable" then pl.resolveTarget vtableTarget 0
      else if s == "__tpl_fmt_write" then pl.resolveTarget fmtWriteTarget 0
      else pl.symAddr s
    undefWeak := fun s =>
      if s == "__tpl_str_vtable" then pl.isUndefWeakTarget vtableTarget
      else if s == "__tpl_fmt_write" then pl.isUndefWeakTarget fmtWriteTarget
      else pl.undefWeak s
    gotSlot := pl.gotSlot
    veneerAt := fun id off => if id == swFmt20CanonAtom.id then none else pl.veneerAt id off }

private theorem string_write_fmt_20_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (fwSpec : AbiSpec) (hcode : ctx ⊢ CodeAtomLoaded swFmt20CanonAtom pl)
    (hven : pl.veneerAt swFmt20CanonAtom.id 0x10 = none)
    (hfw : AbiCallOk onExit (pl.symAddr "__tpl_fmt_write") ctx fwSpec) :
    AbiCallOk onExit (pl.atomAddr swFmt20CanonAtom.id) ctx
      (stringWriteFmtSpec (pl.symAddr "__tpl_str_vtable") fwSpec) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stringWriteFmtSpec]; sym_steps; sym_call hfw

/-- Byte-matched template proof for ANY `20` B `<String as core::fmt::Write>::write_fmt` atom,
    parameterized over an arbitrary `core::fmt::write` contract `fwSpec`. -/
theorem string_write_fmt_20_template_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vtableTarget fmtWriteTarget : TargetRef) (wfAtom : CodeAtom)
    (hok : StringWriteFmt20AtomOk vtableTarget fmtWriteTarget wfAtom)
    (hven : pl.veneerAt wfAtom.id 0x10 = none) (fwSpec : AbiSpec)
    (hcode : ctx ⊢ CodeAtomLoaded wfAtom pl)
    (hfw : AbiCallOk onExit (pl.resolveTarget fmtWriteTarget 0) ctx fwSpec)
    (hnweak_fw : pl.isUndefWeakTarget fmtWriteTarget = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr wfAtom.id) ctx
      (stringWriteFmtSpec (pl.resolveTarget vtableTarget 0) fwSpec) := by
  let pl' := swFmt20Placement pl wfAtom.id vtableTarget fmtWriteTarget
  have hEq : CodeAtomLoaded wfAtom pl = CodeAtomLoaded swFmt20CanonAtom pl' := by
    refine CodeAtomLoaded.eq_of_transport hok.align_eq hok.bytes_eq rfl ?_ ?_
    · rw [hok.relocs_eq]
      refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
      · refine ⟨rfl, rfl, ?_, fun h => by cases h <;> contradiction, fun h => by cases h⟩
        simp [pl', swFmt20Placement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · refine ⟨rfl, rfl, ?_, fun h => by cases h <;> contradiction, fun h => by cases h⟩
        simp [pl', swFmt20Placement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · refine ⟨rfl, rfl, ?_, fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩
        · simp [pl', swFmt20Placement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        · simpa [LinkPlacement.isUndefWeakTarget] using hnweak_fw
        · simpa [pl', swFmt20Placement] using hven
    · rw [hok.relocs_eq]
      simp [relocPairTargetsAgree, isRelaxPairHead, optPairTargetsAgree, relocSiteAt,
        RelocKind.isGotOrTlsIe, swFmt20CanonAtom]
  have hcode' : ctx ⊢ CodeAtomLoaded swFmt20CanonAtom pl' := by rw [← hEq]; exact hcode
  have hfw' : AbiCallOk onExit (pl'.symAddr "__tpl_fmt_write") ctx fwSpec := by
    simpa [pl', swFmt20Placement] using hfw
  simpa [pl', swFmt20Placement] using string_write_fmt_20_canon_ok fwSpec hcode' rfl hfw'

/-! ## 5. `liballoc` `RustStdAtoms` Instantiations & `@[fn_spec]` Exports -/

private theorem alloc_write_str_ok :
    StringWriteStr124AtomOk
      (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtomId 0)
      rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom :=
  ⟨rfl, by decide +kernel, rfl⟩

private theorem alloc_write_char_ok :
    StringWriteChar284AtomOk
      (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtomId 0)
      rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom :=
  ⟨rfl, by decide +kernel, rfl⟩

private theorem alloc_write_fmt_ok :
    StringWriteFmt20AtomOk
      (.atom lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId 0)
      (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false)
      rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom :=
  ⟨rfl, by decide +kernel, rfl⟩

/-- `liballoc` `<String as core::fmt::Write>::write_str` (`124` B) over `RawVecPoolOps`. -/
theorem alloc_string_write_str_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (strPtr oldPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (oldCap : Nat) (bs srcBs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven : ∀ off, pl.veneerAt
      rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id off = none)
    (hven_dr : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id 0x40 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x28 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x54 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x60 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id)
      ctx (stringWriteStrPoolSpec ops (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        strPtr oldPtr srcPtr dqSrc oldCap bs srcBs b maxReq) :=
  string_write_str_124_template_atom_ok ops _ _ alloc_write_str_ok hven strPtr oldPtr srcPtr dqSrc
    oldCap bs srcBs b maxReq hcode hmemcpy
    (by
      rw [show rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtomId =
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id from rfl]
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        alloc_do_reserve_pool_atom_ok ops strPtr oldPtr oldCap bs b maxReq
          hops_ctx hcode_dr hcode_fg hven_dr hven_realloc hven_shim hven_alloc)

/-- `liballoc` `<String as core::fmt::Write>::write_char` (`284` B, full 1–4 byte UTF-8) over
    `RawVecPoolOps`. -/
theorem alloc_string_write_char_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (strPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (c : Char) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven : ∀ off, pl.veneerAt
      rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id off = none)
    (hven_dr : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id 0x40 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x28 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x54 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x60 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id)
      ctx (stringWriteCharPoolSpec ops (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed)
        strPtr oldPtr oldCap bs c b maxReq) :=
  string_write_char_284_template_atom_ok ops _ _ alloc_write_char_ok hven strPtr oldPtr oldCap bs c b
    maxReq hcode
    (by
      rw [show rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtomId =
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id from rfl]
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        alloc_do_reserve_pool_atom_ok ops strPtr oldPtr oldCap bs b maxReq
          hops_ctx hcode_dr hcode_fg hven_dr hven_realloc hven_shim hven_alloc)

/-- `liballoc` `<String as core::fmt::Write>::write_fmt` (`20` B) parameterized over an arbitrary
    `core::fmt::write` contract `fwSpec`. -/
theorem alloc_string_write_fmt_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (fwSpec : AbiSpec)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom pl)
    (hven : pl.veneerAt
      rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id 0x10 = none)
    (hfw : AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx fwSpec) :
    AbiCallOk onExit
      (pl.atomAddr rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id)
      ctx (stringWriteFmtSpec (pl.atomAddr lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId) fwSpec) := by
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
    string_write_fmt_20_template_atom_ok _ _ _ alloc_write_fmt_ok hven fwSpec hcode
      (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hfw)

#derive_fn_specs sym "_RNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_str"
  from alloc_string_write_str_atom_ok as alloc_string_write_str_sym_ok

#derive_fn_specs sym "_RNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_char"
  from alloc_string_write_char_atom_ok as alloc_string_write_char_sym_ok

#derive_fn_specs sym "_RNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6_"
  from alloc_string_write_fmt_atom_ok as alloc_string_write_fmt_sym_ok

end VerifiedLibraries.RustStd

end
