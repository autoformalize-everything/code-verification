/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
import ProofLib.IPM
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.FormatInnerV4

/-!
# `alloc::fmt::format::format_inner` (`VerifiedLibraries.RustStd.Proofs.Fmt.FormatInner`)

Layout-independent ProofLib V4 verification of `liballoc`'s `alloc::fmt::format::format_inner`
(`rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom`, `108` instructions) over abstract
`pl : LinkPlacement`, pool-polymorphic `RawVecPoolOps`, and an arbitrary `core::fmt::write`
contract on the `liballoc` `String` `core::fmt::Write` vtable
(`lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom`):
1. `.data.rel.ro` vtable slot extractors (`drop_glue<String>`, `write_str`, `write_char`,
   `write_fmt`);
2. Pure template capacity pre-scan model `formatInnerEstCap` covering both packed literal-only
   `Arguments` (`argsPtr.getLsbD 0 = true`) and general null-terminated format template bytecode
   (short `< 0x80` literals, `0x80` 16-bit literals, and `0x81..0xff` placeholders);
3. `FnSpecAt` (`format_inner_sound`), V1 `AbiCallOk` (`format_inner_atom_ok`), and
   `@[fn_spec "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner"]` (`format_inner_sym_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Mallocng

/-! ## 1. `liballoc` `<String as core::fmt::Write>` Vtable Slot Extractors -/

/-- Canonical `liballoc` `<String as core::fmt::Write>` vtable `.data.rel.ro` atom. -/
abbrev allocStringFmtVtableAtom : ObjDataAtom :=
  lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom

/-- `+0x00` slot of `allocStringFmtVtableAtom` points to `core::ptr::drop_in_place<String>`. -/
theorem alloc_string_vtable_drop_glue_ptr (pl : LinkPlacement) :
    RODataAtomLoaded allocStringFmtVtableAtom pl ⊢
      ptsToU64 (pl.atomAddr allocStringFmtVtableAtom.id) .discarded
        (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id) := by
  have h := roDataAtomLoaded_extract_abs64 allocStringFmtVtableAtom pl 0x0
    (.atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtomId 0) 0
  rw [show rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtomId =
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id from rfl] at h
  simpa [allocStringFmtVtableAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    BitVec.add_zero] using h

/-- `+0x18` slot of `allocStringFmtVtableAtom` points to `liballoc`'s `String::write_str`. -/
theorem alloc_string_vtable_write_str_ptr (pl : LinkPlacement) :
    RODataAtomLoaded allocStringFmtVtableAtom pl ⊢
      ptsToU64 (pl.atomAddr allocStringFmtVtableAtom.id + 0x18#64) .discarded
        (pl.atomAddr rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id) := by
  have h := roDataAtomLoaded_extract_abs64 allocStringFmtVtableAtom pl 0x18
    (.atom rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtomId 0) 0
  rw [show rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtomId =
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id from rfl] at h
  simpa [allocStringFmtVtableAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

/-- `+0x20` slot of `allocStringFmtVtableAtom` points to `liballoc`'s `String::write_char`. -/
theorem alloc_string_vtable_write_char_ptr (pl : LinkPlacement) :
    RODataAtomLoaded allocStringFmtVtableAtom pl ⊢
      ptsToU64 (pl.atomAddr allocStringFmtVtableAtom.id + 0x20#64) .discarded
        (pl.atomAddr rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id) := by
  have h := roDataAtomLoaded_extract_abs64 allocStringFmtVtableAtom pl 0x20
    (.atom rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtomId 0) 0
  rw [show rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtomId =
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id from rfl] at h
  simpa [allocStringFmtVtableAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

/-- `+0x28` slot of `allocStringFmtVtableAtom` points to `liballoc`'s `String::write_fmt`. -/
theorem alloc_string_vtable_write_fmt_ptr (pl : LinkPlacement) :
    RODataAtomLoaded allocStringFmtVtableAtom pl ⊢
      ptsToU64 (pl.atomAddr allocStringFmtVtableAtom.id + 0x28#64) .discarded
        (pl.atomAddr rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id) := by
  have h := roDataAtomLoaded_extract_abs64 allocStringFmtVtableAtom pl 0x28
    (.atom rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6AtomId 0) 0
  rw [show rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6AtomId =
    rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id from rfl] at h
  simpa [allocStringFmtVtableAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

/-! ## 2. Pure Template Pre-Scan Model (`formatInnerEstCap`) -/

/-- Number of inline operand bytes following a format-template placeholder opcode `b ≥ 0x81`:
    bit 0 = 4-byte flags/fill, bit 1 = 2-byte arg index, bit 2 = 2-byte width,
    bit 3 = 2-byte precision. -/
@[expose] def formatPlaceholderSkip (b : BitVec 8) : Nat :=
  (if b.getLsbD 0 then 4 else 0) +
  (if b.getLsbD 1 then 2 else 0) +
  (if b.getLsbD 2 then 2 else 0) +
  (if b.getLsbD 3 then 2 else 0)

/-- Fuel-indexed scan of a null-terminated `core::fmt::Arguments` template bytecode stream
    matching `alloc::fmt::format::format_inner`'s capacity estimator. -/
@[expose] def formatTemplateScanFuel :
    Nat → List (BitVec 8) → Nat → Nat → Bool → Option Nat
  | 0, _, _, _, _ => none
  | fuel + 1, tpl, off, litLen, startsWithPh =>
    match tpl[off]? with
    | none => none
    | some b =>
      if b == 0#8 then
        some (if litLen < 16 && startsWithPh then 0 else litLen * 2)
      else if b.toNat < 0x80 then
        formatTemplateScanFuel fuel tpl (off + 1 + b.toNat) (litLen + b.toNat) startsWithPh
      else if b == 0x80#8 then
        match tpl[off + 1]?, tpl[off + 2]? with
        | some lo, some hi =>
          let len16 := lo.toNat + 256 * hi.toNat
          formatTemplateScanFuel fuel tpl (off + 3 + len16) (litLen + len16) startsWithPh
        | _, _ => none
      else
        formatTemplateScanFuel fuel tpl (off + 1 + formatPlaceholderSkip b) litLen
          (startsWithPh || decide (litLen = 0))

/-- Estimated initial `String` capacity computed by `alloc::fmt::format::format_inner`:
    - packed literal-only `Arguments` (`argsPtr.getLsbD 0 = true`): `(argsPtr >>> 1).toNat`;
    - general template bytecode (`argsPtr.getLsbD 0 = false`): `formatTemplateScanFuel`. -/
@[expose] def formatInnerEstCap (tpl : List (BitVec 8)) (argsPtr : BitVec 64) : Option Nat :=
  if argsPtr.getLsbD 0 then
    some (argsPtr >>> 1).toNat
  else
    formatTemplateScanFuel (tpl.length + 1) tpl 0 0 false

/-! ## 3. Contracts (`formatInnerFmtWriteSpec`, `formatInnerPoolSpec`) -/

/-- Callback contract required of `core::fmt::write(outStrPtr, vtablePtr, templatePtr, argsPtr)`
    by `alloc::fmt::format::format_inner`: receives the freshly preallocated stack `String` at
    `outStrPtr`, formats `outBytes`, updates the heap state to `bOut`, and returns `w0 = 0#32`. -/
@[expose] def formatInnerFmtWriteSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (fmtWriteStackNeed : Nat)
    (templatePtr argsPtr : BitVec 64) (dqTpl : Dfrac) (tplBytes : List (BitVec 8))
    (estCap : Nat) (b : B) (extraPre : SepProp)
    (outBytes : List (BitVec 8)) (postCond : Nat → BitVec 64 → B → Prop)
    (extraPost : B → SepProp) (outStrPtr initPtr : BitVec 64)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := fmtWriteStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outStrPtr ∧
      rb.x1 = pl.atomAddr allocStringFmtVtableAtom.id ∧
      rb.x2 = templatePtr ∧
      rb.x3 = argsPtr⌝ ∗
    RustVecU8AtPtr ops.Block outStrPtr estCap initPtr [] maxReq ∗
    ptsTo templatePtr dqTpl tplBytes ∗
    ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗
    extraPre
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
      ⌜postCond outCap outPtr bOut⌝ ∗
      RustVecU8AtPtr ops.Block outStrPtr outCap outPtr outBytes maxReq ∗
      ptsTo templatePtr dqTpl tplBytes ∗
      ops.Heap bOut ∗
      extraPost bOut

#derive_abi_frames formatInnerFmtWriteSpec

/-- Pool-polymorphic indirect-return (`x8 = sretPtr`, `x0 = templatePtr`, `x1 = argsPtr`)
    `CallSpec` for `alloc::fmt::format::format_inner`. -/
@[expose] def formatInnerPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (fmtWriteStackNeed : Nat)
    (dqTpl : Dfrac) (tplBytes : List (BitVec 8)) (estCap : Nat) (b : B)
    (extraPre : SepProp) (outBytes : List (BitVec 8))
    (postCond : Nat → BitVec 64 → B → Prop) (extraPost : B → SepProp)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : CallSpec :=
  .sret2 (stackNeed := 96 + Nat.max ops.allocStackNeed fmtWriteStackNeed)
    (pre := fun sretPtr templatePtr argsPtr =>
      ⌜sretPtr ≠ 0#64 ∧
        sretPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        templatePtr.toNat + tplBytes.length ≤ 2 ^ 64 ∧
        formatInnerEstCap tplBytes argsPtr = some estCap ∧
        estCap ≤ maxReq ∧
        estCap ≤ 2 ^ 62 ∧
        (0 < estCap → ops.CanAlloc b estCap 1)⌝ ∗
      ptsToUninit sretPtr 24 ∗
      ptsTo templatePtr dqTpl tplBytes ∗
      ops.Heap b ∗
      extraPre)
    (post := fun sretPtr templatePtr _ =>
      ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
        ⌜postCond outCap outPtr bOut⌝ ∗
        RustVecU8AtPtr ops.Block sretPtr outCap outPtr outBytes maxReq ∗
        ptsTo templatePtr dqTpl tplBytes ∗
        ops.Heap bOut ∗
        extraPost bOut)

/-! ## 4. Private Bit-Level, Spatial, & Pure-Block Helpers -/

open ProofLib.V4 ProofLib.Arm64.V4 in
private theorem format_placeholder_skip_v4_bv (b : BitVec 8) :
    let x : BitVec 64 := BitVec.zeroExtend 64 b
    let w32 := x.truncate 32
    let w12 := w32 &&& 3#32
    let w13 := w32 >>> ((1#32 : BitVec 32).toNat % 32)
    let w14 := w32 >>> ((2#32 : BitVec 32).toNat % 32)
    let r12 := evalUnOp .rbit .w32 w12
    BitVec.zeroExtend 64 (w13 &&& 2#32) +
      BitVec.zeroExtend 64 (w14 &&& 2#32) +
      BitVec.zeroExtend 64 (r12 >>> ((0x1d#32 : BitVec 32).toNat % 32)) =
      BitVec.ofNat 64 (formatPlaceholderSkip b) := by
  dsimp only
  revert b; decide +kernel

private theorem leBytes128_word128OfBytesLE_pair64 (a b : BitVec 64) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0) =
      Arm64.leBytes64 a ++ Arm64.leBytes64 b := by
  have h128 : Arm64.word128OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 = b ++ a := by
    simp only [Arm64.word128OfBytesLE, Nat.zero_add,
      AtomSep.word64OfBytesLE_append_leBytes64_zero,
      AtomSep.word64OfBytesLE_append_leBytes64_eight,
      AtomSep.word64OfBytesLE_leBytes64]
  rw [h128]
  have hlo : BitVec.extractLsb' 0 64 (b ++ a) = a := by bv_solve
  have hhi : BitVec.extractLsb' 64 64 (b ++ a) = b := by bv_solve
  simp only [Arm64.leBytes128, hlo, hhi]

private theorem word16OfBytesLE_pair_toNat (lo hi : BitVec 8) :
    (Arm64.word16OfBytesLE [lo, hi] 0).toNat = lo.toNat + 256 * hi.toNat := by
  have h : Arm64.word16OfBytesLE [lo, hi] 0 =
      BitVec.zeroExtend 16 lo ||| (BitVec.zeroExtend 16 hi <<< 8) := by
    simp [Arm64.word16OfBytesLE]; bv_solve
  rw [h]
  have h1 : (BitVec.zeroExtend 16 lo ||| (BitVec.zeroExtend 16 hi <<< 8)) =
      BitVec.zeroExtend 16 lo + BitVec.ofNat 16 (256 * hi.toNat) := by
    have hhi : BitVec.zeroExtend 16 hi <<< 8 = BitVec.ofNat 16 (256 * hi.toNat) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.shiftLeft_eq]; omega
    have hbv : BitVec.zeroExtend 16 lo ||| (BitVec.zeroExtend 16 hi <<< 8) =
        BitVec.zeroExtend 16 lo + (BitVec.zeroExtend 16 hi <<< 8) := by bv_solve
    rw [hbv, hhi]
  rw [h1]
  simp [BitVec.zeroExtend]
  have := lo.isLt; have := hi.isLt; omega

private theorem ptsTo_pair64_split (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  simpa [ptsToU64] using ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)

private theorem ptsTo_split24_to_uninit (p : BitVec 64) (bs16 bs8 : List (BitVec 8))
    (h16 : bs16.length = 16) (h8 : bs8.length = 8) :
    (ptsTo p .full bs16 ∗ ptsTo (p + 16#64) .full bs8) ⊢ |==> ptsToUninit p 24 := by
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full p bs16) (ptsTo_uninit_of_full (p + 16#64) bs8)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono ?_
  rw [h16, h8, ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
  exact Entails.refl _

private theorem ptsToUninit_split_16_8 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)

private theorem ptsToUninit_split_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16] at h2
  rw [h1, h2]

private theorem pack_empty_vec_u8 {block : BitVec 64 → Nat → SepProp}
    {selfPtr initPtr : BitVec 64} {cap maxReq : Nat}
    (hself_nz : selfPtr ≠ 0#64) (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 24 ≤ 2 ^ 64) (hcap_max : cap ≤ maxReq)
    (hinit_nz : initPtr ≠ 0#64) (hinit_63 : initPtr.toNat < 2 ^ 63)
    (hpos_props : 0 < cap → initPtr.toNat % 16 = 0 ∧
      initPtr.toNat + cap ≤ USER_VA_LIMIT ∧ initPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (selfPtr + 8#64) .full initPtr ∗
      ptsToU64 (selfPtr + 16#64) .full 0#64 ∗
      (if 0 < cap then ptsToUninit initPtr cap ∗ block initPtr cap else emp)) ⊢
    RustVecU8AtPtr block selfPtr cap initPtr [] maxReq := by
  open AtomSep.IPM in
  ipm enter as [hcap, hptr, hlen, hbuf]
  dsimp only [RustVecU8AtPtr, RustVecAtPtr, RustVecBufOwn]
  simp only [List.length_nil, Nat.one_mul, Nat.sub_zero, ptsTo_nil, BitVec.add_zero]
  ipm goal split left []
  · ipm goal pure; exact ⟨hself_nz, hself_al, hself_bnd, trivial⟩
  ipm frame!
  ipm goal split left []
  · ipm goal pure; exact ⟨Nat.zero_le _, hcap_max, hinit_nz, hinit_63, hpos_props⟩
  by_cases hc : 0 < cap
  · simp only [hc, ↓reduceIte]; ipm frame!
  · simp only [hc, ↓reduceIte]; ipm goal pure; trivial

private theorem unpack_vec_u8_header {block : BitVec 64 → Nat → SepProp}
    {selfPtr ptr : BitVec 64} {cap maxReq : Nat} {bs : List (BitVec 8)} :
    RustVecU8AtPtr block selfPtr cap ptr bs maxReq ⊢
      ptsTo selfPtr .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr) ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      RustVecBufOwn block 1 cap ptr bs maxReq := by
  dsimp only [RustVecU8AtPtr, RustVecAtPtr]
  refine pure_sepConj_elim_left fun _ => ?_
  rw [ptsTo_pair64_split]
  sep_perm

private theorem pack_vec_u8_header {block : BitVec 64 → Nat → SepProp}
    {selfPtr ptr : BitVec 64} {cap maxReq : Nat} {bs : List (BitVec 8)}
    (hself_nz : selfPtr ≠ 0#64) (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo selfPtr .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr) ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      RustVecBufOwn block 1 cap ptr bs maxReq) ⊢
    RustVecU8AtPtr block selfPtr cap ptr bs maxReq := by
  dsimp only [RustVecU8AtPtr, RustVecAtPtr]
  refine pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd, (Nat.one_mul _).symm⟩ ?_
  rw [ptsTo_pair64_split]
  sep_perm

private theorem mod16_8_ne_zero {p : BitVec 64} (h : p.toNat % 16 = 8) : p ≠ 0#64 := by
  intro h0; subst h0; simp at h

private theorem mod16_8_mod8_zero {p : BitVec 64} (h : p.toNat % 16 = 8) : p.toNat % 8 = 0 := by
  omega

private theorem bit0_and_ne_zero (x : BitVec 64) :
    ((x &&& 1#64) != 0#64) = x.getLsbD 0 := by
  have h1 : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  have hbit : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hbit]
  by_cases hmod : x.toNat % 2 = 1
  · simp only [hmod, decide_true, bne_iff_ne, ne_eq]
    intro hz
    have := congrArg BitVec.toNat hz
    rw [h1] at this; simp at this; omega
  · have h0 : x.toNat % 2 = 0 := by omega
    simp only [hmod, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [h1, h0]; rfl

private theorem zext32_eq_zero_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b == 0#32) = (b == 0#8) := by
  revert b; decide +kernel

private theorem bit7_and_eq_zero_iff (b : BitVec 8) :
    (((BitVec.zeroExtend 64 b) &&& 0x80#64) == 0#64) = decide (b.toNat < 0x80) := by
  revert b; decide +kernel

private theorem trunc32_and_ff_ne_80 (b : BitVec 8) :
    (((BitVec.zeroExtend 64 b).truncate 32 &&& 0xff#32) != 0x80#32) = decide (b ≠ 0x80#8) := by
  revert b; decide +kernel

private theorem readSlice_one {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8}
    (hget : bs[off]? = some b) :
    AtomSep.Pure.readSlice bs off 1 = [b] := by
  have hoff : off < bs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hb : bs[off] = b := Option.some.inj ((List.getElem?_eq_getElem hoff).symm.trans hget)
  simp [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hoff, hb]

private theorem readSlice_two {bs : List (BitVec 8)} {off : Nat} {lo hi : BitVec 8}
    (hlo : bs[off]? = some lo) (hhi : bs[off + 1]? = some hi) :
    AtomSep.Pure.readSlice bs off 2 = [lo, hi] := by
  have h1 : off + 1 < bs.length := (List.getElem?_eq_some_iff.mp hhi).1
  have h0 : off < bs.length := by omega
  have hlo' : bs[off] = lo := Option.some.inj ((List.getElem?_eq_getElem h0).symm.trans hlo)
  have hhi' : bs[off + 1] = hi := Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hhi)
  simp [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, hlo', hhi']

private theorem leBytes16_word16OfBytesLE_pair (lo hi : BitVec 8) :
    Arm64.leBytes16 (Arm64.word16OfBytesLE [lo, hi] 0) = [lo, hi] := by
  simp only [Arm64.leBytes16, Arm64.word16OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  exact ⟨by bv_solve, by bv_solve⟩

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
private theorem format_inner_blk8_step {onExit : ProcessOutcome → Prop}
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (templatePtr argsPtr sretPtr : BitVec 64)
    (off litLen : Nat) (startsWithPh : Bool) (b : BitVec 8)
    (hlit64 : litLen < 2 ^ 64) {P : SepProp}
    (hCont : P ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
        (fun out _ => onExit out) 4
        [.int .w64 (BitVec.ofNat 64 litLen),
         .int .w64 (if (startsWithPh || decide (litLen = 0)) then 1#64 else 0#64),
         .int .w64 (templatePtr + BitVec.ofNat 64 (off + 1 + formatPlaceholderSkip b)),
         .int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr]) :
    P ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
      (fun out _ => onExit out) 8
      [.int .w64 (BitVec.ofNat 64 litLen),
       .int .w64 (if startsWithPh then 1#64 else 0#64),
       .int .w64 (BitVec.zeroExtend 64 b),
       .int .w64 (templatePtr + BitVec.ofNat 64 (off + 1)),
       .int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  have hskip :
      BitVec.zeroExtend 64 (((BitVec.zeroExtend 64 b).truncate 32 >>> 1) &&& 2#32) +
        BitVec.zeroExtend 64 (((BitVec.zeroExtend 64 b).truncate 32 >>> 2) &&& 2#32) +
        BitVec.zeroExtend 64 (evalUnOp .rbit .w32 ((BitVec.zeroExtend 64 b).truncate 32 &&& 3#32) >>> 29) =
      BitVec.ofNat 64 (formatPlaceholderSkip b) :=
    format_placeholder_skip_v4_bv b
  have hptr' :
      templatePtr + BitVec.ofNat 64 (off + 1) +
        BitVec.zeroExtend 64 (((BitVec.zeroExtend 64 b).truncate 32 >>> 1) &&& 2#32) +
        BitVec.zeroExtend 64 (((BitVec.zeroExtend 64 b).truncate 32 >>> 2) &&& 2#32) +
        BitVec.zeroExtend 64 (evalUnOp .rbit .w32 ((BitVec.zeroExtend 64 b).truncate 32 &&& 3#32) >>> 29) =
      templatePtr + BitVec.ofNat 64 (off + 1 + formatPlaceholderSkip b) := by
    rw [BitVec.add_assoc (templatePtr + BitVec.ofNat 64 (off + 1)),
      BitVec.add_assoc (templatePtr + BitVec.ofNat 64 (off + 1)),
      hskip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsw' :
      BitVec.zeroExtend 64 ((if (BitVec.ofNat 64 litLen != 0#64) = true then 0#32 else 1#32) |||
        (if startsWithPh = true then 1#64 else 0#64).truncate 32) =
      if (startsWithPh || decide (litLen = 0)) = true then 1#64 else 0#64 := by
    have hne_iff : (BitVec.ofNat 64 litLen != 0#64) = !decide (litLen = 0) := by
      by_cases hz : litLen = 0
      · subst hz; rfl
      · simp only [hz, decide_false, Bool.not_false, bne_iff_ne]
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlit64] at this; exact hz this
    rw [hne_iff]
    by_cases hz : litLen = 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
      cases startsWithPh <;> rfl
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte, Bool.or_false]
      cases startsWithPh <;> rfl
  simp only [arm64V4Arch_logic_entails]
  simpa only [hptr', hsw'] using hCont

/-! ## 5. Modular ProofLib V4 Proofs (`format_inner`) -/

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
private theorem format_inner_blk18_ret {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (sretPtr templatePtr argsPtr initPtr : BitVec 64) (dqTpl : Dfrac) (tplBytes : List (BitVec 8))
    (estCap : Nat) (b : B) (extraPre : SepProp)
    (outBytes : List (BitVec 8)) (postCond : Nat → BitVec 64 → B → Prop)
    (extraPost : B → SepProp) (maxReq : Nat)
    (hVtable : envCtx.symAddr 3 = pl.atomAddr allocStringFmtVtableAtom.id)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (ha0_nz : ab 0 ≠ 0#64) (ha0_al : (ab 0).toNat % 8 = 0)
    (ha0_bnd : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hest_max : estCap ≤ maxReq)
    (hinit_nz : initPtr ≠ 0#64) (hinit_63 : initPtr.toNat < 2 ^ 63)
    (hinit_pos : 0 < estCap → initPtr.toNat % 16 = 0 ∧
      initPtr.toNat + estCap ≤ USER_VA_LIMIT ∧ initPtr.toNat + estCap ≤ 2 ^ 64)
    (fwV4Spec : V4CallSpec SepProp)
    (hfwDef : fwV4Spec =
      { cc := ccId_gpr 4 1
        pre := fun cargs =>
          ⌜cargs = [.int .w64 (ab 0), .int .w64 (pl.atomAddr allocStringFmtVtableAtom.id),
            .int .w64 templatePtr, .int .w64 argsPtr]⌝ ∗
          RustVecU8AtPtr ops.Block (ab 0) estCap initPtr [] maxReq ∗
          ptsTo templatePtr dqTpl tplBytes ∗
          ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗
          extraPre
        post := fun _ rets =>
          ∃ₛ rv : BitVec 64,
            ⌜rets = [.int .w64 rv] ∧ rv.truncate 32 = 0#32⌝ ∗
            ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
              ⌜postCond outCap outPtr bOut⌝ ∗
              RustVecU8AtPtr ops.Block (ab 0) outCap outPtr outBytes maxReq ∗
              ptsTo templatePtr dqTpl tplBytes ∗
              ops.Heap bOut ∗
              extraPost bOut })
    (hfwCall : envCtx.calls 2 (ccId_gpr 4 1) fwV4Spec) :
    let post : List Val → SepProp := fun _ =>
      |==> (allocaRes formatInner_l2.allocas ab ∗
        ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
          ⌜postCond outCap outPtr bOut⌝ ∗
          RustVecU8AtPtr ops.Block sretPtr outCap outPtr outBytes maxReq ∗
          ptsTo templatePtr dqTpl tplBytes ∗
          ops.Heap bOut ∗
          extraPost bOut)
    (ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 24 ∗
      ptsTo templatePtr dqTpl tplBytes ∗
      (if 0 < estCap then ptsToUninit initPtr estCap ∗ ops.Block initPtr estCap else emp) ∗
      ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗
      extraPre) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
      (fun out _ => onExit out) 18
      [.int .w64 initPtr, .int .w64 sretPtr, .int .w64 argsPtr,
       .int .w64 templatePtr, .int .w64 (BitVec.ofNat 64 estCap)] := by
  intro post
  have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
  have hEnc128 : ∀ v : BitVec 128, Val.encodeLE .w128 (.v128 v) = leBytes128 v := fun _ => rfl
  -- Block 18: initialize stack String at ab 0, call core::fmt::write
  rw [ptsToUninit_split_8_8_8 (ab 0)]
  wp_erased_enter; wp_erased_pure
  -- Store estCap at ab 0
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 8 ∗
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit sretPtr 24 ∗
        ptsTo templatePtr dqTpl tplBytes ∗
        (if 0 < estCap then ptsToUninit initPtr estCap ∗ ops.Block initPtr estCap else emp) ∗
        ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗ extraPre)) ?_
  refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0)
    (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
      envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hEnc64]
    wp_erased_pure
    -- Store initPtr at ab 0 + 8
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + 8#64) 8 ∗
        (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 estCap)) ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit sretPtr 24 ∗
          ptsTo templatePtr dqTpl tplBytes ∗
          (if 0 < estCap then ptsToUninit initPtr estCap ∗ ops.Block initPtr estCap else emp) ∗
          ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗ extraPre)) ?_
    refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + 8#64)
      (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
        envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hEnc64]
      wp_erased_pure
      -- Store 0 at ab 0 + 16
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 16#64) 8 ∗
          (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 estCap)) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 initPtr) ∗
            ptsToUninit sretPtr 24 ∗
            ptsTo templatePtr dqTpl tplBytes ∗
            (if 0 < estCap then ptsToUninit initPtr estCap ∗ ops.Block initPtr estCap else emp) ∗
            ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗ extraPre)) ?_
      refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + 16#64)
        (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
      · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
          envGet, List.getD, List.getElem?_cons_zero, Option.getD, hEnc64]
        wp_erased_pure
        -- Call core::fmt::write (sym 2, cc4_1 = 21)
        refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
          (F := ptsToUninit sretPtr 24) hfwCall ?_ fun retVals => ?_
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hsym3 : arm64V4Arch.symAddr envCtx 3 = pl.atomAddr allocStringFmtVtableAtom.id := hVtable
          simp only [hsym3, BitVec.zero_or]
          rw [hfwDef]
          have hpack := pack_empty_vec_u8 (block := ops.Block) ha0_nz ha0_al ha0_bnd hest_max
            hinit_nz hinit_63 hinit_pos
          dsimp only [ptsToU64] at hpack
          refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 estCap)) ∗
                ptsTo (ab 0 + 8#64) .full (leBytes64 initPtr) ∗
                ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗
                (if 0 < estCap then ptsToUninit initPtr estCap ∗ ops.Block initPtr estCap else emp)) ∗
              (ptsTo templatePtr dqTpl tplBytes ∗
                ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗ extraPre ∗
                ptsToUninit sretPtr 24)) ?_
          refine Entails.trans (sepConj_mono_left _ hpack) ?_
          refine Entails.trans ?_
            (sepConj_mono_left _ (pure_sepConj_intro_left rfl (Entails.refl _)))
          sep_perm
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          rw [hfwDef]; dsimp only
          rw [sepExists_sepConj_left]; refine sepExists_elim fun rv => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
          rintro ⟨rfl, hrv0⟩
          rw [sepExists_sepConj_left]; refine sepExists_elim fun outCap => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun outPtr => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun bOut => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpost => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_condBr_false_erased (A := arm64V4Arch)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hrv0]
              rfl) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          -- Block 19: copy 24-byte String from ab 0 to sretPtr and return
          refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ unpack_vec_u8_header)) ?_
          rw [ptsToUninit_split_16_8 sretPtr]
          dsimp only [ptsToU64]
          wp_erased_enter; wp_erased_pure
          -- Load w128 from ab 0
          refine Entails.trans (by sep_perm : _ ⊢
              ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
              (ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 outBytes.length)) ∗
                RustVecBufOwn ops.Block 1 outCap outPtr outBytes maxReq ∗
                ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap bOut ∗ extraPost bOut ∗
                ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8)) ?_
          refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
            (a := ab 0) (dq := .full) (bs := leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr)
            rfl (by simp [MemW.bytes]) ?_
          have hdec128 : Val.decodeLE .w128 (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) =
              .v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) 0) := rfl
          rw [hdec128]
          wp_erased_pure
          -- Load w64 from ab 0 + 16
          refine Entails.trans (by sep_perm : _ ⊢
              ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 outBytes.length)) ∗
              (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
                RustVecBufOwn ops.Block 1 outCap outPtr outBytes maxReq ∗
                ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap bOut ∗ extraPost bOut ∗
                ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8)) ?_
          refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
            (a := ab 0 + 16#64) (dq := .full) (bs := leBytes64 (BitVec.ofNat 64 outBytes.length))
            rfl (by simp [MemW.bytes]) ?_
          have hdec64 : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 outBytes.length)) =
              .int .w64 (BitVec.ofNat 64 outBytes.length) := by
            simp [Val.decodeLE, word64OfBytesLE_leBytes64]
          rw [hdec64]
          simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
          -- Store w128 to sretPtr
          refine Entails.trans (by sep_perm : _ ⊢
              ptsToUninit sretPtr 16 ∗
              (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
                ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 outBytes.length)) ∗
                RustVecBufOwn ops.Block 1 outCap outPtr outBytes maxReq ∗
                ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap bOut ∗ extraPost bOut ∗
                ptsToUninit (sretPtr + 16#64) 8)) ?_
          refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := sretPtr)
            (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
          · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
          · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
              envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
              hEnc128, leBytes128_word128OfBytesLE_pair64]
            wp_erased_pure
            -- Store w64 to sretPtr + 16
            refine Entails.trans (by sep_perm : _ ⊢
                ptsToUninit (sretPtr + 16#64) 8 ∗
                (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
                  ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 outBytes.length)) ∗
                  ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
                  RustVecBufOwn ops.Block 1 outCap outPtr outBytes maxReq ∗
                  ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap bOut ∗ extraPost bOut)) ?_
            refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := sretPtr + 16#64)
              (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
            · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]
            · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
                envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hEnc64]
              refine wpOps_nil_erased (A := arm64V4Arch) ?_
              refine wpTerm_ret_erased (A := arm64V4Arch) ?_
              -- Pack sretPtr String and reclaim ab 0 to ptsToUninit (ab 0) 24
              have hpackSret := pack_vec_u8_header (block := ops.Block) (bs := outBytes) (cap := outCap)
                (ptr := outPtr) (maxReq := maxReq) hsret_nz hsret_al hsret_bnd
              dsimp only [ptsToU64] at hpackSret
              have hreclaim := ptsTo_split24_to_uninit (ab 0)
                (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr)
                (leBytes64 (BitVec.ofNat 64 outBytes.length)) (by simp) (by simp)
              refine Entails.trans (by sep_perm : _ ⊢
                  (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
                    ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 outBytes.length))) ∗
                  ((ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
                    ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 outBytes.length)) ∗
                    RustVecBufOwn ops.Block 1 outCap outPtr outBytes maxReq) ∗
                    ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap bOut ∗ extraPost bOut)) ?_
              refine Entails.trans (sepConj_mono hreclaim (sepConj_mono_left _ hpackSret)) ?_
              refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
              have halloc_eq : formatInner_l2.allocas = [{ size := 24, align := 8 }] := rfl
              rw [halloc_eq]; dsimp only [allocaRes, allocaResAux]
              refine Entails.trans ?_
                (sepConj_mono_left _ (by rw [sepConj_emp]; exact pure_sepConj_intro_left ha0_bnd (Entails.refl _)))
              refine sepConj_mono_right _ ?_
              refine Entails.trans ?_ (sepExists_intro _ outCap)
              refine Entails.trans ?_ (sepExists_intro _ outPtr)
              refine Entails.trans ?_ (sepExists_intro _ bOut)
              exact pure_sepConj_intro_left hpost (Entails.refl _)

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
private theorem format_inner_alloc_write_ret {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (sretPtr templatePtr argsPtr : BitVec 64) (dqTpl : Dfrac) (tplBytes : List (BitVec 8))
    (estCap : Nat) (b : B) (extraPre : SepProp)
    (outBytes : List (BitVec 8)) (postCond : Nat → BitVec 64 → B → Prop)
    (extraPost : B → SepProp) (maxReq : Nat)
    (hVtable : envCtx.symAddr 3 = pl.atomAddr allocStringFmtVtableAtom.id)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (ha0_nz : ab 0 ≠ 0#64) (ha0_al : (ab 0).toNat % 8 = 0)
    (ha0_bnd : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hest_max : estCap ≤ maxReq) (hest_62 : estCap ≤ 2 ^ 62)
    (hcan_alloc : 0 < estCap → ops.CanAlloc b estCap 1)
    (hShimCall : envCtx.calls 0 (ccId_gpr 0 0)
      { cc := ccId_gpr 0 0, pre := fun cargs => ⌜cargs = []⌝, post := fun _ rets => ⌜rets = []⌝ })
    (hAllocCall : envCtx.calls 1 (ccId_gpr 2 1)
      { cc := ccId_gpr 2 1
        pre := fun cargs =>
          ⌜cargs = [.int .w64 (BitVec.ofNat 64 estCap), .int .w64 1#64] ∧
            0 < estCap ∧ estCap ≤ 2 ^ 62 ∧ ops.CanAlloc b estCap 1⌝ ∗
          ops.Heap b
        post := fun cargs rets =>
          match cargs with
          | [.int .w64 szBv, _] =>
            ∃ₛ initPtr : BitVec 64,
              ⌜rets = [.int .w64 initPtr] ∧
                initPtr ≠ 0#64 ∧ initPtr.toNat % 16 = 0 ∧
                initPtr.toNat + szBv.toNat ≤ USER_VA_LIMIT ∧ initPtr.toNat + szBv.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit initPtr szBv.toNat ∗ ops.Block initPtr szBv.toNat ∗
              ops.Heap (ops.afterAlloc b szBv.toNat)
          | _ => ⌜False⌝ })
    (hFwCall : ∀ initPtr : BitVec 64,
      envCtx.calls 2 (ccId_gpr 4 1)
        { cc := ccId_gpr 4 1
          pre := fun cargs =>
            ⌜cargs = [.int .w64 (ab 0), .int .w64 (pl.atomAddr allocStringFmtVtableAtom.id),
              .int .w64 templatePtr, .int .w64 argsPtr]⌝ ∗
            RustVecU8AtPtr ops.Block (ab 0) estCap initPtr [] maxReq ∗
            ptsTo templatePtr dqTpl tplBytes ∗
            ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗
            extraPre
          post := fun _ rets =>
            ∃ₛ rv : BitVec 64,
              ⌜rets = [.int .w64 rv] ∧ rv.truncate 32 = 0#32⌝ ∗
              ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
                ⌜postCond outCap outPtr bOut⌝ ∗
                RustVecU8AtPtr ops.Block (ab 0) outCap outPtr outBytes maxReq ∗
                ptsTo templatePtr dqTpl tplBytes ∗
                ops.Heap bOut ∗
                extraPost bOut }) :
    let post : List Val → SepProp := fun _ =>
      |==> (allocaRes formatInner_l2.allocas ab ∗
        ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
          ⌜postCond outCap outPtr bOut⌝ ∗
          RustVecU8AtPtr ops.Block sretPtr outCap outPtr outBytes maxReq ∗
          ptsTo templatePtr dqTpl tplBytes ∗
          ops.Heap bOut ∗
          extraPost bOut)
    (ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 24 ∗
      ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap b ∗ extraPre) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
      (fun out _ => onExit out) 14
      [.int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr,
       .int .w64 (BitVec.ofNat 64 estCap)] := by
  intro post
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  by_cases h0 : estCap = 0
  · -- Block 17 -> Block 18 with initPtr = 1#64
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, h0]
        rfl) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hnotpos : ¬ 0 < estCap := by omega
    refine Entails.trans ?_ (format_inner_blk18_ret ops envCtx ab sretPtr templatePtr argsPtr 1#64
      dqTpl tplBytes estCap b extraPre outBytes postCond extraPost maxReq hVtable
      hsret_nz hsret_al hsret_bnd ha0_nz ha0_al ha0_bnd hest_max
      (by decide) (by decide) (fun h => absurd h hnotpos) _ rfl (hFwCall 1#64))
    simp only [hnotpos, ↓reduceIte]
    sep_perm
  · -- Block 15: call no_alloc_shim + __rust_alloc -> Block 18
    have hest_pos : 0 < estCap := Nat.pos_of_ne_zero h0
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
          beq_eq_false_iff_ne]
        intro h; have htn := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : estCap < 2 ^ 64)] at htn
        exact h0 htn) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter
    refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
      (F := ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 24 ∗
        ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap b ∗ extraPre)
      hShimCall ?_ fun retShim => ?_
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
      dsimp only [envGetList, List.map]
      exact pure_sepConj_intro_left rfl (Entails.refl _)
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
      refine pure_sepConj_elim_left fun hretShim => ?_
      rw [hretShim]
      simp only [List.reverse_nil, List.nil_append]
      wp_erased_pure
      refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (F := ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 24 ∗
          ptsTo templatePtr dqTpl tplBytes ∗ extraPre)
        hAllocCall ?_ fun retAlloc => ?_
      · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        simp only [BitVec.zero_or]
        refine Entails.trans ?_
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hest_pos, hest_62, hcan_alloc hest_pos⟩ (Entails.refl _)))
        sep_perm
      · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        simp only [BitVec.zero_or]
        have hest_toNat : (BitVec.ofNat 64 estCap).toNat = estCap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hest_toNat]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun initPtr => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
        rintro ⟨rfl, hinit_nz, hinit_al, hinit_va, hinit_64⟩
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, bne_iff_ne]
            exact hinit_nz) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hinit_63 : initPtr.toNat < 2 ^ 63 :=
          Nat.lt_of_lt_of_le (by omega : initPtr.toNat < initPtr.toNat + estCap)
            (Nat.le_trans hinit_va (by decide : USER_VA_LIMIT ≤ 2 ^ 63))
        refine Entails.trans ?_ (format_inner_blk18_ret ops envCtx ab sretPtr templatePtr argsPtr initPtr
          dqTpl tplBytes estCap b extraPre outBytes postCond extraPost maxReq hVtable
          hsret_nz hsret_al hsret_bnd ha0_nz ha0_al ha0_bnd hest_max
          hinit_nz hinit_63 (fun _ => ⟨hinit_al, hinit_va, hinit_64⟩) _ rfl (hFwCall initPtr))
        simp only [hest_pos, ↓reduceIte]
        sep_perm

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
private theorem format_inner_scan_loop {onExit : ProcessOutcome → Prop}
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (templatePtr argsPtr sretPtr : BitVec 64) (dqTpl : Dfrac) (tplBytes : List (BitVec 8))
    (estCap : Nat) (htpl_bnd : templatePtr.toNat + tplBytes.length ≤ 2 ^ 64)
    (hest_62 : estCap ≤ 2 ^ 62) :
    ∀ (fuel off litLen : Nat) (startsWithPh : Bool) (b : BitVec 8),
      litLen ≤ off →
      off < tplBytes.length →
      tplBytes[off]? = some b →
      b ≠ 0#8 →
      formatTemplateScanFuel (fuel + 1) tplBytes off litLen startsWithPh = some estCap →
      (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dqTpl templatePtr tplBytes) ∗
        (ptsTo templatePtr dqTpl tplBytes -∗
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
            (fun out _ => onExit out) 14
            [.int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr,
             .int .w64 (BitVec.ofNat 64 estCap)])) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
        (fun out _ => onExit out) 5
        [.int .w64 (BitVec.ofNat 64 litLen),
         .int .w64 (if startsWithPh then 1#64 else 0#64),
         .int .w64 (BitVec.zeroExtend 64 b),
         .int .w64 (templatePtr + BitVec.ofNat 64 off),
         .int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr] := by
  let stTpl := memStateSingleImmut dqTpl templatePtr tplBytes
  have hTplNw : (⟨templatePtr, tplBytes.length⟩ : Extent).NoWrap := htpl_bnd
  have hTplWs : stTpl.WellSized := memStateSingleImmut_wellSized dqTpl templatePtr tplBytes
  have hExitBlk14 :
      (Shallow.interp (L := arm64V4Arch.logic) stTpl ∗
        (ptsTo templatePtr dqTpl tplBytes -∗
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
            (fun out _ => onExit out) 14
            [.int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr,
             .int .w64 (BitVec.ofNat 64 estCap)])) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
        (fun out _ => onExit out) 14
        [.int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr,
         .int .w64 (BitVec.ofNat 64 estCap)] := by
    rw [memStateSingleImmut_interp_eq, sepConj_comm]
    exact sepImp_elim (Entails.refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro off litLen startsWithPh b hle hoff hget hbnz hscan
    exfalso
    simp only [formatTemplateScanFuel, hget, beq_iff_eq, hbnz, ↓reduceIte] at hscan
    split at hscan
    · cases hscan
    · split at hscan
      · cases h1 : tplBytes[off + 1]? <;> cases h2 : tplBytes[off + 2]? <;>
          simp [h1, h2] at hscan
      · cases hscan
  | succ fuel ih =>
    intro off litLen startsWithPh b hle hoff hget hbnz hscan
    have hBlk4 : ∀ (off' litLen' : Nat) (sw' : Bool),
        litLen' ≤ off' →
        formatTemplateScanFuel (fuel + 1) tplBytes off' litLen' sw' = some estCap →
        (Shallow.interp (L := arm64V4Arch.logic) stTpl ∗
          (ptsTo templatePtr dqTpl tplBytes -∗
            wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
              (fun out _ => onExit out) 14
              [.int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr,
               .int .w64 (BitVec.ofNat 64 estCap)])) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } formatInner_l2 ab post post
          (fun out _ => onExit out) 4
          [.int .w64 (BitVec.ofNat 64 litLen'),
           .int .w64 (if sw' then 1#64 else 0#64),
           .int .w64 (templatePtr + BitVec.ofNat 64 off'),
           .int .w64 sretPtr, .int .w64 argsPtr, .int .w64 templatePtr] := by
      intro off' litLen' sw' hle' hscan'
      cases hget' : tplBytes[off']? with
      | none => simp [formatTemplateScanFuel, hget'] at hscan'
      | some b' =>
        have hoff' : off' < tplBytes.length := (List.getElem?_eq_some_iff.mp hget').1
        wp_erased_enter
        refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := off') rfl hTplNw hTplWs
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
          (by change off' + 1 ≤ tplBytes.length; omega) ?_
        have hLb' : stTpl.readSlice ⟨0, off', MemW.w8.bytes⟩ = [b'] := readSlice_one hget'
        rw [loadVal_w8_eq hLb']
        wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        by_cases hb'0 : b' = 0#8
        · -- Block 10: terminator reached
          subst hb'0
          refine wpTerm_condBr_true_erased (A := arm64V4Arch)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
              exact zext32_eq_zero_iff 0#8) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          simp only [formatTemplateScanFuel, hget', beq_self_eq_true, ↓reduceIte,
            Option.some.injEq] at hscan'
          wp_erased_enter; wp_erased_pure
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          have hlit64 : litLen' < 2 ^ 64 := by omega
          have huge : BitVec.ule 16#64 (BitVec.ofNat 64 litLen') = !decide (litLen' < 16) := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlit64]
            by_cases hlt : litLen' < 16
            · have hge : ¬ 16 ≤ litLen' := by omega
              simp [hlt, hge]
            · have hge : 16 ≤ litLen' := by omega
              simp [hlt, hge]
          cases hzero : (decide (litLen' < 16) && sw') with
          | false =>
            -- Block 13: estCap = litLen' * 2, no overflow -> Block 14
            refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, huge]
                by_cases hlt : litLen' < 16
                · simp only [hlt, decide_true, Bool.true_and] at hzero
                  simp [hlt, hzero]
                · simp [hlt]) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            have hest_eq : litLen' * 2 = estCap := by simpa [hzero] using hscan'
            wp_erased_enter; wp_erased_pure
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            have hshl_eq : (BitVec.ofNat 64 litLen') <<< 1 = BitVec.ofNat 64 estCap := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
            refine wpTerm_condBr_false_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
                  hshl_eq, bne_eq_false_iff_eq]
                apply BitVec.eq_of_getLsbD_eq
                intro i hi
                simp only [BitVec.getLsbD_and]
                by_cases h63 : i = 63
                · have hlt63 : (BitVec.ofNat 64 estCap).toNat < 2 ^ 63 := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                  have hb63 : (BitVec.ofNat 64 estCap).getLsbD 63 = false := by
                    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt63]; rfl
                  rw [h63, hb63]; simp
                · have h80 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
                    have hlt : i < 63 := by omega
                    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
                    have hpow : 2 ^ 63 = 2 ^ i * (2 * 2 ^ (62 - i)) := by
                      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                    change decide ((2 ^ 63 / 2 ^ i) % 2 = 1) = false
                    rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
                    simp [Nat.mul_mod_right]
                  simp [h80]) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            rw [hshl_eq]
            exact hExitBlk14
          | true =>
            -- Block 11: estCap = 0 -> Block 14
            refine wpTerm_condBr_false_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, huge]
                have ⟨hlt, hsw⟩ := Bool.and_eq_true_iff.mp hzero
                have hlt' : litLen' < 16 := of_decide_eq_true hlt
                simp [hlt', hsw]) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            have hest0 : estCap = 0 := by simpa [hzero] using hscan'.symm
            wp_erased_enter; wp_erased_pure
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            refine wpTerm_br_erased (A := arm64V4Arch) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            rw [show Val.int .w64 0#64 = Val.int .w64 (BitVec.ofNat 64 estCap) by rw [hest0]]
            exact hExitBlk14
        · -- Non-zero byte -> IH at Block 5
          refine wpTerm_condBr_false_erased (A := arm64V4Arch)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
              rw [zext32_eq_zero_iff b']; exact beq_false_of_ne hb'0) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          exact ih off' litLen' sw' b' hle' hoff' hget' hb'0 hscan'
    -- Block 5: step past opcode byte `b`, branch on bit 7
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hoff1_bv : templatePtr + BitVec.ofNat 64 off + 1#64 =
        templatePtr + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    by_cases hb_lt : b.toNat < 0x80
    · -- Block 3: short literal (< 0x80)
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          rw [bit7_and_eq_zero_iff b]; exact decide_eq_true hb_lt) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hoff1_bv]
      rw [formatTemplateScanFuel] at hscan
      simp only [hget, beq_iff_eq, hbnz, hb_lt, ↓reduceIte] at hscan
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hmask : BitVec.zeroExtend 64 b &&& 0xff#64 = BitVec.ofNat 64 b.toNat := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
      rw [hmask, BitVec.add_assoc templatePtr, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hBlk4 (off + 1 + b.toNat) (litLen + b.toNat) startsWithPh (by omega) hscan
    · -- Block 6: b ≥ 0x80 (either 0x80 16-bit literal or 0x81..0xff placeholder)
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          rw [bit7_and_eq_zero_iff b]; exact decide_eq_false hb_lt) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hoff1_bv]
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      by_cases hb80 : b = 0x80#8
      · -- Block 7: 16-bit literal length at off + 1
        subst hb80
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            rw [trunc32_and_ff_ne_80 0x80#8]; rfl) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [formatTemplateScanFuel] at hscan
        have hne0 : (0x80#8 == 0#8) = false := rfl
        simp only [hget, hne0, Bool.false_eq_true, hb_lt, beq_self_eq_true, ↓reduceIte] at hscan
        cases hlo : tplBytes[off + 1]? with
        | none => simp [hlo] at hscan
        | some lo =>
          cases hhi : tplBytes[off + 2]? with
          | none => simp [hlo, hhi] at hscan
          | some hi =>
            simp only [hlo, hhi] at hscan
            have hoff2 : off + 2 < tplBytes.length := (List.getElem?_eq_some_iff.mp hhi).1
            wp_erased_enter
            refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := off + 1) rfl hTplNw hTplWs
              (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
              (by change (off + 1) + 2 ≤ tplBytes.length; omega) ?_
            have hL16 : stTpl.readSlice ⟨0, off + 1, MemW.w16.bytes⟩ =
                Arm64.leBytes16 (word16OfBytesLE [lo, hi] 0) := by
              rw [leBytes16_word16OfBytesLE_pair]; exact readSlice_two hlo hhi
            rw [loadVal_w16_eq hL16]
            wp_erased_pure
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            refine wpTerm_br_erased (A := arm64V4Arch) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            let len16 := lo.toNat + 256 * hi.toNat
            have hw16 : BitVec.zeroExtend 64 (word16OfBytesLE [lo, hi] 0) =
                BitVec.ofNat 64 len16 := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.zeroExtend, word16OfBytesLE_pair_toNat, len16]
            have hptr' : templatePtr + BitVec.ofNat 64 (off + 1) + BitVec.ofNat 64 len16 + 2#64 =
                templatePtr + BitVec.ofNat 64 (off + 3 + len16) := by
              have : off + 1 + len16 + 2 = off + 3 + len16 := by omega
              rw [BitVec.add_assoc templatePtr, ← BitVec.ofNat_add,
                BitVec.add_assoc templatePtr, ← BitVec.ofNat_add, this]
            rw [hw16, hptr', ← BitVec.ofNat_add]
            exact hBlk4 (off + 3 + len16) (litLen + len16) startsWithPh (by omega) hscan
      · -- Block 8: placeholder opcode (0x81..0xff)
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            rw [trunc32_and_ff_ne_80 b]; exact decide_eq_true hb80) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [formatTemplateScanFuel] at hscan
        simp only [hget, beq_iff_eq, hbnz, hb_lt, hb80, ↓reduceIte] at hscan
        have hlit64 : litLen < 2 ^ 64 := by omega
        exact format_inner_blk8_step envCtx ab post templatePtr argsPtr sretPtr off litLen
          startsWithPh b hlit64
          (hBlk4 (off + 1 + formatPlaceholderSkip b) litLen
            (startsWithPh || decide (litLen = 0)) (by omega) hscan)

/-- ProofLib V4 `FnSpecAt` proof for `alloc::fmt::format::format_inner` (`108` insns). -/
theorem format_inner_sound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fmtWriteStackNeed : Nat)
    (dqTpl : Dfrac) (tplBytes : List (BitVec 8)) (estCap : Nat) (b : B)
    (extraPre : SepProp) (outBytes : List (BitVec 8))
    (postCond : Nat → BitVec 64 → B → Prop) (extraPost : B → SepProp)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl)
    (hven : ∀ off ∈ [0xe8, 0xf8, 0x124, 0x174, 0x188, 0x1a4, 0x1ac],
      pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id off = none)
    (hfmt_write : ∀ (templatePtr argsPtr outStrPtr initPtr : BitVec 64),
      templatePtr.toNat + tplBytes.length ≤ 2 ^ 64 →
      formatInnerEstCap tplBytes argsPtr = some estCap →
      outStrPtr ≠ 0#64 → outStrPtr.toNat % 8 = 0 → outStrPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (formatInnerFmtWriteSpec ops fmtWriteStackNeed templatePtr argsPtr dqTpl tplBytes
          estCap b extraPre outBytes postCond extraPost outStrPtr initPtr maxReq)) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id)
      (formatInnerPoolSpec ops fmtWriteStackNeed dqTpl tplBytes estCap b extraPre
        outBytes postCond extraPost maxReq) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  refine fnSpecAt_of_abiCallOk ?_
  let shimV4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0, pre := fun cargs => ⌜cargs = []⌝, post := fun _ rets => ⌜rets = []⌝ }
  let allocV4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun cargs =>
        ⌜cargs = [.int .w64 (BitVec.ofNat 64 estCap), .int .w64 1#64] ∧
          0 < estCap ∧ estCap ≤ 2 ^ 62 ∧ ops.CanAlloc b estCap 1⌝ ∗
        ops.Heap b
      post := fun cargs rets =>
        match cargs with
        | [.int .w64 szBv, _] =>
          ∃ₛ initPtr : BitVec 64,
            ⌜rets = [.int .w64 initPtr] ∧
              initPtr ≠ 0#64 ∧ initPtr.toNat % 16 = 0 ∧
              initPtr.toNat + szBv.toNat ≤ USER_VA_LIMIT ∧ initPtr.toNat + szBv.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit initPtr szBv.toNat ∗ ops.Block initPtr szBv.toNat ∗
            ops.Heap (ops.afterAlloc b szBv.toNat)
        | _ => ⌜False⌝ }
  let fwV4Spec (templatePtr argsPtr outStrPtr initPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun cargs =>
        ⌜cargs = [.int .w64 outStrPtr, .int .w64 (pl.atomAddr allocStringFmtVtableAtom.id),
          .int .w64 templatePtr, .int .w64 argsPtr]⌝ ∗
        RustVecU8AtPtr ops.Block outStrPtr estCap initPtr [] maxReq ∗
        ptsTo templatePtr dqTpl tplBytes ∗
        ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗
        extraPre
      post := fun _ rets =>
        ∃ₛ rv : BitVec 64,
          ⌜rets = [.int .w64 rv] ∧ rv.truncate 32 = 0#32⌝ ∗
          ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
            ⌜postCond outCap outPtr bOut⌝ ∗
            RustVecU8AtPtr ops.Block outStrPtr outCap outPtr outBytes maxReq ∗
            ptsTo templatePtr dqTpl tplBytes ∗
            ops.Heap bOut ∗
            extraPost bOut }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 3 then pl.atomAddr allocStringFmtVtableAtom.id else 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 0 0 ∧ spec = shimV4Spec) ∨
        (sym = 1 ∧ ccId = ccId_gpr 2 1 ∧ spec = allocV4Spec) ∨
        (sym = 2 ∧ ccId = ccId_gpr 4 1 ∧
          ∃ templatePtr argsPtr outStrPtr initPtr : BitVec 64,
            templatePtr.toNat + tplBytes.length ≤ 2 ^ 64 ∧
            formatInnerEstCap tplBytes argsPtr = some estCap ∧
            outStrPtr ≠ 0#64 ∧ outStrPtr.toNat % 8 = 0 ∧ outStrPtr.toNat + 24 ≤ 2 ^ 64 ∧
            spec = fwV4Spec templatePtr argsPtr outStrPtr initPtr)
      callsInd := fun _ _ _ => False }
  have hLower := formatInner_lower_l2 (onExit := onExit) pl ctx envCtx
    ops.allocStackNeed fmtWriteStackNeed hcode
    (hven 0xe8 (by simp)) (hven 0xf8 (by simp)) (hven 0x124 (by simp)) rfl
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · refine ⟨rfl, ?_⟩
        rw [show pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 =
            pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]]
        exact fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 0) hSig (Nat.le_refl _)
          (fun _ => by dsimp only [rustNoAllocShimSpec]; exact affine_elim _)
          (fun _ _ => by
            dsimp only [shimV4Spec, rustNoAllocShimSpec, readCallConvRets, cc0_0,
              aapcs64CallConv, List.map]
            exact pure_intro rfl)
          (ops.no_alloc_shim_ok.mono_ctx hops_ctx)
      · cases h0
      · cases h0)
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · refine ⟨rfl, ?_⟩
        rw [show pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 0 =
            pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]]
        exact fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := ops.allocStackNeed) hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [allocV4Spec, rustAllocPoolSpec, readCallConvArgs, cc2_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs, List.finRange]
            refine pure_sepConj_elim_left ?_
            rintro ⟨hargs, hpos, h62, hcan⟩
            injection hargs with h0 h12
            injection h0 with _ h0
            injection h12 with h1 _
            injection h1 with _ h1
            change rb.x0 = BitVec.ofNat 64 estCap at h0
            change rb.x1 = 1#64 at h1
            have htn : rb.x0.toNat = estCap := by
              rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have h1tn : rb.x1.toNat = 1 := by rw [h1]; rfl
            refine pure_sepConj_intro_left ?_ (Entails.refl _)
            rw [htn, h1tn]
            exact ⟨hpos, h62, by decide, by omega, hcan⟩)
          (fun rb rb' => by
            dsimp only [allocV4Spec, rustAllocPoolSpec, readCallConvArgs, readCallConvRets,
              cc2_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs, List.finRange]
            refine pure_sepConj_elim_left ?_
            rintro ⟨hnz, hal, hva, h64⟩
            refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
            exact pure_sepConj_intro_left ⟨rfl, hnz, hal, hva, h64⟩ (Entails.refl _))
          ((ops.rust_alloc_ok b).mono_ctx hops_ctx)
      · cases h0)
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, templatePtr, argsPtr, outStrPtr, initPtr,
          htpl_bnd, hest_eq, hout_nz, hout_al, hout_bnd, rfl⟩
      · cases h0
      · cases h0
      · refine ⟨rfl, ?_⟩
        rw [show pl.resolveTarget (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false) 0 =
            pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]]
        exact fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := fmtWriteStackNeed) hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [fwV4Spec, formatInnerFmtWriteSpec, readCallConvArgs, cc4_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs, List.finRange]
            refine pure_sepConj_elim_left fun hargs => ?_
            injection hargs with h0 h123
            injection h0 with _ h0
            injection h123 with h1 h23
            injection h1 with _ h1
            injection h23 with h2 h3
            injection h2 with _ h2
            injection h3 with h3 _
            injection h3 with _ h3
            exact pure_sepConj_intro_left ⟨h0, h1, h2, h3⟩ (Entails.refl _))
          (fun _ rb' => by
            dsimp only [fwV4Spec, formatInnerFmtWriteSpec, readCallConvRets, cc4_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs, List.finRange]
            refine pure_sepConj_elim_left fun hrv0 => ?_
            refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
            exact pure_sepConj_intro_left ⟨rfl, hrv0⟩ (Entails.refl _))
          (hfmt_write templatePtr argsPtr outStrPtr initPtr htpl_bnd hest_eq hout_nz hout_al hout_bnd))
  let v4Spec : V4CallSpec SepProp :=
    { cc := 52
      pre := fun args =>
        ∃ₛ templatePtr : BitVec 64, ∃ₛ argsPtr : BitVec 64, ∃ₛ sretPtr : BitVec 64,
          ⌜args = [.int .w64 templatePtr, .int .w64 argsPtr, .int .w64 sretPtr] ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            templatePtr.toNat + tplBytes.length ≤ 2 ^ 64 ∧
            formatInnerEstCap tplBytes argsPtr = some estCap ∧
            estCap ≤ maxReq ∧ estCap ≤ 2 ^ 62 ∧
            (0 < estCap → ops.CanAlloc b estCap 1)⌝ ∗
          ptsToUninit sretPtr 24 ∗
          ptsTo templatePtr dqTpl tplBytes ∗
          ops.Heap b ∗
          extraPre
      post := fun args _ =>
        ∃ₛ templatePtr : BitVec 64, ∃ₛ argsPtr : BitVec 64, ∃ₛ sretPtr : BitVec 64,
          ⌜args = [.int .w64 templatePtr, .int .w64 argsPtr, .int .w64 sretPtr]⌝ ∗
          ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
            ⌜postCond outCap outPtr bOut⌝ ∗
            RustVecU8AtPtr ops.Block sretPtr outCap outPtr outBytes maxReq ∗
            ptsTo templatePtr dqTpl tplBytes ∗
            ops.Heap bOut ∗
            extraPost bOut }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrMod16_conseq (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      dsimp only [v4Spec, formatInnerPoolSpec, CallSpec.toAbiSpec, CallSpec.sret2, CallSig.sret,
        CallSig.readArgs, RegLoc.read, RegLoc.gprs, readCallConvArgs, ccSret2, aapcs64Sret,
        aapcs64CallConv, List.map, Arm64Loc.readMachineRegs, List.finRange]
      refine pure_sepConj_elim_left fun hp => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb.x0)
      refine Entails.trans ?_ (sepExists_intro _ rb.x1)
      refine Entails.trans ?_ (sepExists_intro _ rb.x8)
      exact pure_sepConj_intro_left ⟨rfl, hp⟩ (Entails.refl _))
    (fun rb rb' => by
      dsimp only [v4Spec, formatInnerPoolSpec, CallSpec.toAbiSpec, CallSpec.sret2, CallSig.sret,
        CallSig.readArgs, RegLoc.read, RegLoc.gprs, readCallConvArgs, ccSret2, aapcs64Sret,
        aapcs64CallConv, List.map, Arm64Loc.readMachineRegs, List.finRange]
      refine sepExists_elim fun tP => sepExists_elim fun aP => sepExists_elim fun sP => ?_
      refine pure_sepConj_elim_left fun hargs => ?_
      injection hargs with h0 h12
      injection h0 with _ h0
      injection h12 with h1 h2
      injection h1 with _ h1
      injection h2 with h2 _
      injection h2 with _ h2
      change rb.x0 = tP at h0; change rb.x1 = aP at h1; change rb.x8 = sP at h2
      subst h0; subst h1; subst h2
      exact Entails.refl _)
    hLower fun args ab hMod => ?_
  dsimp only [v4Spec, wpFnTerm, allocaRes, allocaResAux]
  have halloc_eq : formatInner_l2.allocas = [{ size := 24, align := 8 }] := rfl
  rw [halloc_eq]; dsimp only [allocaResAux]
  refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ templatePtr : BitVec 64, ∃ₛ argsPtr : BitVec 64, ∃ₛ sretPtr : BitVec 64,
        ⌜args = [.int .w64 templatePtr, .int .w64 argsPtr, .int .w64 sretPtr] ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          templatePtr.toNat + tplBytes.length ≤ 2 ^ 64 ∧
          formatInnerEstCap tplBytes argsPtr = some estCap ∧
          estCap ≤ maxReq ∧ estCap ≤ 2 ^ 62 ∧
          (0 < estCap → ops.CanAlloc b estCap 1)⌝ ∗
        ptsToUninit sretPtr 24 ∗
        ptsTo templatePtr dqTpl tplBytes ∗
        ops.Heap b ∗
        extraPre) ∗
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24) ∗ emp) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun templatePtr => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun argsPtr => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sretPtr => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜args = [.int .w64 templatePtr, .int .w64 argsPtr, .int .w64 sretPtr] ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        templatePtr.toNat + tplBytes.length ≤ 2 ^ 64 ∧
        formatInnerEstCap tplBytes argsPtr = some estCap ∧
        estCap ≤ maxReq ∧ estCap ≤ 2 ^ 62 ∧
        (0 < estCap → ops.CanAlloc b estCap 1)⌝ ∗
      ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 24 ∗
        ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap b ∗ extraPre)) ?_
  refine pure_sepConj_elim_left ?_
  rintro ⟨rfl, hsret_nz, hsret_al, hsret_bnd, htpl_bnd, hest_eq, hest_max, hest_62, hcan_alloc⟩
  refine pure_sepConj_elim_left fun ha0_bnd => ?_
  have ha0_mod : (ab 0).toNat % 16 = 8 := hMod 0
  have ha0_nz : ab 0 ≠ 0#64 := mod16_8_ne_zero ha0_mod
  have ha0_al : (ab 0).toNat % 8 = 0 := mod16_8_mod8_zero ha0_mod
  have hest_eq_orig := hest_eq
  -- Wrap postcondition to match format_inner_alloc_write_ret / format_inner_blk18_ret
  have hPostWrap : ∀ rets : List Val,
      |==> (allocaRes formatInner_l2.allocas ab ∗
        ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
          ⌜postCond outCap outPtr bOut⌝ ∗
          RustVecU8AtPtr ops.Block sretPtr outCap outPtr outBytes maxReq ∗
          ptsTo templatePtr dqTpl tplBytes ∗
          ops.Heap bOut ∗
          extraPost bOut) ⊢
      |==> ((⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗
        v4Spec.post [.int .w64 templatePtr, .int .w64 argsPtr, .int .w64 sretPtr] rets) := by
    intro _
    refine bupd_mono ?_
    rw [halloc_eq]; dsimp only [allocaRes, allocaResAux, v4Spec]
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ templatePtr)
    refine Entails.trans ?_ (sepExists_intro _ argsPtr)
    refine Entails.trans ?_ (sepExists_intro _ sretPtr)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  refine Entails.trans ?_
    (wpBlockTerm_mono arm64V4Arch .erased envCtx {} formatInner_l2 ab hPostWrap hPostWrap (fun _ _ h => h) _ _)
  have hShimCall : envCtx.calls 0 (ccId_gpr 0 0) shimV4Spec := Or.inl ⟨rfl, rfl, rfl⟩
  have hAllocCall : envCtx.calls 1 (ccId_gpr 2 1) allocV4Spec := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hFwCall : ∀ initPtr : BitVec 64, envCtx.calls 2 (ccId_gpr 4 1)
      (fwV4Spec templatePtr argsPtr (ab 0) initPtr) :=
    fun initPtr => Or.inr (Or.inr ⟨rfl, rfl, templatePtr, argsPtr, ab 0, initPtr,
      htpl_bnd, hest_eq_orig, ha0_nz, ha0_al, ha0_bnd, rfl⟩)
  have hBlk14 := format_inner_alloc_write_ret ops envCtx ab sretPtr templatePtr argsPtr
    dqTpl tplBytes estCap b extraPre outBytes postCond extraPost maxReq rfl
    hsret_nz hsret_al hsret_bnd ha0_nz ha0_al ha0_bnd hest_max hest_62 hcan_alloc
    hShimCall hAllocCall hFwCall
  -- Block 0: test argsPtr.getLsbD 0
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  cases hbit0 : argsPtr.getLsbD 0 with
  | true =>
    -- Block 9 (packed literal-only Arguments): estCap = (argsPtr >>> 1).toNat -> Block 14
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, BitVec.zero_or]
        rw [bit0_and_ne_zero argsPtr, hbit0]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    simp only [BitVec.zero_or]
    simp only [formatInnerEstCap, hbit0, ↓reduceIte, Option.some.injEq] at hest_eq
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hcap_eq : argsPtr >>> 1 = BitVec.ofNat 64 estCap := by
      rw [← hest_eq]; change argsPtr >>> 1 = BitVec.ofNat 64 (argsPtr >>> 1).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hcap_eq]
    exact hBlk14
  | false =>
    -- Block 1: load first template byte b0
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, BitVec.zero_or]
        rw [bit0_and_ne_zero argsPtr, hbit0]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    simp only [BitVec.zero_or]
    simp only [formatInnerEstCap, hbit0, Bool.false_eq_true, ↓reduceIte] at hest_eq
    cases hget0 : tplBytes[0]? with
    | none => simp [formatTemplateScanFuel, hget0] at hest_eq
    | some b0 =>
      have hlen_pos : 0 < tplBytes.length := (List.getElem?_eq_some_iff.mp hget0).1
      let stTpl := memStateSingleImmut dqTpl templatePtr tplBytes
      have hTplNw : (⟨templatePtr, tplBytes.length⟩ : Extent).NoWrap := htpl_bnd
      have hTplWs : stTpl.WellSized := memStateSingleImmut_wellSized dqTpl templatePtr tplBytes
      refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) stTpl ∗
          (ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 24 ∗ ops.Heap b ∗ extraPre))
        (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
      wp_erased_enter
      refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := 0) rfl hTplNw hTplWs
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
        (by change 0 + 1 ≤ tplBytes.length; omega) ?_
      have hLb0 : stTpl.readSlice ⟨0, 0, MemW.w8.bytes⟩ = [b0] := readSlice_one hget0
      rw [loadVal_w8_eq hLb0]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      by_cases hb0_0 : b0 = 0#8
      · -- Block 12 -> Block 17 -> Block 18 (empty template, estCap = 0)
        subst hb0_0
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            exact zext32_eq_zero_iff 0#8) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hest0 : estCap = 0 := by
          simp [formatTemplateScanFuel, hget0] at hest_eq; exact hest_eq.symm
        have hnotpos : ¬ 0 < estCap := by omega
        wp_erased_enter; wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        wp_erased_enter; wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [show Val.int .w64 0#64 = Val.int .w64 (BitVec.ofNat 64 estCap) by rw [hest0]]
        refine Entails.trans ?_ (format_inner_blk18_ret ops envCtx ab sretPtr templatePtr argsPtr 1#64
          dqTpl tplBytes estCap b extraPre outBytes postCond extraPost maxReq rfl
          hsret_nz hsret_al hsret_bnd ha0_nz ha0_al ha0_bnd hest_max
          (by decide) (by decide) (fun h => absurd h hnotpos) _ rfl (hFwCall 1#64))
        rw [memStateSingleImmut_interp_eq]
        simp only [hnotpos, ↓reduceIte]
        sep_perm
      · -- Block 2 -> Block 5 (scan loop)
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            rw [zext32_eq_zero_iff b0]; exact beq_false_of_ne hb0_0) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        wp_erased_enter; wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        simp only [BitVec.zero_or]
        let postInner : List Val → SepProp := fun _ =>
          |==> (allocaRes formatInner_l2.allocas ab ∗
            ∃ₛ outCap : Nat, ∃ₛ outPtr : BitVec 64, ∃ₛ bOut : B,
              ⌜postCond outCap outPtr bOut⌝ ∗
              RustVecU8AtPtr ops.Block sretPtr outCap outPtr outBytes maxReq ∗
              ptsTo templatePtr dqTpl tplBytes ∗
              ops.Heap bOut ∗
              extraPost bOut)
        have hloop := format_inner_scan_loop (onExit := onExit) envCtx ab postInner
          templatePtr argsPtr sretPtr dqTpl tplBytes estCap htpl_bnd hest_62
          tplBytes.length 0 0 false b0 (Nat.le_refl 0) hlen_pos hget0 hb0_0 hest_eq
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hloop
        refine Entails.trans ?_ hloop
        refine sepConj_mono_right _ ?_
        refine sepImp_intro ?_
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 24 ∗
            ptsTo templatePtr dqTpl tplBytes ∗ ops.Heap b ∗ extraPre) hBlk14

/-- Layout-independent V1 `AbiCallOk` verification of `alloc::fmt::format::format_inner`. -/
theorem format_inner_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fmtWriteStackNeed : Nat)
    (dqTpl : Dfrac) (tplBytes : List (BitVec 8)) (estCap : Nat) (b : B)
    (extraPre : SepProp) (outBytes : List (BitVec 8))
    (postCond : Nat → BitVec 64 → B → Prop) (extraPost : B → SepProp)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl)
    (hven : ∀ off ∈ [0xe8, 0xf8, 0x124, 0x174, 0x188, 0x1a4, 0x1ac],
      pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id off = none)
    (hfmt_write : ∀ (templatePtr argsPtr outStrPtr initPtr : BitVec 64),
      templatePtr.toNat + tplBytes.length ≤ 2 ^ 64 →
      formatInnerEstCap tplBytes argsPtr = some estCap →
      outStrPtr ≠ 0#64 → outStrPtr.toNat % 8 = 0 → outStrPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (formatInnerFmtWriteSpec ops fmtWriteStackNeed templatePtr argsPtr dqTpl tplBytes
          estCap b extraPre outBytes postCond extraPost outStrPtr initPtr maxReq)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id)
      ctx
      (formatInnerPoolSpec ops fmtWriteStackNeed dqTpl tplBytes estCap b extraPre
        outBytes postCond extraPost maxReq).toAbiSpec :=
  abiCallOk_of_fnSpecAt
    (format_inner_sound ops fmtWriteStackNeed dqTpl tplBytes estCap b extraPre
      outBytes postCond extraPost maxReq hops_ctx hcode hven hfmt_write)

#derive_fn_specs sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner"
  from format_inner_atom_ok as format_inner_sym_ok

end VerifiedLibraries.RustStd

end
