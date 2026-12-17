/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8LossyPure

/-!
# Canonical `core::str::lossy::Utf8Chunks::next` Template (`VerifiedLibraries.RustStd.Proofs.Str.Utf8Chunks`)

Reusable placement-generic, byte-matched verification of the 448-byte (`112`-instruction,
zero-callee) AArch64 body emitted by `rustc` for
`_RNvXs2_NtNtCs2kXltWtc1W_4core3str5lossyNtB5_10Utf8ChunksNtNtNtNtB9_4iter6traits8iterator8Iterator4next`.

Supports BOTH AArch64 linker address-materialization variants for the `UTF8_CHAR_WIDTH` table at
`+0x10..+0x14`:
1. **Unrelaxed / relaxable `ADRP + ADD` (`Utf8ChunksNextAdrpAtomOk`)**: `+0x10 adrp x13; +0x14 add x13`
   with `.adrpHi21`/`.addLo12` (whose `CodeAtomLoaded` transparently covers both unrelaxed
   `ADRP + ADD` and `ld.lld`-relaxed `NOP + ADR` realizations in linked binaries), and
2. **Explicitly relaxed `NOP + ADR` (`Utf8ChunksNextAdrAtomOk`)**: `+0x10 nop; +0x14 adr x13` with
   `.adrPrelLo21`.

The shared relocation-free 104-instruction loop/body (`+0x20..+0x1c0`) is verified once over
`utf8ChunksNextBodyCanonAtom` via `CodeAtomLoaded.sliceSubAtom_noReloc`, yielding:
- full RFC 3629 `utf8ChunksNextSpec` matching `Pure.utf8ChunkNext bs` parameterized over the
  256-byte `UTF8_CHAR_WIDTH` table (`Pure.utf8WidthTabBytes`) and 1-byte `0x00` sentinel (`[0#8]`),
- zero-table pure-ASCII corollary `utf8ChunksNextAsciiSpec` (`∀ b ∈ bs, b.toNat < 0x80`),
- generic preamble lifters `utf8ChunksNext_of_preamble` / `utf8ChunksNext_ascii_of_preamble` plus
  turnkey `utf8ChunksNext_adrp_atom_ok`, `utf8ChunksNext_adrp_ascii_atom_ok`,
  `utf8ChunksNext_adr_atom_ok`, and `utf8ChunksNext_adr_ascii_atom_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink

/-! ## 1. Canonical Instruction Words, Bytes & Atom Predicates -/

/-- Canonical symbol name of `<core::str::lossy::Utf8Chunks as Iterator>::next`. -/
abbrev utf8ChunksNextSym : String :=
  "_RNvXs2_NtNtCs2kXltWtc1W_4core3str5lossyNtB5_10Utf8ChunksNtNtNtNtB9_4iter6traits8iterator8Iterator4next"

/-- Relocation-free 4-word entry prefix (`+0x00..+0x0c`) shared by both linker variants. -/
@[expose] def utf8ChunksNextPrefixWords : List (BitVec 32) :=
  [ 0xf940040a#32, 0xb4000daa#32, 0xf9400009#32, 0xaa1f03eb#32 ]

/-- Byte encoding of `utf8ChunksNextPrefixWords` (`16` bytes). -/
@[expose] def utf8ChunksNextPrefixBytes : List (BitVec 8) :=
  utf8ChunksNextPrefixWords.flatMap Arm64.leBytes32

/-- Relocation-free 104-word loop/body (`+0x20..+0x1bc`) shared by both linker variants. -/
@[expose] def utf8ChunksNextBodyWords : List (BitVec 32) :=
  [ 0x14000005#32, 0x9100116c#32, 0xeb0a019f#32, 0xaa0c03eb#32, 0x54000b42#32, 0x38eb692f#32,
    0x9100056c#32, 0x36ffff6f#32, 0x92401df0#32, 0x12001def#32, 0x387069b0#32, 0x7100121f#32,
    0x54000320#32, 0x71000e1f#32, 0x54000160#32, 0x71000a1f#32, 0x540009c1#32, 0x8b0c012f#32,
    0xeb0a019f#32, 0x9a8e31ef#32, 0x39c001ef#32, 0x310101ff#32, 0x5400090a#32, 0x9100096c#32,
    0x17ffffea#32, 0x8b0c0130#32, 0xeb0a019f#32, 0x9a8e3210#32, 0x710381ff#32, 0x39400210#32,
    0x54000260#32, 0x13001e10#32, 0x7103b5ff#32, 0x54000301#32, 0x3101861f#32, 0x540003cd#32,
    0x1400003a#32, 0x8b0c0130#32, 0xeb0a019f#32, 0x9a8e3210#32, 0x7103c1ff#32, 0x39400210#32,
    0x54000160#32, 0x7103d1ff#32, 0x540003c1#32, 0x13001e0f#32, 0x3101c5ff#32, 0x5400042d#32,
    0x1400002e#32, 0x121b0a0f#32, 0x710281ff#32, 0x540001c0#32, 0x1400002a#32, 0x5102420f#32,
    0x7100c1ff#32, 0x54000323#32, 0x14000026#32, 0x510385f1#32, 0x7100323f#32, 0x54000083#32,
    0x121f19ef#32, 0x7103b9ff#32, 0x54000401#32, 0x3101021f#32, 0x540003ca#32, 0x9100096c#32,
    0x8b0c012f#32, 0xeb0a019f#32, 0x9a8e31ef#32, 0x39c001ef#32, 0x310101ff#32, 0x540002ea#32,
    0x91000d6c#32, 0x17ffffb9#32, 0x5103c5ef#32, 0x710009ff#32, 0x54000248#32, 0x13001e0f#32,
    0x310101ff#32, 0x540001ea#32, 0x9100096c#32, 0x8b0c012f#32, 0xeb0a019f#32, 0x9a8e31ef#32,
    0x39c001ef#32, 0x310105ff#32, 0x5400010c#32, 0x91000d6c#32, 0x8b0c012f#32, 0xeb0a019f#32,
    0x9a8e31ef#32, 0x39c001ef#32, 0x310105ff#32, 0x54fff48d#32, 0x8b0c012d#32, 0xcb0c014a#32,
    0xa9002d09#32, 0xa900280d#32, 0x8b0b0129#32, 0xcb0b018a#32, 0xa9012909#32, 0xd65f03c0#32,
    0xf900011f#32, 0xd65f03c0#32 ]

/-- Byte encoding of `utf8ChunksNextBodyWords` (`416` bytes). -/
@[expose] def utf8ChunksNextBodyBytes : List (BitVec 8) :=
  utf8ChunksNextBodyWords.flatMap Arm64.leBytes32

/-- Canonical 112-word `Utf8Chunks::next` template for the unrelaxed / relaxable `ADRP + ADD`
    variant (`+0x10 adrp x13; +0x14 add x13; +0x18 adrp x14; +0x1c add x14`). -/
@[expose] def utf8ChunksNextAdrpTemplateWords : List (BitVec 32) :=
  utf8ChunksNextPrefixWords ++
    [ 0x9000000d#32, 0x910001ad#32, 0x9000000e#32, 0x910001ce#32 ] ++
    utf8ChunksNextBodyWords

/-- Byte encoding of `utf8ChunksNextAdrpTemplateWords` (`448` bytes). -/
@[expose] def utf8ChunksNextAdrpTemplateBytes : List (BitVec 8) :=
  utf8ChunksNextAdrpTemplateWords.flatMap Arm64.leBytes32

/-- Canonical 112-word `Utf8Chunks::next` template for the explicitly relaxed `NOP + ADR`
    variant (`+0x10 nop; +0x14 adr x13; +0x18 adrp x14; +0x1c add x14`). -/
@[expose] def utf8ChunksNextAdrTemplateWords : List (BitVec 32) :=
  utf8ChunksNextPrefixWords ++
    [ 0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32 ] ++
    utf8ChunksNextBodyWords

/-- Byte encoding of `utf8ChunksNextAdrTemplateWords` (`448` bytes). -/
@[expose] def utf8ChunksNextAdrTemplateBytes : List (BitVec 8) :=
  utf8ChunksNextAdrTemplateWords.flatMap Arm64.leBytes32

/-- Expected relocation list for the unrelaxed / relaxable `ADRP + ADD` `Utf8Chunks::next` atom. -/
@[expose] def utf8ChunksNextAdrpRelocsOf (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) : List RelocSite :=
  [ { offset := 0x10, kind := .adrpHi21, target := tabTarget, addend := tabAddend },
    { offset := 0x14, kind := .addLo12, target := tabTarget, addend := tabAddend },
    { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend },
    { offset := 0x1c, kind := .addLo12, target := zeroTarget, addend := zeroAddend } ]

/-- Expected relocation list for the explicitly relaxed `NOP + ADR` `Utf8Chunks::next` atom. -/
@[expose] def utf8ChunksNextAdrRelocsOf (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) : List RelocSite :=
  [ { offset := 0x14, kind := .adrPrelLo21, target := tabTarget, addend := tabAddend },
    { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend },
    { offset := 0x1c, kind := .addLo12, target := zeroTarget, addend := zeroAddend } ]

/-- Shape-matching predicate for an `ADRP + ADD` (or `ld.lld`-relaxable) `Utf8Chunks::next` atom. -/
structure Utf8ChunksNextAdrpAtomOk (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) (atom : CodeAtom) : Prop where
  align_ok : Nat.max atom.align 4 % 4 = 0 := by decide
  bytes_ok : atom.bytes = utf8ChunksNextAdrpTemplateBytes := by decide
  relocs_ok : atom.relocs = utf8ChunksNextAdrpRelocsOf tabTarget tabAddend zeroTarget zeroAddend :=
    by rfl

/-- Shape-matching predicate for an explicitly relaxed `NOP + ADR` `Utf8Chunks::next` atom. -/
structure Utf8ChunksNextAdrAtomOk (tabTarget : TargetRef) (tabAddend : Int)
    (zeroTarget : TargetRef) (zeroAddend : Int) (atom : CodeAtom) : Prop where
  align_ok : Nat.max atom.align 4 % 4 = 0 := by decide
  bytes_ok : atom.bytes = utf8ChunksNextAdrTemplateBytes := by decide
  relocs_ok : atom.relocs = utf8ChunksNextAdrRelocsOf tabTarget tabAddend zeroTarget zeroAddend :=
    by rfl

/-! ## 2. Public `AbiSpec` Contracts (`utf8ChunksNextSpec` & `utf8ChunksNextAsciiSpec`) -/

/-- Exact AAPCS64 `sret` postcondition on `(outPtr, iterPtr)` for `Utf8Chunks::next` over `bs`. -/
@[expose] def utf8ChunksNextOut (outPtr iterPtr srcPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  match Pure.utf8ChunkNext bs with
  | none =>
    ptsToU64 iterPtr .full srcPtr ∗
    ptsToU64 (iterPtr + 8#64) .full 0#64 ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToUninit (outPtr + 8#64) 24
  | some (valid, invalid, rest) =>
    ptsToU64 iterPtr .full (srcPtr + BitVec.ofNat 64 (valid.length + invalid.length)) ∗
    ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
    ptsToU64 outPtr .full srcPtr ∗
    ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 valid.length) ∗
    ptsToU64 (outPtr + 16#64) .full (srcPtr + BitVec.ofNat 64 valid.length) ∗
    ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 invalid.length)

/-- Full AAPCS64 `sret` contract for `core::str::lossy::Utf8Chunks::next` over arbitrary byte
    slices `bs`, parameterized over the 256-byte `UTF8_CHAR_WIDTH` table (`Pure.utf8WidthTabBytes`)
    and the 1-byte `0x00` sentinel (`[0#8]`). -/
@[expose] def utf8ChunksNextSpec (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧
      bs.length < 2 ^ 63 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      iterPtr.toNat + 16 ≤ 2 ^ 64 ∧
      tabAddr.toNat + 256 ≤ 2 ^ 64 ∧
      zeroAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsToU64 iterPtr .full srcPtr ∗
    ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo srcPtr dqSrc bs ∗
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗
    ptsTo zeroAddr dqZero [0#8]
  post := fun _ _ =>
    ptsTo srcPtr dqSrc bs ∗
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗
    ptsTo zeroAddr dqZero [0#8] ∗
    utf8ChunksNextOut outPtr iterPtr srcPtr bs

#derive_abi_frames utf8ChunksNextSpec

/-- Zero-table pure-ASCII AAPCS64 `sret` contract for `core::str::lossy::Utf8Chunks::next`
    (`∀ b ∈ bs, b.toNat < 0x80`), requiring neither the 256-byte width table nor the `0x00`
    sentinel in memory. -/
@[expose] def utf8ChunksNextAsciiSpec (outPtr iterPtr srcPtr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧
      (∀ b ∈ bs, b.toNat < 0x80) ∧
      bs.length < 2 ^ 63 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      iterPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsToU64 iterPtr .full srcPtr ∗
    ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo srcPtr dqSrc bs
  post := fun _ _ =>
    ptsTo srcPtr dqSrc bs ∗
    utf8ChunksNextOut outPtr iterPtr srcPtr bs

#derive_abi_frames utf8ChunksNextAsciiSpec

/-! ## 3. Shared Relocation-Free Body Proof (`+0x20..+0x1c0`, proved once) -/

private def utf8ChunksPrefixCanonId : AtomId := ⟨"__ruststd_utf8_chunks_prefix", 0⟩
private def utf8ChunksBodyCanonId : AtomId := ⟨"__ruststd_utf8_chunks_body", 0⟩

private def utf8ChunksPrefixCanonAtom : CodeAtom where
  id := utf8ChunksPrefixCanonId
  debugName := ".text.utf8_chunks_next_prefix"
  align := 4
  bytes := utf8ChunksNextPrefixBytes
  relocs := []

private def utf8ChunksBodyCanonAtom : CodeAtom where
  id := utf8ChunksBodyCanonId
  debugName := ".text.utf8_chunks_next_body"
  align := 4
  bytes := utf8ChunksNextBodyBytes
  relocs := []

private def bodyPlacement (pl : LinkPlacement) (parentId : AtomId) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      if id == utf8ChunksBodyCanonId then pl.atomAddr parentId + 0x20#64
      else if id == utf8ChunksPrefixCanonId then pl.atomAddr parentId
      else pl.atomAddr id }

private theorem uc_bv8_getLsbD_7 (b : BitVec 8) : b.getLsbD 7 = decide (128 ≤ b.toNat) := by
  bv_omega

private theorem uc_bv8_sext32_and_ff (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 255#64 = BitVec.ofNat 64 b.toNat := by
  bv_solve

private theorem uc_bv8_sext32_and_mask (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 1095216660735#64)) =
    BitVec.zeroExtend 64 b := by
  bv_solve

private theorem uc_expectedUtf8Width_le_4 (n : Nat) : Pure.expectedUtf8Width n ≤ 4 := by
  unfold Pure.expectedUtf8Width
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem uc_expectedUtf8Width_setWidth32 (n : Nat) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 (Pure.expectedUtf8Width n))).toNat =
      Pure.expectedUtf8Width n := by
  have := uc_expectedUtf8Width_le_4 n
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem uc_expectedUtf8Width_eq4_iff (b : BitVec 8) :
    Pure.expectedUtf8Width b.toNat = 4 ↔ 0xf0 ≤ b.toNat ∧ b.toNat ≤ 0xf4 := by
  have := b.isLt; unfold Pure.expectedUtf8Width
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem uc_expectedUtf8Width_eq3_iff (b : BitVec 8) :
    Pure.expectedUtf8Width b.toNat = 3 ↔ 0xe0 ≤ b.toNat ∧ b.toNat ≤ 0xef := by
  have := b.isLt; unfold Pure.expectedUtf8Width
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem uc_expectedUtf8Width_eq2_iff (b : BitVec 8) :
    Pure.expectedUtf8Width b.toNat = 2 ↔ 0xc2 ≤ b.toNat ∧ b.toNat ≤ 0xdf := by
  have := b.isLt; unfold Pure.expectedUtf8Width
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem uc_expectedUtf8Width_eq0_iff (b : BitVec 8) :
    Pure.expectedUtf8Width b.toNat = 0 ↔
      (0x80 ≤ b.toNat ∧ b.toNat ≤ 0xc1) ∨ 0xf5 ≤ b.toNat := by
  have := b.isLt; unfold Pure.expectedUtf8Width
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem uc_bv8_sxtb32_eq (b : BitVec 8) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
        (if b.getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) =
    BitVec.signExtend 32 b := by bv_solve

private theorem uc_bv8_sext_toNat (b : BitVec 8) (w : Nat) (hw : 8 ≤ w) :
    (BitVec.signExtend w b).toNat = if b.toNat < 128 then b.toNat else 2 ^ w - 256 + b.toNat := by
  have hlt := b.isLt
  have hpow : 256 ≤ 2 ^ w := by
    have : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw; omega
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.msb_eq_decide]
  by_cases hb : b.toNat < 128
  · have hmsb : ¬ (2 ^ (8 - 1) ≤ b.toNat) := by omega
    simp [hb, hmsb]
  · have hmsb : 2 ^ (8 - 1) ≤ b.toNat := by omega
    simp [hb, hmsb]; omega

private theorem uc_bv8_sext32_toNat (b : BitVec 8) :
    (BitVec.signExtend 32 b).toNat = if b.toNat < 128 then b.toNat else b.toNat + 4294967040 := by
  rw [uc_bv8_sext_toNat b 32 (by decide)]; split <;> omega

private theorem uc_bv8_sext33_toNat (b : BitVec 8) :
    (BitVec.signExtend 33 (BitVec.signExtend 32 b)).toNat =
      if b.toNat < 128 then b.toNat else b.toNat + 8589934336 := by
  have hlt := b.isLt
  have hs := uc_bv8_sext32_toNat b
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide, hs]
  by_cases hb : b.toNat < 128
  · have hmsb : decide (2 ^ (32 - 1) ≤ b.toNat) = false := decide_eq_false (by omega)
    simp only [hb, ↓reduceIte, hmsb, Bool.false_eq_true, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 33)
  · have hmsb : decide (2 ^ (32 - 1) ≤ b.toNat + 4294967040) = true := decide_eq_true (by omega)
    have hdiff : 2 ^ 33 - 2 ^ 32 = 4294967296 := by decide
    simp only [hb, ↓reduceIte, hmsb, hdiff]
    have hm : (b.toNat + 4294967040) % 2 ^ 33 = b.toNat + 4294967040 :=
      Nat.mod_eq_of_lt (by omega)
    omega

private theorem uc_bv8_addPState_small (b : BitVec 8) (k : Nat) (hk0 : 0 < k) (hk : k < 128) :
    addPState (BitVec.signExtend 32 b) (BitVec.ofNat 32 k) =
      { n := decide (128 ≤ b.toNat ∧ b.toNat + k < 256)
        z := decide (b.toNat + k = 256)
        c := decide (128 ≤ b.toNat ∧ 256 ≤ b.toNat + k)
        v := false } := by
  have hlt := b.isLt
  have hs := uc_bv8_sext32_toNat b
  have hs33 := uc_bv8_sext33_toNat b
  have hk33 : (BitVec.signExtend 33 (BitVec.ofNat 32 k)).toNat = k := by
    have hmsb : (BitVec.ofNat 32 k).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp; omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  let x := BitVec.signExtend 32 b
  let y := BitVec.ofNat 32 k
  let usum : BitVec 33 := 0#33 + (y.zeroExtend 33 + x.zeroExtend 33)
  let ssum : BitVec 33 := 0#33 + (y.signExtend 33 + x.signExtend 33)
  let res : BitVec 32 := usum.truncate 32
  have husum : usum.toNat =
      k + (if b.toNat < 128 then b.toNat else b.toNat + 4294967040) := by
    simp only [usum, x, y, BitVec.zero_add, BitVec.zeroExtend,
      BitVec.toNat_add, BitVec.toNat_setWidth, hs, BitVec.toNat_ofNat]
    split <;> omega
  have hres : res.toNat =
      if b.toNat < 128 then b.toNat + k
      else if b.toNat + k < 256 then b.toNat + k + 4294967040
      else b.toNat + k - 256 := by
    simp only [res, BitVec.truncate, BitVec.toNat_setWidth, husum]
    split
    · omega
    · split <;> omega
  have hssum : ssum.toNat =
      (k + (if b.toNat < 128 then b.toNat else b.toNat + 8589934336)) % 2 ^ 33 := by
    simp only [ssum, x, y, BitVec.zero_add, BitVec.toNat_add, hs33, hk33]
  have hn : res.msb = decide (128 ≤ b.toNat ∧ b.toNat + k < 256) := by
    rw [BitVec.msb_eq_decide, hres]
    split
    · exact decide_eq_decide.mpr (by omega)
    · split <;> exact decide_eq_decide.mpr (by omega)
  have hz : (res == 0#32) = decide (b.toNat + k = 256) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, BitVec.toNat_eq, hres, decide_eq_true_eq]
    simp only [BitVec.toNat_ofNat]
    split
    · omega
    · split <;> omega
  have hc : usum.msb = decide (128 ≤ b.toNat ∧ 256 ≤ b.toNat + k) := by
    rw [BitVec.msb_eq_decide, husum]
    split <;> exact decide_eq_decide.mpr (by omega)
  have hv : (ssum.msb != res.msb) = false := by
    rw [bne_eq_false_iff_eq, BitVec.msb_eq_decide, BitVec.msb_eq_decide, hssum, hres]
    split
    · exact decide_eq_decide.mpr (by omega)
    · split <;> exact decide_eq_decide.mpr (by omega)
  change PState.mk res.msb (res == 0#32) usum.msb (ssum.msb != res.msb) = _
  exact congr (congr (congr (congrArg PState.mk hn) hz) hc) hv

private theorem uc_bv8_addPState_LE_65 (b : BitVec 8) :
    ConditionHolds .LE (addPState (BitVec.signExtend 32 b) (BitVec.truncate 32 65#64)) =
      Pure.isCont b := by
  rw [show BitVec.truncate 32 65#64 = BitVec.ofNat 32 65 from rfl,
    uc_bv8_addPState_small b 65 (by decide) (by decide)]
  apply Bool.eq_iff_iff.mpr; have := b.isLt
  simp [ConditionHolds, Pure.isCont, BitVec.le_def]; omega

private theorem uc_bv8_addPState_GT_65 (b : BitVec 8) :
    ConditionHolds .GT (addPState (BitVec.signExtend 32 b) (BitVec.truncate 32 65#64)) =
      !Pure.isCont b := by
  rw [show BitVec.truncate 32 65#64 = BitVec.ofNat 32 65 from rfl,
    uc_bv8_addPState_small b 65 (by decide) (by decide)]
  apply Bool.eq_iff_iff.mpr; have := b.isLt
  simp [ConditionHolds, Pure.isCont, BitVec.le_def]; omega

private theorem uc_bv8_addPState_LE_97 (b : BitVec 8) :
    ConditionHolds .LE (addPState (BitVec.signExtend 32 b) (BitVec.truncate 32 97#64)) =
      (Pure.isCont b && b ≤ 0x9f#8) := by
  rw [show BitVec.truncate 32 97#64 = BitVec.ofNat 32 97 from rfl,
    uc_bv8_addPState_small b 97 (by decide) (by decide)]
  apply Bool.eq_iff_iff.mpr; have := b.isLt
  simp [ConditionHolds, Pure.isCont, BitVec.le_def]; omega

private theorem uc_bv8_addPState_LE_113 (b : BitVec 8) :
    ConditionHolds .LE (addPState (BitVec.signExtend 32 b) (BitVec.truncate 32 113#64)) =
      (Pure.isCont b && b ≤ 0x8f#8) := by
  rw [show BitVec.truncate 32 113#64 = BitVec.ofNat 32 113 from rfl,
    uc_bv8_addPState_small b 113 (by decide) (by decide)]
  apply Bool.eq_iff_iff.mpr; have := b.isLt
  simp [ConditionHolds, Pure.isCont, BitVec.le_def]; omega

private theorem uc_bv8_addPState_GE_64 (b : BitVec 8) :
    ConditionHolds .GE (addPState (BitVec.signExtend 32 b) (BitVec.truncate 32 64#64)) =
      !Pure.isCont b := by
  rw [show BitVec.truncate 32 64#64 = BitVec.ofNat 32 64 from rfl,
    uc_bv8_addPState_small b 64 (by decide) (by decide)]
  apply Bool.eq_iff_iff.mpr; have := b.isLt
  simp [ConditionHolds, Pure.isCont, BitVec.le_def]; omega

private theorem uc_bv8_addPState_LT_64 (b : BitVec 8) :
    ConditionHolds .LT (addPState (BitVec.signExtend 32 b) (BitVec.truncate 32 64#64)) =
      Pure.isCont b := by
  rw [show BitVec.truncate 32 64#64 = BitVec.ofNat 32 64 from rfl,
    uc_bv8_addPState_small b 64 (by decide) (by decide)]
  apply Bool.eq_iff_iff.mpr; have := b.isLt
  simp [ConditionHolds, Pure.isCont, BitVec.le_def]; omega

private theorem uc_bv8_and_fe_32 (b : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1090921693438#64)).toNat =
      b.toNat - b.toNat % 2 := by
  have h : BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1090921693438#64) =
      BitVec.zeroExtend 32 (b &&& 0xfe#8) := by bv_solve
  rw [h, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have h2 : (b &&& 0xfe#8).toNat = b.toNat - b.toNat % 2 := by
    have hlt := b.isLt
    have hmask : (b &&& 0xfe#8).toNat = (b.toNat / 2) * 2 := by
      have : b &&& 0xfe#8 = (b >>> 1) <<< 1 := by bv_solve
      rw [this]; bv_omega
    omega
  rw [h2]; have := b.isLt; omega

private theorem uc_bv8_and_e0_eq_a0 (b : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 962072674528#64) == BitVec.truncate 32 160#64) =
      (0xa0#8 ≤ b && Pure.isCont b) := by bv_solve

local macro "uc_byte8_decide " b:term : tactic =>
  `(tactic| (
    generalize ($b : BitVec 8) = b_tmp
    revert b_tmp
    first
    | (intro b_tmp
       have hb_lt : b_tmp.toNat < 256 := b_tmp.isLt
       have hw_le : Pure.expectedUtf8Width b_tmp.toNat ≤ 4 := uc_expectedUtf8Width_le_4 b_tmp.toNat
       try simp only [uc_bv8_sxtb32_eq]
       try simp only [
         uc_bv8_addPState_LE_65, uc_bv8_addPState_GT_65,
         uc_bv8_addPState_LE_97, uc_bv8_addPState_LE_113,
         uc_bv8_addPState_GE_64, uc_bv8_addPState_LT_64, uc_bv8_and_e0_eq_a0]
       try simp only [
         Pure.isCont, uc_bv8_getLsbD_7,
         Bool.and_eq_true, Bool.and_eq_false_iff,
         Bool.not_eq_true', Bool.not_eq_false',
         decide_eq_true_eq, decide_eq_false_iff_not,
         beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ne_eq,
         BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq]
       try simp only [uc_bv8_and_fe_32]
       try simp only [BitVec.truncate, BitVec.zeroExtend]
       try simp only [uc_expectedUtf8Width_setWidth32]
       try simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
         Nat.reducePow, Nat.reduceMod]
       try simp only [
         uc_expectedUtf8Width_eq4_iff, uc_expectedUtf8Width_eq3_iff,
         uc_expectedUtf8Width_eq2_iff, uc_expectedUtf8Width_eq0_iff]
       intros
       omega)
    | exact Pure.ofAllByte8Forall (by decide +kernel)))

private theorem uc_flatMap_leBytes32_length (ws : List (BitVec 32)) :
    (ws.flatMap Arm64.leBytes32).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32).length = 4 * (rest.length + 1)
    rw [List.length_append, ih]
    change 4 + 4 * rest.length = 4 * (rest.length + 1); omega

private theorem uc_word32OfBytesLE_flatMap (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    word32OfBytesLE (ws.flatMap Arm64.leBytes32) (4 * i) = ws[i]'hi := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      change word32OfBytesLE (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32) 0 = w
      exact word32OfBytesLE_append_leBytes32_zero w (rest.flatMap Arm64.leBytes32)
    | succ k =>
      change word32OfBytesLE (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32) (4 * (k + 1)) =
        rest[k]'(Nat.lt_of_succ_lt_succ hi)
      rw [show 4 * (k + 1) = 4 + 4 * k by omega,
        ← word32OfBytesLE_drop (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32) 4 (4 * k)]
      have hdrop : (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32).drop 4 =
          rest.flatMap Arm64.leBytes32 := by simp [Arm64.leBytes32]
      rw [hdrop]; exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem uc_readSlice_one {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    readSlice bs i 1 = [bs[i]'hi] := by
  unfold readSlice
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

private theorem uc_ptsToUninit_split_8_24 (a : BitVec 64) :
    ptsToUninit a 32 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 24) := by
  rw [show (32 : Nat) = 8 + 24 by decide, ptsToUninit_add (by decide)]

private theorem uc_ptsToUninit_split_16_16 (a : BitVec 64) :
    ptsToUninit a 32 = (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16) := by
  rw [show (32 : Nat) = 16 + 16 by decide, ptsToUninit_add (by decide)]

private theorem uc_ptsTo_pair_split (a v0 v1 : BitVec 64) :
    ptsTo a .full (leBytes64 v0 ++ leBytes64 v1) =
      (ptsToU64 a .full v0 ∗ ptsToU64 (a + 8#64) .full v1) := by
  dsimp only [ptsToU64]
  have h16 : (leBytes64 v0).length + (leBytes64 v1).length ≤ 2 ^ 64 := by simp [leBytes64]
  rw [ptsTo_append h16]; simp [leBytes64]

private theorem uc_bv64_lt_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = decide (a < b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt hb
  by_cases h : a < b <;> simp [BitVec.lt_def, ha', hb', h]

private theorem uc_bv64_le_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = decide (a ≤ b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt hb
  by_cases h : a ≤ b <;> simp [BitVec.le_def, ha', hb', h]

private theorem uc_bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem uc_regsOwn_set_x15_x16 {rb : MachineRegs} {v15 v16 : BitVec 64}
    (h15 : rb.x15 = v15) (h16 : rb.x16 = v16) :
    regsOwn rb = regsOwn { rb with x15 := v15, x16 := v16 } := by
  subst h15; subst h16; cases rb; rfl

private theorem uc_regsOwn_set_x16 {rb : MachineRegs} {v16 : BitVec 64} (h16 : rb.x16 = v16) :
    regsOwn rb = regsOwn { rb with x16 := v16 } := by
  subst h16; cases rb; rfl

/-- Byte read by `next_or_zero(bs, j)`: `bs[j]` when `j < bs.length`, else `0#8`. -/
private def ucNextOrZero (bs : List (BitVec 8)) (j : Nat) : BitVec 8 :=
  if hj : j < bs.length then bs[j]'hj else 0#8

private theorem ucNextOrZero_ne_zero_lt {bs : List (BitVec 8)} {j : Nat}
    (hne : ucNextOrZero bs j ≠ 0#8) : j < bs.length := by
  unfold ucNextOrZero at hne
  split at hne
  · assumption
  · exact absurd rfl hne

private theorem ucNextOrZero_drop_of_ne_zero {bs : List (BitVec 8)} {j : Nat}
    (hne : ucNextOrZero bs j ≠ 0#8) :
    bs.drop j = ucNextOrZero bs j :: bs.drop (j + 1) := by
  have hj := ucNextOrZero_ne_zero_lt hne
  simp only [ucNextOrZero, hj, ↓reduceDIte]
  exact List.drop_eq_getElem_cons hj

private theorem ucNextOrZero_drop_match {bs : List (BitVec 8)} {j : Nat} {P : BitVec 8 → Prop}
    (h : P (ucNextOrZero bs j)) :
    match bs.drop j with | b :: _ => P b | [] => True := by
  by_cases hj : j < bs.length
  · rw [List.drop_eq_getElem_cons hj]
    simpa [ucNextOrZero, hj] using h
  · rw [List.drop_eq_nil_of_le (by omega)]; trivial

private def ucTables (useTables : Bool) (tabAddr zeroAddr : BitVec 64)
    (dqTab dqZero : Dfrac) : SepProp :=
  if useTables then
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8]
  else emp

private structure UcBounds (useTables : Bool) (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (bs : List (BitVec 8)) : Prop where
  len_lt : bs.length < 2 ^ 63
  src_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64
  out_bnd : outPtr.toNat + 32 ≤ 2 ^ 64
  iter_bnd : iterPtr.toNat + 16 ≤ 2 ^ 64
  tab_bnd : useTables = true → tabAddr.toNat + 256 ≤ 2 ^ 64
  zero_bnd : useTables = true → zeroAddr.toNat + 1 ≤ 2 ^ 64
  ascii_of_noTables : useTables = false → ∀ b ∈ bs, b.toNat < 0x80

private structure UcRegs (rb0 : MachineRegs) (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (len : Nat) (rb : MachineRegs) : Prop where
  cs : CalleeSavedPreserved rb0 rb
  hx30 : rb.x30 = rb0.x30
  hx0 : rb.x0 = iterPtr
  hx8 : rb.x8 = outPtr
  hx9 : rb.x9 = srcPtr
  hx10 : rb.x10 = BitVec.ofNat 64 len
  hx13 : rb.x13 = tabAddr
  hx14 : rb.x14 = zeroAddr

private theorem ucRegs_step {rb0 : MachineRegs}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64} {len : Nat} {rb rb1 : MachineRegs}
    (h : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr len rb)
    (hcs : CalleeSavedPreserved rb rb1 := by constructor <;> rfl)
    (hx30 : rb1.x30 = rb0.x30 ∨ rb1.x30 = rb.x30 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx0 : rb1.x0 = iterPtr ∨ rb1.x0 = rb.x0 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx8 : rb1.x8 = outPtr ∨ rb1.x8 = rb.x8 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx9 : rb1.x9 = srcPtr ∨ rb1.x9 = rb.x9 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx10 : rb1.x10 = BitVec.ofNat 64 len ∨ rb1.x10 = rb.x10 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx13 : rb1.x13 = tabAddr ∨ rb1.x13 = rb.x13 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx14 : rb1.x14 = zeroAddr ∨ rb1.x14 = rb.x14 :=
      by first | exact Or.inl rfl | exact Or.inr rfl) :
    UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr len rb1 :=
  ⟨CalleeSavedPreserved.trans h.cs hcs,
   hx30.elim id (·.trans h.hx30),
   hx0.elim id (·.trans h.hx0),
   hx8.elim id (·.trans h.hx8),
   hx9.elim id (·.trans h.hx9),
   hx10.elim id (·.trans h.hx10),
   hx13.elim id (·.trans h.hx13),
   hx14.elim id (·.trans h.hx14)⟩

private abbrev ucBodyPost (useTables : Bool) (rb0 : MachineRegs)
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
      (ptsTo srcPtr dqSrc bs ∗
       ucTables useTables tabAddr zeroAddr dqTab dqZero ∗
       utf8ChunksNextOut outPtr iterPtr srcPtr bs)

private abbrev ucBodyState (useTables : Bool) (plB : LinkPlacement) (rb0 rb : MachineRegs)
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  CodeAtomLoaded utf8ChunksBodyCanonAtom plB ∗
  regsOwn rb ∗ StackBelow rb0.sp 0 ∗
  ptsToUninit outPtr 32 ∗
  ptsToU64 iterPtr .full srcPtr ∗
  ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
  ptsTo srcPtr dqSrc bs ∗
  ucTables useTables tabAddr zeroAddr dqTab dqZero

/-- Core 1-byte load stepper at body offset `off` when the target pointer is `next_or_zero(bs, j)`. -/
private theorem uc_step_nextOrZero_core {onExit : ProcessOutcome → Prop}
    {plB : LinkPlacement} {rb0 rb : MachineRegs}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {j off : Nat}
    {w : BitVec 32} {inst : Instr} {rb' : BitVec 8 → MachineRegs}
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ utf8ChunksBodyCanonAtom.bytes.length)
    (hw : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes off = w)
    (hdec : Arm64.decode w = some inst) (hsp : checkMemSPAligned inst rb = true)
    (hj_lt64 : j < 2 ^ 64) (hlen_lt64 : bs.length < 2 ^ 64)
    (_hsrc_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64)
    (haddr : evalMemReadAddr? (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off) inst rb =
      some (if decide (BitVec.ofNat 64 j < BitVec.ofNat 64 bs.length) = true
            then srcPtr + BitVec.ofNat 64 j else zeroAddr, 1))
    (hfin : ∀ b : BitVec 8,
      evalMemReadFinish? (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off) inst rb [b] =
        some (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4), rb' b))
    (hcont : Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4))
      (ucBodyState true plB rb0 (rb' (ucNextOrZero bs j))
        outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off)
      (ucBodyState true plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hcode : CodeAtomLoaded utf8ChunksBodyCanonAtom plB ⊢
      CodeAtomLoaded utf8ChunksBodyCanonAtom plB := Entails.refl _
  dsimp only [ucBodyState, ucTables]
  simp only [↓reduceIte]
  by_cases hj : j < bs.length
  · have hlt : decide (BitVec.ofNat 64 j < BitVec.ofNat 64 bs.length) = true := by
      rw [uc_bv64_lt_iff_nat hj_lt64 hlen_lt64]; exact decide_eq_true hj
    have haddr' : evalMemReadAddr? (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off)
        inst rb = some (srcPtr + BitVec.ofNat 64 j, 1) := by rw [hlt] at haddr; simpa using haddr
    have hnz : ucNextOrZero bs j = bs[j]'hj := by simp [ucNextOrZero, hj]
    ptsTo_focus srcPtr j 1
    have hbyte : ptsTo (srcPtr + BitVec.ofNat 64 j) dqSrc (readSlice bs j 1) =
        ptsTo (srcPtr + BitVec.ofNat 64 j) dqSrc [bs[j]'hj] := by rw [uc_readSlice_one hj]
    sep_rw [hbyte]
    let R1 : SepProp :=
      PtsToFocusedRest srcPtr dqSrc bs j 1 ∗ StackBelow rb0.sp 0 ∗ ptsToUninit outPtr 32 ∗
      ptsToU64 iterPtr .full srcPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8]
    refine Reaches.mono_pre (P' := CodeAtomLoaded utf8ChunksBodyCanonAtom plB ∗ regsOwn rb ∗
        ptsTo (srcPtr + BitVec.ofNat 64 j) dqSrc [bs[j]'hj] ∗ R1) (by dsimp only [R1]; sep_perm)
      (step_atom_memRead_noReloc (off := off) (inst := inst) (rb' := rb' (bs[j]'hj))
        (nextPc := plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4))
        (addr := srcPtr + BitVec.ofNat 64 j) (dq := dqSrc) (bs := [bs[j]'hj]) (width := 1) (R := R1)
        hcode hoff_al hoff_bnd rfl (by decide) (by rw [hw]; exact hdec) hsp haddr' rfl
        (hfin (bs[j]'hj)) ?_)
    dsimp only [R1]; sep_rw [← hbyte]; ptsTo_unfocus srcPtr; rw [← hnz]
    exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm) hcont
  · have hlt : decide (BitVec.ofNat 64 j < BitVec.ofNat 64 bs.length) = false := by
      rw [uc_bv64_lt_iff_nat hj_lt64 hlen_lt64]; exact decide_eq_false hj
    have haddr' : evalMemReadAddr? (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off)
        inst rb = some (zeroAddr, 1) := by rw [hlt] at haddr; simpa using haddr
    have hnz : ucNextOrZero bs j = 0#8 := by simp [ucNextOrZero, hj]
    let R0 : SepProp :=
      StackBelow rb0.sp 0 ∗ ptsToUninit outPtr 32 ∗
      ptsToU64 iterPtr .full srcPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo srcPtr dqSrc bs ∗ ptsTo tabAddr dqTab Pure.utf8WidthTabBytes
    refine Reaches.mono_pre (P' := CodeAtomLoaded utf8ChunksBodyCanonAtom plB ∗ regsOwn rb ∗
        ptsTo zeroAddr dqZero [0#8] ∗ R0) (by dsimp only [R0]; sep_perm)
      (step_atom_memRead_noReloc (off := off) (inst := inst) (rb' := rb' 0#8)
        (nextPc := plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4))
        (addr := zeroAddr) (dq := dqZero) (bs := [0#8]) (width := 1) (R := R0)
        hcode hoff_al hoff_bnd rfl (by decide) (by rw [hw]; exact hdec) hsp haddr' rfl
        (hfin 0#8) ?_)
    dsimp only [R0]; rw [hnz] at hcont
    exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm) hcont

private theorem uc_evalMemReadFinish_ldrsb15 (pc : BitVec 64) (rb : MachineRegs) (b : BitVec 8) :
    evalMemReadFinish? pc (.ldr .W32 .B8 true (.gpr 15#5) (.Offset (.gpr 15#5) 0#64)) rb [b] =
      some (pc + 4#64, { rb with x15 := BitVec.zeroExtend 64 (BitVec.signExtend 32 b) }) := by
  have hval : BitVec.zeroExtend 64 (BitVec.truncate 32 (b.signExtend 64)) =
      BitVec.zeroExtend 64 (BitVec.signExtend 32 b) := by bv_solve
  have hwg : ∀ v : BitVec 64, rb.writeGpr 15#5 v = { rb with x15 := v } := fun _ => rfl
  change some (pc + 4#64,
      rb.writeGpr 15#5 (BitVec.zeroExtend 64 (BitVec.truncate 32 (b.signExtend 64)))) = _
  rw [hwg, hval]

private theorem uc_evalMemReadFinish_ldrb16 (pc : BitVec 64) (rb : MachineRegs) (b : BitVec 8) :
    evalMemReadFinish? pc (.ldr .W32 .B8 false (.gpr 16#5) (.Offset (.gpr 16#5) 0#64)) rb [b] =
      some (pc + 4#64, { rb with x16 := BitVec.zeroExtend 64 b }) := by
  have hval : BitVec.zeroExtend 64 (BitVec.truncate 32 (b.zeroExtend 64)) =
      BitVec.zeroExtend 64 b := by bv_solve
  have hwg : ∀ v : BitVec 64, rb.writeGpr 16#5 v = { rb with x16 := v } := fun _ => rfl
  change some (pc + 4#64,
      rb.writeGpr 16#5 (BitVec.zeroExtend 64 (BitVec.truncate 32 (b.zeroExtend 64)))) = _
  rw [hwg, hval]

/-- Step `ldrsb w15, [x15]` (`0x39c001ef`) at `off` when `rb.x15` holds `next_or_zero(bs, j)`. -/
private theorem uc_step_ldrsb_x15_nextOrZero {onExit : ProcessOutcome → Prop}
    {plB : LinkPlacement} {rb0 : MachineRegs} (rb : MachineRegs)
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {j off : Nat}
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ utf8ChunksBodyCanonAtom.bytes.length)
    (hw : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes off = 0x39c001ef#32)
    (hj_lt64 : j < 2 ^ 64) (hlen_lt64 : bs.length < 2 ^ 64)
    (_hsrc_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64)
    (hx15 : rb.x15 =
      if decide (BitVec.ofNat 64 j < BitVec.ofNat 64 bs.length) = true
      then srcPtr + BitVec.ofNat 64 j else zeroAddr)
    (hcont : Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4))
      (ucBodyState true plB rb0
        { rb with x15 := BitVec.zeroExtend 64 (BitVec.signExtend 32 (ucNextOrZero bs j)) }
        outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off)
      (ucBodyState true plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hnextPc : plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off + 4#64 =
      plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  exact uc_step_nextOrZero_core (inst := .ldr .W32 .B8 true (.gpr 15#5) (.Offset (.gpr 15#5) 0#64))
    (rb' := fun b => { rb with x15 := BitVec.zeroExtend 64 (BitVec.signExtend 32 b) })
    hoff_al hoff_bnd hw (by decide) rfl hj_lt64 hlen_lt64 _hsrc_bnd
    (by simp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
          MemWidth.bytes, hx15, BitVec.add_zero]; rfl)
    (fun b => by rw [uc_evalMemReadFinish_ldrsb15, hnextPc]) hcont

/-- Step `ldrb w16, [x16]` (`0x39400210`) at `off` when `rb.x16` holds `next_or_zero(bs, j)`. -/
private theorem uc_step_ldrb_x16_nextOrZero {onExit : ProcessOutcome → Prop}
    {plB : LinkPlacement} {rb0 : MachineRegs} (rb : MachineRegs)
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {j off : Nat}
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ utf8ChunksBodyCanonAtom.bytes.length)
    (hw : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes off = 0x39400210#32)
    (hj_lt64 : j < 2 ^ 64) (hlen_lt64 : bs.length < 2 ^ 64)
    (_hsrc_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64)
    (hx16 : rb.x16 =
      if decide (BitVec.ofNat 64 j < BitVec.ofNat 64 bs.length) = true
      then srcPtr + BitVec.ofNat 64 j else zeroAddr)
    (hcont : Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4))
      (ucBodyState true plB rb0
        { rb with x16 := BitVec.zeroExtend 64 (ucNextOrZero bs j) }
        outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off)
      (ucBodyState true plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hnextPc : plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 off + 4#64 =
      plB.atomAddr utf8ChunksBodyCanonAtom.id + BitVec.ofNat 64 (off + 4) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  exact uc_step_nextOrZero_core (inst := .ldr .W32 .B8 false (.gpr 16#5) (.Offset (.gpr 16#5) 0#64))
    (rb' := fun b => { rb with x16 := BitVec.zeroExtend 64 b })
    hoff_al hoff_bnd hw (by decide) rfl hj_lt64 hlen_lt64 _hsrc_bnd
    (by simp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr,
          MemWidth.bytes, hx16, BitVec.add_zero]; rfl)
    (fun b => by rw [uc_evalMemReadFinish_ldrb16, hnextPc]) hcont

/-- Non-empty exit block at body `+0x178` (full `+0x198`). -/
private theorem ucBody_exit_178 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {useTables : Bool} {rb0 rb : MachineRegs}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {v e : Nat}
    (hb : UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hr : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb)
    (hne : bs ≠ [])
    (hscan : Pure.utf8ChunkScan bs = (v, e))
    (hx11 : rb.x11 = BitVec.ofNat 64 v)
    (hx12 : rb.x12 = BitVec.ofNat 64 (v + e)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x178#64)
      (ucBodyState useTables plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hspec := Pure.utf8ChunkScan_spec bs
  rw [hscan] at hspec
  have hve_le : v + e ≤ bs.length := hspec.1
  have hlen_lt : bs.length < 2 ^ 64 := by have := hb.len_lt; omega
  have hsub_rest : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (v + e) =
      BitVec.ofNat 64 (bs.length - (v + e)) := uc_bv64_sub_ofNat hve_le hlen_lt
  have hsub_inv : BitVec.ofNat 64 (v + e) - BitVec.ofNat 64 v = BitVec.ofNat 64 e := by
    simpa [Nat.add_sub_cancel_left] using uc_bv64_sub_ofNat (a := v + e) (b := v) (by omega) (by omega)
  have hnext : Pure.utf8ChunkNext bs = some (bs.take v, (bs.drop v).take e, bs.drop (v + e)) := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b0 r1 => simp [Pure.utf8ChunkNext, hscan]
  have hvl : (bs.take v).length = v := by simp [List.length_take]; omega
  have hel : ((bs.drop v).take e).length = e := by simp [List.length_take, List.length_drop]; omega
  have hrl : (bs.drop (v + e)).length = bs.length - (v + e) := by simp [List.length_drop]
  have hout_eq : utf8ChunksNextOut outPtr iterPtr srcPtr bs =
      (ptsToU64 iterPtr .full (srcPtr + BitVec.ofNat 64 (v + e)) ∗
       ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 (bs.length - (v + e))) ∗
       ptsToU64 outPtr .full srcPtr ∗
       ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 v) ∗
       ptsToU64 (outPtr + 16#64) .full (srcPtr + BitVec.ofNat 64 v) ∗
       ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 e)) := by
    unfold utf8ChunksNextOut; rw [hnext]; dsimp only []; rw [hvl, hel, hrl]
  have hpost_eq : ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs =
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        (ptsTo srcPtr dqSrc bs ∗ ucTables useTables tabAddr zeroAddr dqTab dqZero ∗
         (ptsToU64 iterPtr .full (srcPtr + BitVec.ofNat 64 (v + e)) ∗
          ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 (bs.length - (v + e))) ∗
          ptsToU64 outPtr .full srcPtr ∗
          ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 v) ∗
          ptsToU64 (outPtr + 16#64) .full (srcPtr + BitVec.ofNat 64 v) ∗
          ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 e)))) := by
    funext pc'; dsimp only [ucBodyPost]; rw [hout_eq]
  rw [hpost_eq]
  dsimp only [ucBodyState]
  norm_regs
  conv => arg 3; rw [hr.hx0, hr.hx8, hr.hx9, hr.hx10, hx11, hx12]
  sep_rw [uc_ptsToUninit_split_16_16 outPtr]
  sep_rw [← uc_ptsTo_pair_split iterPtr srcPtr (BitVec.ofNat 64 bs.length)]
  sym_steps to 0x194
  sep_rw [uc_ptsTo_pair_split outPtr srcPtr (BitVec.ofNat 64 v)]
  sep_rw [uc_ptsTo_pair_split iterPtr (srcPtr + BitVec.ofNat 64 (v + e))
    (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (v + e))]
  sep_rw [uc_ptsTo_pair_split (outPtr + 16#64) (srcPtr + BitVec.ofNat 64 v)
    (BitVec.ofNat 64 (v + e) - BitVec.ofNat 64 v)]
  have ha24 : outPtr + 16#64 + 8#64 = outPtr + 24#64 := by bv_solve
  conv => arg 3; rw [hsub_rest, hsub_inv, ha24]
  have hcs := hr.cs
  have hx30 := hr.hx30
  sym_ret

/-- Exit with invalid prefix of length `e` (`1..3`) at index `i`. -/
private theorem ucBody_exit_err {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {rb0 rb : MachineRegs} {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {i e : Nat}
    (hb : UcBounds true outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hr : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb)
    (hi : i < bs.length)
    (hstep : Pure.utf8StepPrefix (bs.drop i) = .inr e)
    (hscan_i : Pure.utf8ChunkScan bs =
      (i + (Pure.utf8ChunkScan (bs.drop i)).1, (Pure.utf8ChunkScan (bs.drop i)).2))
    (hx11 : rb.x11 = BitVec.ofNat 64 i) (hx12 : rb.x12 = BitVec.ofNat 64 (i + e)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x178#64)
      (ucBodyState true plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdrop_ne : bs.drop i ≠ [] := by rw [List.drop_eq_getElem_cons hi]; exact List.cons_ne_nil _ _
  rw [Pure.utf8ChunkScan_step_invalid hdrop_ne hstep] at hscan_i
  exact ucBody_exit_178 hb hr hne (by simpa using hscan_i) hx11 hx12

/-- Empty-input exit block at body `+0x198` (full `+0x1b8`). -/
private theorem ucBody_empty_198 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {useTables : Bool} {rb0 rb : MachineRegs}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac}
    (hcs : CalleeSavedPreserved rb0 rb) (hx30 : rb.x30 = rb0.x30) (hx8 : rb.x8 = outPtr) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x198#64)
      (ucBodyState useTables plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero [])
      (ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero []) := by
  have hout_eq : utf8ChunksNextOut outPtr iterPtr srcPtr [] =
      (ptsToU64 iterPtr .full srcPtr ∗ ptsToU64 (iterPtr + 8#64) .full 0#64 ∗
       ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 24) := rfl
  have hpost_eq : ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero [] =
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        (ptsTo srcPtr dqSrc [] ∗ ucTables useTables tabAddr zeroAddr dqTab dqZero ∗
         (ptsToU64 iterPtr .full srcPtr ∗ ptsToU64 (iterPtr + 8#64) .full 0#64 ∗
          ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 24))) := by
    funext pc'; dsimp only [ucBodyPost]; rw [hout_eq]
  rw [hpost_eq]
  dsimp only [ucBodyState, List.length_nil]
  norm_regs
  conv => arg 3; rw [hx8]
  sep_rw [uc_ptsToUninit_split_8_24 outPtr]
  sym_steps to 0x19c
  sym_ret

/-- Advance step at body `+0x008` (`cmp x12, x10; mov x11, x12; b.hs +0x178`). -/
private theorem ucBody_advance_008 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {useTables : Bool} {rb0 rb : MachineRegs}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {i k : Nat}
    (hb : UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hr : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb)
    (hne : bs ≠ []) (hik_le : i + k ≤ bs.length)
    (hscan_eq : Pure.utf8ChunkScan bs =
      (i + k + (Pure.utf8ChunkScan (bs.drop (i + k))).1, (Pure.utf8ChunkScan (bs.drop (i + k))).2))
    (hx12 : rb.x12 = BitVec.ofNat 64 (i + k))
    (hloop : ∀ (rbN : MachineRegs),
      i + k < bs.length →
      UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rbN →
      rbN.x11 = BitVec.ofNat 64 (i + k) →
      Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x014#64)
        (ucBodyState useTables plB rb0 rbN outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
        (ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x008#64)
      (ucBodyState useTables plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hlen_lt : bs.length < 2 ^ 64 := by have := hb.len_lt; omega
  dsimp only [ucBodyState]
  norm_regs
  conv => arg 3; rw [hr.hx10, hx12]
  sym_steps to 0x010
  sym_branch hhs
  · rw [uc_bv64_le_iff_nat hlen_lt (by omega)] at hhs
    have hik_eq : i + k = bs.length := by have := of_decide_eq_true hhs; omega
    have hdrop : bs.drop (i + k) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, Pure.utf8ChunkScan_nil] at hscan_eq
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [ucBodyState]; sep_frame)
      (ucBody_exit_178 hb (ucRegs_step hr) hne (by simpa using hscan_eq) rfl (by simp [rb1]))
  · rw [uc_bv64_le_iff_nat hlen_lt (by omega)] at hhs
    have hik_lt : i + k < bs.length := by have := of_decide_eq_false hhs; omega
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [ucBodyState]; sep_frame)
      (hloop rb1 hik_lt (ucRegs_step hr) rfl)

/-- 3-byte continuation check at body `+0x104` (full `+0x124`). -/
private theorem ucBody_3byte_104 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {rb0 rb : MachineRegs} {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {i : Nat} {b0 b1 : BitVec 8}
    (hb : UcBounds true outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hr : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb)
    (hi1 : i + 1 < bs.length) (hdrop : bs.drop i = b0 :: b1 :: bs.drop (i + 2))
    (hw3 : Pure.expectedUtf8Width b0.toNat = 3) (hok1 : Pure.utf8Width3SecondOk b0 b1 = true)
    (hscan_i : Pure.utf8ChunkScan bs =
      (i + (Pure.utf8ChunkScan (bs.drop i)).1, (Pure.utf8ChunkScan (bs.drop i)).2))
    (hx11 : rb.x11 = BitVec.ofNat 64 i)
    (hloop : ∀ (rbN : MachineRegs) (k : Nat),
      1 ≤ k → i + k < bs.length → Pure.utf8StepPrefix (bs.drop i) = .inl k →
      UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rbN →
      rbN.x11 = BitVec.ofNat 64 (i + k) →
      Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x014#64)
        (ucBodyState true plB rb0 rbN outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
        (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x104#64)
      (ucBodyState true plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hlen_lt : bs.length < 2 ^ 64 := by have := hb.len_lt; omega
  have hadd2 : BitVec.ofNat 64 i + 2#64 = BitVec.ofNat 64 (i + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hadd3 : BitVec.ofNat 64 i + 3#64 = BitVec.ofNat 64 (i + 3) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hw114 : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes 0x114 = 0x39c001ef#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextBodyWords 69 (by decide)).trans (by decide)
  have hblen : utf8ChunksBodyCanonAtom.bytes.length = 416 := by
    change utf8ChunksNextBodyBytes.length = 416
    rw [utf8ChunksNextBodyBytes, uc_flatMap_leBytes32_length]; decide
  dsimp only [ucBodyState, ucTables]
  simp only [↓reduceIte]
  norm_regs
  conv => arg 3; rw [hr.hx9, hr.hx10, hr.hx14, hx11]
  sym_steps to 0x114
  conv => arg 3; rw [hadd2]
  sym_bind_regs rbLd
  refine Reaches.mono_pre ?_
    (uc_step_ldrsb_x15_nextOrZero rbLd (off := 0x114) (j := i + 2)
      (by decide) (by omega) hw114 (by omega) hlen_lt hb.src_bnd rfl ?_)
  · dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm
  dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]
  generalize hb2_eq : ucNextOrZero bs (i + 2) = b2
  sym_steps to 0x11c
  sym_branch hge
  · have hcf : Pure.isCont b2 = false := by revert hge; uc_byte8_decide b2
    have hstep : Pure.utf8StepPrefix (bs.drop i) = .inr 2 := by
      rw [hdrop]
      exact Pure.utf8StepPrefix_width3_err2 hw3 hok1 (bs.drop (i + 2))
        (ucNextOrZero_drop_match (hb2_eq ▸ hcf))
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
      (ucBody_exit_err hb (ucRegs_step hr) (by omega) hstep hscan_i rfl rfl)
  · have hct : Pure.isCont b2 = true := by revert hge; uc_byte8_decide b2
    have hne0 : ucNextOrZero bs (i + 2) ≠ 0#8 := by
      intro h0; rw [h0] at hb2_eq; subst hb2_eq; exact absurd hct (by decide)
    have hi2 := ucNextOrZero_ne_zero_lt hne0
    have hdrop2 : bs.drop i = b0 :: b1 :: b2 :: bs.drop (i + 3) := by
      rw [hdrop, ucNextOrZero_drop_of_ne_zero hne0, hb2_eq]
    have hstep : Pure.utf8StepPrefix (bs.drop i) = .inl 3 := by
      rw [hdrop2]; exact Pure.utf8StepPrefix_width3_valid hw3 hok1 hct (bs.drop (i + 3))
    have hsc := Pure.utf8ChunkScan_step_valid (by rw [hdrop2]; simp) hstep
    rw [List.drop_drop] at hsc; rw [hsc] at hscan_i
    sym_steps to 0x008
    conv => arg 3; rw [hadd3]
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
      (ucBody_advance_008 hb (ucRegs_step hr) (List.ne_nil_of_length_pos (by omega)) (by omega)
        (by simpa [Nat.add_assoc] using hscan_i) rfl
        (fun rbN hltN hrN hx11N => hloop rbN 3 (by omega) hltN hstep hrN hx11N))

/-- 4-byte continuation check at body `+0x140` (full `+0x160`). -/
private theorem ucBody_4byte_140 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {rb0 rb : MachineRegs} {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {i : Nat} {b0 b1 : BitVec 8}
    (hb : UcBounds true outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hr : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb)
    (hi1 : i + 1 < bs.length) (hdrop : bs.drop i = b0 :: b1 :: bs.drop (i + 2))
    (hw4 : Pure.expectedUtf8Width b0.toNat = 4) (hok1 : Pure.utf8Width4SecondOk b0 b1 = true)
    (hscan_i : Pure.utf8ChunkScan bs =
      (i + (Pure.utf8ChunkScan (bs.drop i)).1, (Pure.utf8ChunkScan (bs.drop i)).2))
    (hx11 : rb.x11 = BitVec.ofNat 64 i)
    (hloop : ∀ (rbN : MachineRegs) (k : Nat),
      1 ≤ k → i + k < bs.length → Pure.utf8StepPrefix (bs.drop i) = .inl k →
      UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rbN →
      rbN.x11 = BitVec.ofNat 64 (i + k) →
      Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x014#64)
        (ucBodyState true plB rb0 rbN outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
        (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x140#64)
      (ucBodyState true plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hlen_lt : bs.length < 2 ^ 64 := by have := hb.len_lt; omega
  have hadd2 : BitVec.ofNat 64 i + 2#64 = BitVec.ofNat 64 (i + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hadd3 : BitVec.ofNat 64 i + 3#64 = BitVec.ofNat 64 (i + 3) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hadd4 : BitVec.ofNat 64 i + 4#64 = BitVec.ofNat 64 (i + 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hw150 : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes 0x150 = 0x39c001ef#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextBodyWords 84 (by decide)).trans (by decide)
  have hw16c : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes 0x16c = 0x39c001ef#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextBodyWords 91 (by decide)).trans (by decide)
  have hblen : utf8ChunksBodyCanonAtom.bytes.length = 416 := by
    change utf8ChunksNextBodyBytes.length = 416
    rw [utf8ChunksNextBodyBytes, uc_flatMap_leBytes32_length]; decide
  dsimp only [ucBodyState, ucTables]
  simp only [↓reduceIte]
  norm_regs
  conv => arg 3; rw [hr.hx9, hr.hx10, hr.hx14, hx11]
  sym_steps to 0x150
  conv => arg 3; rw [hadd2]
  sym_bind_regs rbLd2
  refine Reaches.mono_pre ?_
    (uc_step_ldrsb_x15_nextOrZero rbLd2 (off := 0x150) (j := i + 2)
      (by decide) (by omega) hw150 (by omega) hlen_lt hb.src_bnd rfl ?_)
  · dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm
  dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]
  generalize hb2_eq : ucNextOrZero bs (i + 2) = b2
  sym_steps to 0x158
  sym_branch hgt2
  · have hcf2 : Pure.isCont b2 = false := by revert hgt2; uc_byte8_decide b2
    have hstep : Pure.utf8StepPrefix (bs.drop i) = .inr 2 := by
      rw [hdrop]
      exact Pure.utf8StepPrefix_width4_err2 hw4 hok1 (bs.drop (i + 2))
        (ucNextOrZero_drop_match (hb2_eq ▸ hcf2))
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
      (ucBody_exit_err hb (ucRegs_step hr) (by omega) hstep hscan_i rfl rfl)
  · have hct2 : Pure.isCont b2 = true := by revert hgt2; uc_byte8_decide b2
    have hne0_2 : ucNextOrZero bs (i + 2) ≠ 0#8 := by
      intro h0; rw [h0] at hb2_eq; subst hb2_eq; exact absurd hct2 (by decide)
    have hi2 := ucNextOrZero_ne_zero_lt hne0_2
    have hdrop2 : bs.drop i = b0 :: b1 :: b2 :: bs.drop (i + 3) := by
      rw [hdrop, ucNextOrZero_drop_of_ne_zero hne0_2, hb2_eq]
    sym_steps to 0x16c
    conv => arg 3; rw [hadd3]
    sym_bind_regs rbLd3
    refine Reaches.mono_pre ?_
      (uc_step_ldrsb_x15_nextOrZero rbLd3 (off := 0x16c) (j := i + 3)
        (by decide) (by omega) hw16c (by omega) hlen_lt hb.src_bnd rfl ?_)
    · dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm
    dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]
    generalize hb3_eq : ucNextOrZero bs (i + 3) = b3
    sym_steps to 0x174
    sym_branch hle3
    · have hct3 : Pure.isCont b3 = true := by revert hle3; uc_byte8_decide b3
      have hne0_3 : ucNextOrZero bs (i + 3) ≠ 0#8 := by
        intro h0; rw [h0] at hb3_eq; subst hb3_eq; exact absurd hct3 (by decide)
      have hi3 := ucNextOrZero_ne_zero_lt hne0_3
      have hdrop3 : bs.drop i = b0 :: b1 :: b2 :: b3 :: bs.drop (i + 4) := by
        rw [hdrop2, ucNextOrZero_drop_of_ne_zero hne0_3, hb3_eq]
      have hstep : Pure.utf8StepPrefix (bs.drop i) = .inl 4 := by
        rw [hdrop3]; exact Pure.utf8StepPrefix_width4_valid hw4 hok1 hct2 hct3 (bs.drop (i + 4))
      have hsc := Pure.utf8ChunkScan_step_valid (by rw [hdrop3]; simp) hstep
      rw [List.drop_drop] at hsc; rw [hsc] at hscan_i
      sym_steps to 0x008
      conv => arg 3; rw [hadd4]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
        (ucBody_advance_008 hb (ucRegs_step hr) (List.ne_nil_of_length_pos (by omega)) (by omega)
          (by simpa [Nat.add_assoc] using hscan_i) rfl
          (fun rbN hltN hrN hx11N => hloop rbN 4 (by omega) hltN hstep hrN hx11N))
    · have hcf3 : Pure.isCont b3 = false := by revert hle3; uc_byte8_decide b3
      have hstep : Pure.utf8StepPrefix (bs.drop i) = .inr 3 := by
        rw [hdrop2]
        exact Pure.utf8StepPrefix_width4_err3 hw4 hok1 hct2 (bs.drop (i + 3))
          (ucNextOrZero_drop_match (hb3_eq ▸ hcf3))
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
        (ucBody_exit_err hb (ucRegs_step hr) (by omega) hstep hscan_i rfl rfl)

/-- Non-ASCII multi-byte dispatch at body `+0x020` (full `+0x040`). -/
private theorem ucBody_nonAscii_020 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {rb0 rb : MachineRegs} {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)} {i : Nat} {b0 : BitVec 8}
    (hb : UcBounds true outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hr : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb)
    (hi : i < bs.length) (hb0_eq : bs[i]'hi = b0) (hsign : b0.getLsbD 7 = true)
    (hscan_i : Pure.utf8ChunkScan bs =
      (i + (Pure.utf8ChunkScan (bs.drop i)).1, (Pure.utf8ChunkScan (bs.drop i)).2))
    (hx11 : rb.x11 = BitVec.ofNat 64 i) (hx12 : rb.x12 = BitVec.ofNat 64 (i + 1))
    (hx15 : rb.x15 = BitVec.zeroExtend 64 (BitVec.signExtend 32 b0))
    (hloop : ∀ (rbN : MachineRegs) (k : Nat),
      1 ≤ k → i + k < bs.length → Pure.utf8StepPrefix (bs.drop i) = .inl k →
      UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rbN →
      rbN.x11 = BitVec.ofNat 64 (i + k) →
      Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x014#64)
        (ucBodyState true plB rb0 rbN outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
        (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x020#64)
      (ucBodyState true plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hlen_lt : bs.length < 2 ^ 64 := by have := hb.len_lt; omega
  have _htab_bnd := hb.tab_bnd rfl
  have hb0_n7f : ¬ (b0 ≤ 0x7f#8) := Pure.byteSign7TrueNotLe7f hsign
  have hb0_tab : b0.toNat < Pure.utf8WidthTabBytes.length := by
    rw [Pure.utf8WidthTabBytes_length]; exact b0.isLt
  have hdrop0 : bs.drop i = b0 :: bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, hb0_eq]
  have hadd2 : BitVec.ofNat 64 i + 2#64 = BitVec.ofNat 64 (i + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hblen : utf8ChunksBodyCanonAtom.bytes.length = 416 := by
    change utf8ChunksNextBodyBytes.length = 416
    rw [utf8ChunksNextBodyBytes, uc_flatMap_leBytes32_length]; decide
  have hw050 : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes 0x050 = 0x39c001ef#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextBodyWords 20 (by decide)).trans (by decide)
  have hw074 : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes 0x074 = 0x39400210#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextBodyWords 29 (by decide)).trans (by decide)
  have hw0a4 : word32OfBytesLE utf8ChunksBodyCanonAtom.bytes 0x0a4 = 0x39400210#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextBodyWords 41 (by decide)).trans (by decide)
  dsimp only [ucBodyState, ucTables]
  simp only [↓reduceIte]
  norm_regs
  conv => arg 3; rw [hr.hx9, hr.hx10, hr.hx13, hr.hx14, hx11, hx12, hx15]
  sym_steps to 0x028
  sym_bind_regs rbTab
  have hrbTab_x15 : rbTab.x15 = BitVec.zeroExtend 64 b0 := uc_bv8_sext32_and_mask b0
  have hrbTab_x16 : rbTab.x16 = BitVec.ofNat 64 b0.toNat := uc_bv8_sext32_and_ff b0
  sep_rw [uc_regsOwn_set_x15_x16 hrbTab_x15 hrbTab_x16]
  ptsTo_focus tabAddr b0.toNat 1
  have htab_s : ptsTo (tabAddr + BitVec.ofNat 64 b0.toNat) dqTab (readSlice Pure.utf8WidthTabBytes b0.toNat 1) =
      ptsTo (tabAddr + BitVec.ofNat 64 b0.toNat) dqTab [Pure.utf8WidthTabBytes[b0.toNat]'hb0_tab] := by
    rw [uc_readSlice_one hb0_tab]
  sep_rw [htab_s]
  sym_step
  sep_rw [← htab_s]
  ptsTo_unfocus tabAddr
  sym_bind_regs rbW
  have hrbW_x16 : rbW.x16 = BitVec.ofNat 64 (Pure.expectedUtf8Width b0.toNat) := by
    dsimp only [rbW]
    apply BitVec.eq_of_toNat_eq
    have hspec := Pure.utf8WidthTabBytes_getElem b0
    have hw_lt : Pure.expectedUtf8Width b0.toNat < 2 ^ 64 := by uc_byte8_decide b0
    simp [BitVec.toNat_setWidth, hspec, Nat.mod_eq_of_lt hw_lt]
  sep_rw [uc_regsOwn_set_x16 hrbW_x16]
  sym_steps to 0x030
  sym_branch hw4
  · -- Width 4 (`0xF0..0xF4`)
    have hw_eq4 : Pure.expectedUtf8Width b0.toNat = 4 := by revert hw4; uc_byte8_decide b0
    sym_steps to 0x0a4
    sym_bind_regs rbLd4
    refine Reaches.mono_pre ?_
      (uc_step_ldrb_x16_nextOrZero rbLd4 (off := 0x0a4) (j := i + 1)
        (by decide) (by omega) hw0a4 (by omega) hlen_lt hb.src_bnd rfl ?_)
    · dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm
    dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]
    generalize hb1_eq : ucNextOrZero bs (i + 1) = b1
    have hgo4 : Pure.utf8Width4SecondOk b0 b1 = true →
        i + 1 < bs.length ∧ bs.drop i = b0 :: b1 :: bs.drop (i + 2) := fun hok1 => by
      have hne0 : ucNextOrZero bs (i + 1) ≠ 0#8 := by
        intro h0; rw [h0] at hb1_eq; subst hb1_eq
        exact absurd hok1 (by simp [Pure.utf8Width4SecondOk_zero])
      exact ⟨ucNextOrZero_ne_zero_lt hne0, by rw [hdrop0, ucNextOrZero_drop_of_ne_zero hne0, hb1_eq]⟩
    have herr4 : Pure.utf8Width4SecondOk b0 b1 = false → Pure.utf8StepPrefix (bs.drop i) = .inr 1 :=
      fun hok1f => by
        rw [hdrop0]
        exact Pure.utf8StepPrefix_width4_err1 hw_eq4 (bs.drop (i + 1))
          (ucNextOrZero_drop_match (hb1_eq ▸ hok1f))
    sym_branch hf0
    · have hb0_f0 : (b0 == 0xf0#8) = true := by revert hf0; uc_byte8_decide b0
      sym_steps to 0x0dc
      sym_branch hlo
      · have hok1 : Pure.utf8Width4SecondOk b0 b1 = true := by
          have h1 : (0x90#8 ≤ b1 && Pure.isCont b1) = true := by revert hlo; uc_byte8_decide b1
          simp [Pure.utf8Width4SecondOk, hb0_f0, h1]
        obtain ⟨hi1, hdrop1⟩ := hgo4 hok1
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
          (ucBody_4byte_140 hb (ucRegs_step hr) hi1 hdrop1 hw_eq4 hok1 hscan_i rfl hloop)
      · have hok1f : Pure.utf8Width4SecondOk b0 b1 = false := by
          have h1 : (0x90#8 ≤ b1 && Pure.isCont b1) = false := by revert hlo; uc_byte8_decide b1
          simp [Pure.utf8Width4SecondOk, hb0_f0, h1]
        sym_steps to 0x178
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
          (ucBody_exit_err hb (ucRegs_step hr) hi (herr4 hok1f) hscan_i rfl rfl)
    · have hb0_nf0 : (b0 == 0xf0#8) = false := by revert hf0; uc_byte8_decide b0
      sym_steps to 0x0b0
      sym_branch hnf4
      · have hb0_nf4 : (b0 == 0xf4#8) = false := by revert hnf4; uc_byte8_decide b0
        sym_steps to 0x130
        sym_branch hhi2
        · exfalso; revert hw_eq4 hb0_nf0 hb0_nf4 hhi2; uc_byte8_decide b0
        · sym_steps to 0x13c
          sym_branch hge
          · have hok1f : Pure.utf8Width4SecondOk b0 b1 = false := by
              have h1 : Pure.isCont b1 = false := by revert hge; uc_byte8_decide b1
              simp [Pure.utf8Width4SecondOk, hb0_nf0, hb0_nf4, h1]
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
              (ucBody_exit_err hb (ucRegs_step hr) hi (herr4 hok1f) hscan_i rfl rfl)
          · have hok1 : Pure.utf8Width4SecondOk b0 b1 = true := by
              have h1 : Pure.isCont b1 = true := by revert hge; uc_byte8_decide b1
              simp [Pure.utf8Width4SecondOk, hb0_nf0, hb0_nf4, h1]
            obtain ⟨hi1, hdrop1⟩ := hgo4 hok1
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
              (ucBody_4byte_140 hb (ucRegs_step hr) hi1 hdrop1 hw_eq4 hok1 hscan_i rfl hloop)
      · have hb0_f4 : (b0 == 0xf4#8) = true := by revert hnf4; uc_byte8_decide b0
        sym_steps to 0x0bc
        sym_branch hle
        · have hok1 : Pure.utf8Width4SecondOk b0 b1 = true := by
            have h1 : (Pure.isCont b1 && b1 ≤ 0x8f#8) = true := by revert hle; uc_byte8_decide b1
            simp [Pure.utf8Width4SecondOk, hb0_nf0, hb0_f4, h1]
          obtain ⟨hi1, hdrop1⟩ := hgo4 hok1
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
            (ucBody_4byte_140 hb (ucRegs_step hr) hi1 hdrop1 hw_eq4 hok1 hscan_i rfl hloop)
        · have hok1f : Pure.utf8Width4SecondOk b0 b1 = false := by
            have h1 : (Pure.isCont b1 && b1 ≤ 0x8f#8) = false := by revert hle; uc_byte8_decide b1
            simp [Pure.utf8Width4SecondOk, hb0_nf0, hb0_f4, h1]
          sym_steps to 0x178
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
            (ucBody_exit_err hb (ucRegs_step hr) hi (herr4 hok1f) hscan_i rfl rfl)
  · sym_steps to 0x038
    sym_branch hw3
    · -- Width 3 (`0xE0..0xEF`)
      have hw_eq3 : Pure.expectedUtf8Width b0.toNat = 3 := by revert hw3; uc_byte8_decide b0
      sym_steps to 0x074
      sym_bind_regs rbLd3
      refine Reaches.mono_pre ?_
        (uc_step_ldrb_x16_nextOrZero rbLd3 (off := 0x074) (j := i + 1)
          (by decide) (by omega) hw074 (by omega) hlen_lt hb.src_bnd rfl ?_)
      · dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm
      dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]
      generalize hb1_eq : ucNextOrZero bs (i + 1) = b1
      have hgo3 : Pure.utf8Width3SecondOk b0 b1 = true →
          i + 1 < bs.length ∧ bs.drop i = b0 :: b1 :: bs.drop (i + 2) := fun hok1 => by
        have hne0 : ucNextOrZero bs (i + 1) ≠ 0#8 := by
          intro h0; rw [h0] at hb1_eq; subst hb1_eq
          exact absurd hok1 (by simp [Pure.utf8Width3SecondOk_zero])
        exact ⟨ucNextOrZero_ne_zero_lt hne0, by rw [hdrop0, ucNextOrZero_drop_of_ne_zero hne0, hb1_eq]⟩
      have herr3 : Pure.utf8Width3SecondOk b0 b1 = false → Pure.utf8StepPrefix (bs.drop i) = .inr 1 :=
        fun hok1f => by
          rw [hdrop0]
          exact Pure.utf8StepPrefix_width3_err1 hw_eq3 (bs.drop (i + 1))
            (ucNextOrZero_drop_match (hb1_eq ▸ hok1f))
      sym_branch he0
      · have hb0_e0 : (b0 == 0xe0#8) = true := by revert he0; uc_byte8_decide b0
        sym_steps to 0x0cc
        sym_branch ha0
        · have hok1 : Pure.utf8Width3SecondOk b0 b1 = true := by
            have h1 : (0xa0#8 ≤ b1 && Pure.isCont b1) = true := by revert ha0; uc_byte8_decide b1
            simp [Pure.utf8Width3SecondOk, hb0_e0, h1]
          obtain ⟨hi1, hdrop1⟩ := hgo3 hok1
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
            (ucBody_3byte_104 hb (ucRegs_step hr) hi1 hdrop1 hw_eq3 hok1 hscan_i rfl hloop)
        · have hok1f : Pure.utf8Width3SecondOk b0 b1 = false := by
            have h1 : (0xa0#8 ≤ b1 && Pure.isCont b1) = false := by revert ha0; uc_byte8_decide b1
            simp [Pure.utf8Width3SecondOk, hb0_e0, h1]
          sym_steps to 0x178
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
            (ucBody_exit_err hb (ucRegs_step hr) hi (herr3 hok1f) hscan_i rfl rfl)
      · have hb0_ne0 : (b0 == 0xe0#8) = false := by revert he0; uc_byte8_decide b0
        sym_steps to 0x084
        sym_branch hned
        · have hb0_ned : (b0 == 0xed#8) = false := by revert hned; uc_byte8_decide b0
          have hcont_3 : ∀ (rbC : MachineRegs),
              UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rbC →
              rbC.x11 = BitVec.ofNat 64 i → rbC.x12 = BitVec.ofNat 64 (i + 1) →
              rbC.x16 = BitVec.zeroExtend 64 (BitVec.signExtend 32 b1) →
              Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x0fc#64)
                (ucBodyState true plB rb0 rbC outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
                (ucBodyPost true rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
            intro rbC hrC hx11C hx12C hx16C
            dsimp only [ucBodyState, ucTables]
            simp only [↓reduceIte]
            norm_regs
            conv => arg 3; rw [hx16C]
            sym_steps to 0x100
            sym_branch hge
            · have hok1f : Pure.utf8Width3SecondOk b0 b1 = false := by
                have h1 : Pure.isCont b1 = false := by revert hge; uc_byte8_decide b1
                simp [Pure.utf8Width3SecondOk, hb0_ne0, hb0_ned, h1]
              sym_bind_regs rb1
              exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
                (ucBody_exit_err (rb := rb1) hb (ucRegs_step hrC) hi (herr3 hok1f) hscan_i hx11C hx12C)
            · have hok1 : Pure.utf8Width3SecondOk b0 b1 = true := by
                have h1 : Pure.isCont b1 = true := by revert hge; uc_byte8_decide b1
                simp [Pure.utf8Width3SecondOk, hb0_ne0, hb0_ned, h1]
              obtain ⟨hi1, hdrop1⟩ := hgo3 hok1
              sym_bind_regs rb1
              exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
                (ucBody_3byte_104 (rb := rb1) hb (ucRegs_step hrC) hi1 hdrop1 hw_eq3 hok1 hscan_i hx11C hloop)
          sym_steps to 0x0ec
          sym_branch hlo12
          · sym_bind_regs rbC
            exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
              (hcont_3 rbC (ucRegs_step hr) rfl rfl (by dsimp only [rbC]; uc_byte8_decide b1))
          · sym_steps to 0x0f8
            sym_branch hnee
            · exfalso; revert hw_eq3 hb0_ne0 hb0_ned hlo12 hnee; uc_byte8_decide b0
            · sym_bind_regs rbC
              exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
                (hcont_3 rbC (ucRegs_step hr) rfl rfl (by dsimp only [rbC]; uc_byte8_decide b1))
        · have hb0_ed : (b0 == 0xed#8) = true := by revert hned; uc_byte8_decide b0
          sym_steps to 0x08c
          sym_branch hle
          · have hok1 : Pure.utf8Width3SecondOk b0 b1 = true := by
              have h1 : (Pure.isCont b1 && b1 ≤ 0x9f#8) = true := by revert hle; uc_byte8_decide b1
              simp [Pure.utf8Width3SecondOk, hb0_ne0, hb0_ed, h1]
            obtain ⟨hi1, hdrop1⟩ := hgo3 hok1
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
              (ucBody_3byte_104 hb (ucRegs_step hr) hi1 hdrop1 hw_eq3 hok1 hscan_i rfl hloop)
          · have hok1f : Pure.utf8Width3SecondOk b0 b1 = false := by
              have h1 : (Pure.isCont b1 && b1 ≤ 0x9f#8) = false := by revert hle; uc_byte8_decide b1
              simp [Pure.utf8Width3SecondOk, hb0_ne0, hb0_ed, h1]
            sym_steps to 0x178
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
              (ucBody_exit_err hb (ucRegs_step hr) hi (herr3 hok1f) hscan_i rfl rfl)
    · sym_steps to 0x040
      sym_branch hnw2
      · -- Width 0 (invalid lead / lone continuation byte)
        have hw_eq0 : Pure.expectedUtf8Width b0.toNat = 0 := by
          revert hw4 hw3 hnw2 hsign; uc_byte8_decide b0
        have hstep : Pure.utf8StepPrefix (bs.drop i) = .inr 1 := by
          rw [hdrop0]; exact Pure.utf8StepPrefix_width0 hb0_n7f hw_eq0 (bs.drop (i + 1))
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
          (ucBody_exit_err hb (ucRegs_step hr) hi hstep hscan_i rfl rfl)
      · -- Width 2 (`0xC2..0xDF`)
        have hw_eq2 : Pure.expectedUtf8Width b0.toNat = 2 := by revert hnw2; uc_byte8_decide b0
        sym_steps to 0x050
        sym_bind_regs rbLd2
        refine Reaches.mono_pre ?_
          (uc_step_ldrsb_x15_nextOrZero rbLd2 (off := 0x050) (j := i + 1)
            (by decide) (by omega) hw050 (by omega) hlen_lt hb.src_bnd rfl ?_)
        · dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_perm
        dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]
        generalize hb1_eq : ucNextOrZero bs (i + 1) = b1
        sym_steps to 0x058
        sym_branch hge
        · have hcf1 : Pure.isCont b1 = false := by revert hge; uc_byte8_decide b1
          have hstep : Pure.utf8StepPrefix (bs.drop i) = .inr 1 := by
            rw [hdrop0]
            exact Pure.utf8StepPrefix_width2_err1 hw_eq2 (bs.drop (i + 1))
              (ucNextOrZero_drop_match (hb1_eq ▸ hcf1))
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
            (ucBody_exit_err hb (ucRegs_step hr) hi hstep hscan_i rfl rfl)
        · have hct1 : Pure.isCont b1 = true := by revert hge; uc_byte8_decide b1
          have hne0 : ucNextOrZero bs (i + 1) ≠ 0#8 := by
            intro h0; rw [h0] at hb1_eq; subst hb1_eq; exact absurd hct1 (by decide)
          have hi1 := ucNextOrZero_ne_zero_lt hne0
          have hdrop1 : bs.drop i = b0 :: b1 :: bs.drop (i + 2) := by
            rw [hdrop0, ucNextOrZero_drop_of_ne_zero hne0, hb1_eq]
          have hstep : Pure.utf8StepPrefix (bs.drop i) = .inl 2 := by
            rw [hdrop1]; exact Pure.utf8StepPrefix_width2_valid hw_eq2 hct1 (bs.drop (i + 2))
          have hsc := Pure.utf8ChunkScan_step_valid (by rw [hdrop1]; simp) hstep
          rw [List.drop_drop] at hsc; rw [hsc] at hscan_i
          sym_steps to 0x008
          conv => arg 3; rw [hadd2]
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [ucBodyState, ucTables]; simp only [↓reduceIte]; sep_frame)
            (ucBody_advance_008 hb (ucRegs_step hr) (List.ne_nil_of_length_pos (by omega)) (by omega)
              (by simpa [Nat.add_assoc] using hscan_i) rfl
              (fun rbN hltN hrN hx11N => hloop rbN 2 (by omega) hltN hstep hrN hx11N))

/-- Main loop at body `+0x014` (full `+0x034`) by strong induction on `rem = bs.length - i`. -/
private theorem ucBody_loop_014 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {useTables : Bool} {rb0 : MachineRegs}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)}
    (hb : UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hne : bs ≠ []) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      rem = bs.length - i → i < bs.length →
      Pure.utf8ChunkScan bs =
        (i + (Pure.utf8ChunkScan (bs.drop i)).1, (Pure.utf8ChunkScan (bs.drop i)).2) →
      UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb →
      rb.x11 = BitVec.ofNat 64 i →
      Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x014#64)
        (ucBodyState useTables plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
        (ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i rb hrem hi hscan_i hr hx11
    have _hsrc_bnd := hb.src_bnd
    have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    dsimp only [ucBodyState]
    norm_regs
    conv => arg 3; rw [hr.hx9, hr.hx10, hx11]
    generalize hb0_eq : (bs[i]'hi) = b0
    ptsTo_focus srcPtr i 1
    have hbyte : ptsTo (srcPtr + BitVec.ofNat 64 i) dqSrc (readSlice bs i 1) =
        ptsTo (srcPtr + BitVec.ofNat 64 i) dqSrc [b0] := by
      rw [uc_readSlice_one hi, hb0_eq]
    sep_rw [hbyte]
    sym_step
    sep_rw [← hbyte]
    ptsTo_unfocus srcPtr
    sym_steps to 0x01c
    conv => arg 3; rw [hadd1]
    sym_branch htbz
    · have h7f : b0 ≤ 0x7f#8 := by revert htbz; uc_byte8_decide b0
      have hdrop0 : bs.drop i = b0 :: bs.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi, hb0_eq]
      have hstep : Pure.utf8StepPrefix (bs.drop i) = .inl 1 := by
        rw [hdrop0]; exact Pure.utf8StepPrefix_ascii h7f (bs.drop (i + 1))
      have hsc := Pure.utf8ChunkScan_step_valid (by rw [hdrop0]; simp) hstep
      rw [List.drop_drop] at hsc; rw [hsc] at hscan_i
      have hscan' : Pure.utf8ChunkScan bs =
          (i + 1 + (Pure.utf8ChunkScan (bs.drop (i + 1))).1,
            (Pure.utf8ChunkScan (bs.drop (i + 1))).2) := by simpa [Nat.add_assoc] using hscan_i
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [ucBodyState]; sep_frame)
        (ucBody_advance_008 hb (ucRegs_step hr) hne (by omega) hscan' rfl
          (fun rbN hltN hrN hx11N =>
            ih (bs.length - (i + 1)) (by omega) (i + 1) rbN rfl hltN hscan' hrN hx11N))
    · have hsign : b0.getLsbD 7 = true := by revert htbz; uc_byte8_decide b0
      cases useTables with
      | false =>
        exfalso
        have hascii := hb.ascii_of_noTables rfl b0 (hb0_eq ▸ List.getElem_mem hi)
        have hle : b0 ≤ 0x7f#8 := BitVec.le_def.mpr (by
          have h7 : (0x7f#8 : BitVec 8).toNat = 127 := rfl; omega)
        exact Pure.byteSign7TrueNotLe7f hsign hle
      | true =>
        sym_bind_regs rb1
        refine Reaches.mono_pre (by dsimp only [ucBodyState]; sep_frame)
          (ucBody_nonAscii_020 hb (ucRegs_step hr) hi hb0_eq hsign hscan_i rfl rfl rfl ?_)
        intro rbN k hk1 hltN hstep hrN hx11N
        have hdrop0 : bs.drop i ≠ [] := by rw [List.drop_eq_getElem_cons hi]; exact List.cons_ne_nil _ _
        have hsc := Pure.utf8ChunkScan_step_valid hdrop0 hstep
        rw [List.drop_drop] at hsc; rw [hsc] at hscan_i
        have hscan' : Pure.utf8ChunkScan bs =
            (i + k + (Pure.utf8ChunkScan (bs.drop (i + k))).1,
              (Pure.utf8ChunkScan (bs.drop (i + k))).2) := by simpa [Nat.add_assoc] using hscan_i
        exact ih (bs.length - (i + k)) (by omega) (i + k) rbN rfl hltN hscan' hrN hx11N

/-- Entry at body `+0x000` (full `+0x020`). -/
private theorem ucBody_000 {onExit : ProcessOutcome → Prop} {plB : LinkPlacement}
    {useTables : Bool} {rb0 rb : MachineRegs}
    {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)}
    (hb : UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (hr : UcRegs rb0 outPtr iterPtr srcPtr tabAddr zeroAddr bs.length rb)
    (hne : bs ≠ []) (hx11 : rb.x11 = 0#64) :
    Reaches onExit (plB.atomAddr utf8ChunksBodyCanonAtom.id)
      (ucBodyState useTables plB rb0 rb outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
      (ucBodyPost useTables rb0 outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  have hscan0 : Pure.utf8ChunkScan bs =
      (0 + (Pure.utf8ChunkScan (bs.drop 0)).1, (Pure.utf8ChunkScan (bs.drop 0)).2) := by simp
  dsimp only [ucBodyState]
  sym_steps to 0x014
  sym_bind_regs rb1
  exact Reaches.mono_pre (by dsimp only [ucBodyState]; sep_frame)
    (ucBody_loop_014 hb hne bs.length 0 rb1 (by omega) hpos hscan0 (ucRegs_step hr) (by simp [rb1, hx11]))

/-! ## 4. Generic Preamble Lifter & Both Linker Variants (`ADRP+ADD` & `NOP+ADR`) -/

private theorem uc_prefix_len : utf8ChunksNextPrefixBytes.length = 16 := by
  rw [utf8ChunksNextPrefixBytes, uc_flatMap_leBytes32_length]; decide

private theorem uc_body_len : utf8ChunksNextBodyBytes.length = 416 := by
  rw [utf8ChunksNextBodyBytes, uc_flatMap_leBytes32_length]; decide

private theorem uc_template_shape (mid : List (BitVec 32)) (hmid : mid.length = 4) :
    let bs := (utf8ChunksNextPrefixWords ++ mid ++ utf8ChunksNextBodyWords).flatMap Arm64.leBytes32
    bs.length = 448 ∧ bs.take 16 = utf8ChunksNextPrefixBytes ∧ bs.drop 32 = utf8ChunksNextBodyBytes := by
  dsimp only []
  have hml : (mid.flatMap Arm64.leBytes32).length = 16 := by
    rw [uc_flatMap_leBytes32_length, hmid]
  have hfl : (utf8ChunksNextPrefixWords ++ mid ++ utf8ChunksNextBodyWords).flatMap Arm64.leBytes32 =
      utf8ChunksNextPrefixBytes ++ mid.flatMap Arm64.leBytes32 ++ utf8ChunksNextBodyBytes := by
    simp [List.flatMap_append, utf8ChunksNextPrefixBytes, utf8ChunksNextBodyBytes]
  rw [hfl]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_append, uc_prefix_len, hml, uc_body_len]
  · rw [List.append_assoc, List.take_left' uc_prefix_len]
  · rw [List.drop_left' (by simp [List.length_append, uc_prefix_len, hml])]

private theorem uc_slice_prefix_valid {atom : CodeAtom}
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hlen : atom.bytes.length = 448)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true) :
    (0 % 4 == 0 &&
      utf8ChunksPrefixCanonAtom.bytes.length % 4 == 0 &&
      decide (0 + utf8ChunksPrefixCanonAtom.bytes.length ≤ atom.bytes.length) &&
      Nat.max atom.align 4 % Nat.max utf8ChunksPrefixCanonAtom.align 4 == 0 &&
      0 % Nat.max utf8ChunksPrefixCanonAtom.align 4 == 0 &&
      utf8ChunksPrefixCanonAtom.bytes == (atom.bytes.drop 0).take utf8ChunksPrefixCanonAtom.bytes.length &&
      atom.relocs.all (fun r =>
        decide (r.offset < 0 ∨ 0 + utf8ChunksPrefixCanonAtom.bytes.length ≤ r.offset))) = true := by
  have hall : atom.relocs.all (fun r => decide (r.offset < 0 ∨ 0 + 16 ≤ r.offset)) = true := by
    rw [List.all_eq_true] at hrel ⊢
    intro r hr; have := of_decide_eq_true (hrel r hr); exact decide_eq_true (Or.inr (by omega))
  simp only [utf8ChunksPrefixCanonAtom, uc_prefix_len, hlen, halign, List.drop_zero, hpre,
    beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.max_self, Nat.zero_mod]
  exact ⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by omega⟩, by decide⟩, by decide⟩, trivial⟩, hall⟩

private theorem uc_slice_body_valid {atom : CodeAtom}
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hlen : atom.bytes.length = 448)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true) :
    (32 % 4 == 0 &&
      utf8ChunksBodyCanonAtom.bytes.length % 4 == 0 &&
      decide (32 + utf8ChunksBodyCanonAtom.bytes.length ≤ atom.bytes.length) &&
      Nat.max atom.align 4 % Nat.max utf8ChunksBodyCanonAtom.align 4 == 0 &&
      32 % Nat.max utf8ChunksBodyCanonAtom.align 4 == 0 &&
      utf8ChunksBodyCanonAtom.bytes == (atom.bytes.drop 32).take utf8ChunksBodyCanonAtom.bytes.length &&
      atom.relocs.all (fun r =>
        decide (r.offset < 32 ∨ 32 + utf8ChunksBodyCanonAtom.bytes.length ≤ r.offset))) = true := by
  have hall : atom.relocs.all (fun r => decide (r.offset < 32 ∨ 32 + 416 ≤ r.offset)) = true := by
    rw [List.all_eq_true] at hrel ⊢
    intro r hr; have := of_decide_eq_true (hrel r hr); exact decide_eq_true (Or.inl (by omega))
  have htake : (atom.bytes.drop 32).take 416 = utf8ChunksNextBodyBytes := by
    rw [hbody, List.take_of_length_le (Nat.le_of_eq uc_body_len)]
  simp only [utf8ChunksBodyCanonAtom, uc_body_len, hlen, halign, htake, beq_self_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Nat.max_self]
  exact ⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by omega⟩, by decide⟩, by decide⟩, trivial⟩, hall⟩

private theorem uc_core_of_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {useTables : Bool} {outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64}
    {dqSrc dqTab dqZero : Dfrac} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hlen : atom.bytes.length = 448)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true)
    (hpre10 : ∀ (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr atom.id + 0x20#64)
        (ctx ∗ regsOwn { rb with x13 := tabAddr, x14 := zeroAddr } ∗ R) post →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧
            UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs⌝ ∗
          ptsToUninit outPtr 32 ∗
          ptsToU64 iterPtr .full srcPtr ∗
          ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo srcPtr dqSrc bs ∗
          ucTables useTables tabAddr zeroAddr dqTab dqZero
        post := fun _ _ =>
          ptsTo srcPtr dqSrc bs ∗
          ucTables useTables tabAddr zeroAddr dqTab dqZero ∗
          utf8ChunksNextOut outPtr iterPtr srcPtr bs } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only []
  apply Reaches.assert_pure
    (φ := rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧
      UcBounds useTables outPtr iterPtr srcPtr tabAddr zeroAddr bs)
    (by sep_frame)
  rintro ⟨hx8, hx0, hb⟩
  let plB := bodyPlacement pl atom.id
  have hpre_addr : plB.atomAddr utf8ChunksPrefixCanonAtom.id =
      pl.atomAddr atom.id + BitVec.ofNat 64 0 := by
    simp [plB, bodyPlacement, utf8ChunksPrefixCanonAtom, utf8ChunksPrefixCanonId, utf8ChunksBodyCanonId]
  have hbody_addr : plB.atomAddr utf8ChunksBodyCanonAtom.id =
      pl.atomAddr atom.id + BitVec.ofNat 64 32 := by
    simp [plB, bodyPlacement, utf8ChunksBodyCanonAtom, utf8ChunksBodyCanonId]
  have hslice_pre : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded utf8ChunksPrefixCanonAtom plB :=
    CodeAtomLoaded.sliceSubAtom_noReloc (startOff := 0) hpre_addr rfl
      (uc_slice_prefix_valid halign hpre hlen hrel)
  have hslice_body : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded utf8ChunksBodyCanonAtom plB :=
    CodeAtomLoaded.sliceSubAtom_noReloc (startOff := 32) hbody_addr rfl
      (uc_slice_body_valid halign hbody hlen hrel)
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode
  sep_apply hslice_pre
  have hbase_eq : pl.atomAddr atom.id = plB.atomAddr utf8ChunksPrefixCanonAtom.id := by
    simpa using hpre_addr.symm
  rw [hbase_eq]
  norm_regs
  conv => arg 3; rw [hx0, hx8]
  sym_steps to 0x004
  by_cases hbs : bs = []
  · subst hbs
    simp only [List.length_nil]
    sym_branch hcbz
    have hpc_empty : plB.atomAddr utf8ChunksPrefixCanonAtom.id + 0x1b8#64 =
        plB.atomAddr utf8ChunksBodyCanonAtom.id + 0x198#64 := by
      rw [← hbase_eq, hbody_addr]; bv_solve
    rw [hpc_empty]
    sep_apply (Entails.trans hcode hslice_body)
    sym_bind_regs rbEmpty
    exact Reaches.mono_pre (by dsimp only [ucBodyState]; sep_frame)
      (ucBody_empty_198 (rb := rbEmpty) (by constructor <;> rfl) rfl rfl)
  · have hpos : 0 < bs.length := List.length_pos_iff.mpr hbs
    sym_branch hcbz
    · exfalso
      have h0 := congrArg BitVec.toNat (beq_iff_eq.mp hcbz)
      have hlen_lt : bs.length < 2 ^ 64 := by have := hb.len_lt; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt] at h0
      omega
    · sym_steps to 0x010
      rw [← hbase_eq]
      sym_bind_regs rbPre
      let rFrame : SepProp :=
        ctx ∗ StackBelow rb0.sp 0 ∗ ptsToUninit outPtr 32 ∗
        ptsToU64 iterPtr .full srcPtr ∗
        ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo srcPtr dqSrc bs ∗ ucTables useTables tabAddr zeroAddr dqTab dqZero
      refine Reaches.mono_pre (by dsimp only [rFrame]; sep_frame) (hpre10 rbPre rFrame _ ?_)
      have hpc20 : pl.atomAddr atom.id + 0x20#64 = plB.atomAddr utf8ChunksBodyCanonAtom.id := by
        simpa using hbody_addr.symm
      rw [hpc20]
      dsimp only [rFrame]
      sep_apply (Entails.trans hcode hslice_body)
      exact Reaches.mono_pre (by dsimp only [ucBodyState]; sep_frame)
        (ucBody_000 (rb := { rbPre with x13 := tabAddr, x14 := zeroAddr })
          hb ⟨by constructor <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hbs rfl)

/-- Generic preamble lifter for full RFC 3629 `utf8ChunksNextSpec`. -/
theorem utf8ChunksNext_of_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hlen : atom.bytes.length = 448)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true)
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8))
    (hpre10 : ∀ (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr atom.id + 0x20#64)
        (ctx ∗ regsOwn { rb with x13 := tabAddr, x14 := zeroAddr } ∗ R) post →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs) := by
  have hbase := uc_core_of_preamble (useTables := true) (outPtr := outPtr) (iterPtr := iterPtr)
    (srcPtr := srcPtr) (tabAddr := tabAddr) (zeroAddr := zeroAddr)
    (dqSrc := dqSrc) (dqTab := dqTab) (dqZero := dqZero) (bs := bs)
    hcode halign hlen hpre hbody hrel hpre10
  intro rb0 stackAvail hsp hst
  dsimp only [utf8ChunksNextSpec]
  apply Reaches.assert_pure
    (φ := rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧ bs.length < 2 ^ 63 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      iterPtr.toNat + 16 ≤ 2 ^ 64 ∧ tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ zeroAddr.toNat + 1 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx8, hx0, hlt, hsrc, hout, hit, htab, hzero⟩
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) (hbase rb0 stackAvail hsp hst))
  · dsimp only [ucTables]; simp only [↓reduceIte]
    have hbd : rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧
        UcBounds true outPtr iterPtr srcPtr tabAddr zeroAddr bs :=
      ⟨hx8, hx0, ⟨hlt, hsrc, hout, hit, fun _ => htab, fun _ => hzero, fun h => by cases h⟩⟩
    exact Entails.trans (pure_sepConj_intro_left hbd (Entails.refl _)) (by sep_frame)
  · dsimp only [ucTables]; simp only [↓reduceIte]
    exact sepConj_mono_right _ (sepExists_mono fun _ => by sep_frame)

/-- Generic preamble lifter for zero-table pure-ASCII `utf8ChunksNextAsciiSpec`. -/
theorem utf8ChunksNext_ascii_of_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hlen : atom.bytes.length = 448)
    (hpre : atom.bytes.take 16 = utf8ChunksNextPrefixBytes)
    (hbody : atom.bytes.drop 32 = utf8ChunksNextBodyBytes)
    (hrel : atom.relocs.all (fun r => decide (16 ≤ r.offset ∧ r.offset < 32)) = true)
    (outPtr iterPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8))
    (hpre10 : ∀ (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr atom.id + 0x20#64)
        (ctx ∗ regsOwn { rb with x13 := tabAddr, x14 := zeroAddr } ∗ R) post →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs) := by
  have hbase := uc_core_of_preamble (useTables := false) (outPtr := outPtr) (iterPtr := iterPtr)
    (srcPtr := srcPtr) (tabAddr := tabAddr) (zeroAddr := zeroAddr)
    (dqSrc := dqSrc) (dqTab := .discarded) (dqZero := .discarded) (bs := bs)
    hcode halign hlen hpre hbody hrel hpre10
  intro rb0 stackAvail hsp hst
  dsimp only [utf8ChunksNextAsciiSpec]
  apply Reaches.assert_pure
    (φ := rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧ (∀ b ∈ bs, b.toNat < 0x80) ∧
      bs.length < 2 ^ 63 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧ iterPtr.toNat + 16 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx8, hx0, hascii, hlt, hsrc, hout, hit⟩
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) (hbase rb0 stackAvail hsp hst))
  · dsimp only [ucTables]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hbd : rb0.x8 = outPtr ∧ rb0.x0 = iterPtr ∧
        UcBounds false outPtr iterPtr srcPtr tabAddr zeroAddr bs :=
      ⟨hx8, hx0, ⟨hlt, hsrc, hout, hit, (fun h => by cases h), (fun h => by cases h), fun _ => hascii⟩⟩
    exact Entails.trans (pure_sepConj_intro_left hbd (Entails.refl _)) (by sep_frame)
  · dsimp only [ucTables]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact sepConj_mono_right _ (sepExists_mono fun _ => by sep_frame)

/-- Standalone `.adrPrelLo21` stepper (`ADR Xd, target`) inside `CodeAtomLoaded atom pl`. -/
private theorem step_atom_single_adr {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .adrPrelLo21)
    (hstand : isStandaloneRelocOffset atom off = true)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hw0_hdr : (word32OfBytesLE atom.bytes off) &&& 0x9f000000#32 = 0x10000000#32)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64
        (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5))
        (pl.resolveTarget r.target r.addend)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hextr := codeAtomLoaded_word_singleReloc (atom := atom) (pl := pl) hrel hstand halign_atom
  dsimp only at hextr
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre (P' := (∃ₛ wElf,
      ⌜SingleRelocProp atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (word32OfBytesLE atom.bytes off) wElf r ∧
        (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 wElf)) ∗
      (ctx ∗ regsOwn rb ∗ R)) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono (Entails.trans hctx hextr) (Entails.refl _))
    sep_frame
  · rw [sepExists_sepConj_left]
    apply Reaches.exists_left; intro wElf
    refine Reaches.mono_pre (by sep_perm) ?_
    apply Reaches.pure_left; rintro ⟨hprop, halign_pc⟩
    have hsr : singleRelocRealizesWord atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (word32OfBytesLE atom.bytes off) wElf r = true :=
      (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hprop
    simp only [singleRelocRealizesWord, hkind, Bool.and_eq_true, adrInRangeBV_iff,
      beq_iff_eq] at hsr
    rcases hsr with ⟨hrange, hwElf⟩
    rw [hwElf]
    rcases decode_adrWord_eval rb hw0_hdr hrange with ⟨inst, hdec, hev⟩
    have hcode_w : (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (Arm64.Obj.adrWord (word32OfBytesLE atom.bytes off)
          (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pl.resolveTarget r.target r.addend))) ∗ ctx) ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (leBytes32 (Arm64.Obj.adrWord (word32OfBytesLE atom.bytes off)
            (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pl.resolveTarget r.target r.addend))) :=
      sepConj_elim_left _ _
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.step_pure_in_ctx hcode_w halign_pc hdec hev ?_)
    exact Reaches.mono_pre (by sep_frame) hcont

private theorem utf8ChunksNext_adrp_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrpAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : Reaches onExit (pl.atomAddr atom.id + 0x20#64)
      (ctx ∗ regsOwn { rb with
        x13 := pl.resolveTarget tabTarget tabAddend,
        x14 := pl.resolveTarget zeroTarget zeroAddend } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post := by
  have hw4 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 16 = 0x9000000d#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 4 (by decide)).trans (by decide)
  have hw5 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 20 = 0x910001ad#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 5 (by decide)).trans (by decide)
  have hw6 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 24 = 0x9000000e#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 6 (by decide)).trans (by decide)
  have hw7 : word32OfBytesLE utf8ChunksNextAdrpTemplateBytes 28 = 0x910001ce#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrpTemplateWords 7 (by decide)).trans (by decide)
  have hpair10 : relaxableAdrpAddAt atom 0x10 =
      some (13#32, { offset := 0x10, kind := .adrpHi21, target := tabTarget, addend := tabAddend }) := by
    unfold relaxableAdrpAddAt; rw [hok.relocs_ok, hok.bytes_ok]
    simp [utf8ChunksNextAdrpRelocsOf, relocSiteAt, hw4, hw5]; decide
  have hpair18 : relaxableAdrpAddAt atom 0x18 =
      some (14#32, { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend }) := by
    unfold relaxableAdrpAddAt; rw [hok.relocs_ok, hok.bytes_ok]
    simp [utf8ChunksNextAdrpRelocsOf, relocSiteAt, hw6, hw7]; decide
  refine step_atom_adrpAdd (off := 0x10) hcode hpair10 hok.align_ok ?_
  have h18 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x10) + 8#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 0x18 := by bv_solve
  rw [h18]
  refine step_atom_adrpAdd (off := 0x18) hcode hpair18 hok.align_ok ?_
  have h20 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x18) + 8#64 =
      pl.atomAddr atom.id + 0x20#64 := by bv_solve
  rw [h20]; exact hcont

private theorem utf8ChunksNext_adr_preamble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : Reaches onExit (pl.atomAddr atom.id + 0x20#64)
      (ctx ∗ regsOwn { rb with
        x13 := pl.resolveTarget tabTarget tabAddend,
        x14 := pl.resolveTarget zeroTarget zeroAddend } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x10#64) (ctx ∗ regsOwn rb ∗ R) post := by
  have hw4 : word32OfBytesLE atom.bytes 0x10 = 0xd503201f#32 := by
    rw [hok.bytes_ok]
    exact (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 4 (by decide)).trans (by decide)
  have hw5 : word32OfBytesLE atom.bytes 0x14 = 0x1000000d#32 := by
    rw [hok.bytes_ok]
    exact (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 5 (by decide)).trans (by decide)
  have hw6 : word32OfBytesLE utf8ChunksNextAdrTemplateBytes 24 = 0x9000000e#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 6 (by decide)).trans (by decide)
  have hw7 : word32OfBytesLE utf8ChunksNextAdrTemplateBytes 28 = 0x910001ce#32 :=
    (uc_word32OfBytesLE_flatMap utf8ChunksNextAdrTemplateWords 7 (by decide)).trans (by decide)
  have hrel10 : relocSiteAt atom.relocs 0x10 = none := by
    rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf, relocSiteAt]
  have hrel14 : relocSiteAt atom.relocs 0x14 =
      some { offset := 0x14, kind := .adrPrelLo21, target := tabTarget, addend := tabAddend } := by
    rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf, relocSiteAt]
  have hstand14 : isStandaloneRelocOffset atom 0x14 = true := by
    refine isStandaloneRelocOffset_of_kind hrel14 ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro h; cases h)
  have hlen : 0x10 + 4 ≤ atom.bytes.length := by
    rw [hok.bytes_ok]
    have hsh := uc_template_shape [0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32] rfl
    dsimp only [utf8ChunksNextAdrTemplateBytes, utf8ChunksNextAdrTemplateWords]
    rw [hsh.1]; omega
  have hpair18 : relaxableAdrpAddAt atom 0x18 =
      some (14#32, { offset := 0x18, kind := .adrpHi21, target := zeroTarget, addend := zeroAddend }) := by
    unfold relaxableAdrpAddAt; rw [hok.relocs_ok, hok.bytes_ok]
    simp [utf8ChunksNextAdrRelocsOf, relocSiteAt, hw6, hw7]; decide
  have hcode10 : ctx ⊢
      ⌜(pl.atomAddr atom.id + 0x10#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32) := by
    have h := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) (off := 0x10)
      (by decide) hlen hrel10 hok.align_ok
    rw [hw4] at h; exact Entails.trans hcode h
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre (P' :=
    (⌜(pl.atomAddr atom.id + 0x10#64).toNat % 4 = 0⌝ ∗
     codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32)) ∗
    (ctx ∗ regsOwn rb ∗ R)) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono hcode10 (Entails.refl _)); sep_frame
  · refine Reaches.mono_pre (by sep_perm) ?_
    apply Reaches.pure_left; intro halign10
    have hcw : (codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32) ∗ ctx) ⊢
        codeAt (pl.atomAddr atom.id + 0x10#64) (leBytes32 0xd503201f#32) := sepConj_elim_left _ _
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.step_pure_in_ctx hcw halign10 decode_nopWord
        (evalPureInstr?_nop (pl.atomAddr atom.id + 0x10#64) rb) ?_)
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ R) (by sep_frame) ?_
    have h14 : (pl.atomAddr atom.id + 0x10#64) + 4#64 =
        pl.atomAddr atom.id + BitVec.ofNat 64 0x14 := by bv_solve
    rw [h14]
    refine step_atom_single_adr (off := 0x14) hcode hrel14 rfl hstand14 hok.align_ok
      (by rw [hw5]; decide) ?_
    have h18 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x14) + 4#64 =
        pl.atomAddr atom.id + BitVec.ofNat 64 0x18 := by bv_solve
    rw [h18, hw5]
    refine step_atom_adrpAdd (off := 0x18) hcode hpair18 hok.align_ok ?_
    have h20 : (pl.atomAddr atom.id + BitVec.ofNat 64 0x18) + 8#64 =
        pl.atomAddr atom.id + 0x20#64 := by bv_solve
    rw [h20]; exact hcont

/-- Turnkey full-UTF-8 verification of `Utf8Chunks::next` for the unrelaxed / `ld.lld`-relaxable
    `ADRP + ADD` variant (`+0x10 adrp x13; +0x14 add x13; +0x18 adrp x14; +0x1c add x14`). -/
theorem utf8ChunksNext_adrp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrpAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr
        (pl.resolveTarget tabTarget tabAddend) (pl.resolveTarget zeroTarget zeroAddend)
        dqSrc dqTab dqZero bs) := by
  have hsh := uc_template_shape [0x9000000d#32, 0x910001ad#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrpRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc dqTab dqZero bs (utf8ChunksNext_adrp_preamble hok hcode)

/-- Zero-table pure-ASCII corollary for the `ADRP + ADD` (or `ld.lld`-relaxable) `Utf8Chunks::next`
    atom (`∀ b ∈ bs, b.toNat < 0x80`). -/
theorem utf8ChunksNext_adrp_ascii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrpAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs) := by
  have hsh := uc_template_shape [0x9000000d#32, 0x910001ad#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_ascii_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrpRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc bs (utf8ChunksNext_adrp_preamble hok hcode)

/-- Turnkey full-UTF-8 verification of `Utf8Chunks::next` for the explicitly relaxed `NOP + ADR`
    variant (`+0x10 nop; +0x14 adr x13; +0x18 adrp x14; +0x1c add x14`). -/
theorem utf8ChunksNext_adr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr
        (pl.resolveTarget tabTarget tabAddend) (pl.resolveTarget zeroTarget zeroAddend)
        dqSrc dqTab dqZero bs) := by
  have hsh := uc_template_shape [0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc dqTab dqZero bs (utf8ChunksNext_adr_preamble hok hcode)

/-- Zero-table pure-ASCII corollary for the explicitly relaxed `NOP + ADR` `Utf8Chunks::next`
    atom (`∀ b ∈ bs, b.toNat < 0x80`). -/
theorem utf8ChunksNext_adr_ascii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {tabTarget : TargetRef} {tabAddend : Int} {zeroTarget : TargetRef} {zeroAddend : Int}
    (hok : Utf8ChunksNextAdrAtomOk tabTarget tabAddend zeroTarget zeroAddend atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (outPtr iterPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs) := by
  have hsh := uc_template_shape [0xd503201f#32, 0x1000000d#32, 0x9000000e#32, 0x910001ce#32] rfl
  exact utf8ChunksNext_ascii_of_preamble hcode hok.align_ok
    (by rw [hok.bytes_ok]; exact hsh.1) (by rw [hok.bytes_ok]; exact hsh.2.1)
    (by rw [hok.bytes_ok]; exact hsh.2.2)
    (by rw [hok.relocs_ok]; simp [utf8ChunksNextAdrRelocsOf])
    outPtr iterPtr srcPtr _ _ dqSrc bs (utf8ChunksNext_adr_preamble hok hcode)

end VerifiedLibraries.RustStd

end
