/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.SipHashPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates

/-!
# Crate-Emitted `Sip13Rounds::write` & `RandomState::hash_one` Templates

Placement-generic AtomSep machine-code templates proved once against canonical AArch64 instruction
sequences and transported to any crate-emitted monomorphization whose bytes and `.call26`
relocations match:

1. `core::hash::sip::Hasher::<Sip13Rounds>::write` (`448` B / `112` insns, `0` B stack, `relocs = []`):
   `Sip13WriteAtomOk`, `SipHasher13Own`, `sip13WriteSpec`, `sip13_write_atom_ok`.
2. `std::hash::random::RandomState::hash_one::<&str>` (`344` B / `86` insns, `96` B stack,
   `.call26` relocs at `0x78` and `0x90`): `HashOneStrAtomOk`, `hashOneStrSpec`,
   `hash_one_str_of_write_atom_ok`, `hash_one_str_atom_ok`.
3. `std::hash::random::RandomState::hash_one::<&String>` (`352` B / `88` insns, `96` B stack,
   `.call26` relocs at `0x80` and `0x98`): `HashOneStringAtomOk`, `hashOneStringSpec`,
   `hash_one_string_of_write_atom_ok`, `hash_one_string_atom_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure

/-! ## 1. Canonical Template Words, Bytes, & Atom Matching Predicates -/

/-- Canonical 112-instruction (`448` B) AArch64 body of `core::hash::sip::Hasher::<Sip13Rounds>::write`. -/
@[expose] def sip13WriteTemplateWords : List (BitVec 32) := [
  0xf9401808#32, 0xf9402009#32, 0x8b020108#32, 0xf9001808#32, 0xb4000149#32, 0x52800108#32, 0xcb090108#32, 0xeb02011f#32,
  0x9a82310b#32, 0xf100117f#32, 0x540000c3#32, 0xb940002a#32, 0x5280008c#32, 0x14000005#32, 0xaa1f03e8#32, 0x1400002b#32,
  0xaa1f03ec#32, 0xaa1f03ea#32, 0xb240018d#32, 0xeb0b01bf#32, 0x540000c2#32, 0x786c682d#32, 0xd37df18e#32, 0xb27f018c#32,
  0x9ace21ad#32, 0xaa0a01aa#32, 0xeb0b019f#32, 0x540000a2#32, 0x386c682b#32, 0xd37df18c#32, 0x9acc216b#32, 0xaa0a016a#32,
  0xd37d092b#32, 0xeb08005f#32, 0x9acb214a#32, 0xf9401c0b#32, 0xaa0a016a#32, 0xf9001c0a#32, 0x54000082#32, 0x8b020129#32,
  0xf9002009#32, 0xd65f03c0#32, 0xa941240b#32, 0xa940340c#32, 0xca0a0129#32, 0x8b0c016c#32, 0x8b0901ad#32, 0xcacbcd8b#32,
  0x93cc818c#32, 0xcac9c1a9#32, 0x8b0b01ad#32, 0x8b0c012c#32, 0xcacbbdab#32, 0xcac9ad89#32, 0x93cd81ad#32, 0xa901240b#32,
  0xca0a0189#32, 0xa9003409#32, 0xcb080049#32, 0x927df12a#32, 0x92400929#32, 0xeb0a011f#32, 0x540002a2#32, 0xa941300b#32,
  0xa940340e#32, 0xf868682f#32, 0x8b0e016e#32, 0x91002108#32, 0xcacbcdcb#32, 0x93ce81ce#32, 0xeb0a011f#32, 0xca0f018c#32,
  0x8b0c01ad#32, 0xcaccc1ac#32, 0x8b0b01ad#32, 0xcacbbdab#32, 0x93cd81ad#32, 0x8b0e018e#32, 0xcaccadcc#32, 0xca0f01ce#32,
  0x54fffe23#32, 0xa901300b#32, 0xa900340e#32, 0xf100113f#32, 0x54000083#32, 0xb868682a#32, 0x5280008b#32, 0x14000003#32,
  0xaa1f03eb#32, 0xaa1f03ea#32, 0xb240016c#32, 0xeb09019f#32, 0x540000a3#32, 0xeb09017f#32, 0x54000163#32, 0xa903a40a#32,
  0xd65f03c0#32, 0x8b08002c#32, 0xd37df16d#32, 0x786b698c#32, 0xb27f016b#32, 0x9acd218c#32, 0xaa0a018a#32, 0xeb09017f#32,
  0x54fffee2#32, 0x8b080168#32, 0xd37df16b#32, 0x38686828#32, 0x9acb2108#32, 0xaa0a010a#32, 0xa903a40a#32, 0xd65f03c0#32
]

/-- Canonical 448-byte machine code of `Hasher::<Sip13Rounds>::write`. -/
@[expose] def sip13WriteTemplateBytes : List (BitVec 8) := wordsToBytes sip13WriteTemplateWords

/-- Structural check matching any crate-emitted `Hasher::<Sip13Rounds>::write` atom. -/
structure Sip13WriteAtomOk (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  bytes_eq : atom.bytes = sip13WriteTemplateBytes := by decide
  relocs_eq : atom.relocs = [] := by decide

/-- Canonical 86-instruction (`344` B) AArch64 body of `RandomState::hash_one::<&str>`. -/
@[expose] def hashOneStrTemplateWords : List (BitVec 32) := [
  0xd10183ff#32, 0xa9057bfd#32, 0x910143fd#32, 0xd28caea9#32, 0xd28e4c2a#32, 0xd28dedac#32, 0xa9402c08#32, 0xf2ae0e69#32,
  0xf2adccaa#32, 0xf2cdaca9#32, 0xf2adcc8c#32, 0xf2ccecaa#32, 0xf2ee6de9#32, 0xf2ce4c2c#32, 0xf2ed8f2a#32, 0xca090109#32,
  0xf2ec8dec#32, 0xca0a010a#32, 0xca0c016c#32, 0x910003e0#32, 0xa9002be9#32, 0xd28cae69#32, 0xf2af2e89#32, 0xa9022fe8#32,
  0xf2cc8c49#32, 0xa903ffff#32, 0xf2ee8ca9#32, 0xf9001bff#32, 0xca090169#32, 0xa90127ec#32, 0x94000000#32, 0x52801fe8#32,
  0x910003e0#32, 0xd10013a1#32, 0x52800022#32, 0x381fc3a8#32, 0x94000000#32, 0xa94327e8#32, 0xa9412fea#32, 0xaa08e128#32,
  0xa94033e9#32, 0xca0b010b#32, 0x8b090149#32, 0x8b0c016c#32, 0xcacacd2a#32, 0xcacbc18b#32, 0x93c98129#32, 0x8b0a018c#32,
  0x8b090169#32, 0x93cc818d#32, 0xcacabd8a#32, 0xcacbad2b#32, 0xca080128#32, 0xd2401da9#32, 0x8b0a0108#32, 0x8b090169#32,
  0xcacacd0a#32, 0x93c88108#32, 0xcacbc12b#32, 0x8b090149#32, 0x8b080168#32, 0xcacabd2a#32, 0x93c98129#32, 0xcacbad0b#32,
  0x8b080148#32, 0x8b090169#32, 0xcacacd0a#32, 0x93c88108#32, 0xcacbc12b#32, 0x8b090149#32, 0x8b080168#32, 0x93c9812c#32,
  0xcacabd29#32, 0xcacbad0b#32, 0x8b080128#32, 0x8b0c016a#32, 0xcac9cd08#32, 0xcacbc14b#32, 0x93cbad69#32, 0xcac8bd29#32,
  0x8b0a0108#32, 0xcac88129#32, 0xca080120#32, 0xa9457bfd#32, 0x910183ff#32, 0xd65f03c0#32
]

/-- Canonical 344-byte machine code of `RandomState::hash_one::<&str>`. -/
@[expose] def hashOneStrTemplateBytes : List (BitVec 8) := wordsToBytes hashOneStrTemplateWords

/-- Structural check matching any crate-emitted `RandomState::hash_one::<&str>` atom whose two
    `.call26` relocations at `+0x78` and `+0x90` target `writeTarget`. -/
structure HashOneStrAtomOk (writeTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  bytes_eq : atom.bytes = hashOneStrTemplateBytes := by decide
  relocs_eq : atom.relocs = [
    { offset := 0x78, kind := .call26, target := writeTarget, addend := 0 },
    { offset := 0x90, kind := .call26, target := writeTarget, addend := 0 }
  ] := by decide

/-- Canonical 88-instruction (`352` B) AArch64 body of `RandomState::hash_one::<&String>`. -/
@[expose] def hashOneStringTemplateWords : List (BitVec 32) := [
  0xd10183ff#32, 0xa9057bfd#32, 0x910143fd#32, 0xd28caea9#32, 0xd28e4c2a#32, 0xd28dedac#32, 0xa9402c08#32, 0xf2ae0e69#32,
  0xf2adccaa#32, 0xf2cdaca9#32, 0xf2adcc8c#32, 0xf2ccecaa#32, 0xf2ee6de9#32, 0xf2ce4c2c#32, 0xf2ed8f2a#32, 0xca090109#32,
  0xa9022fe8#32, 0xca0a010a#32, 0xa9408828#32, 0xa9002be9#32, 0xd28cae69#32, 0xf2ec8dec#32, 0xf2af2e89#32, 0xca0c016c#32,
  0x910003e0#32, 0xf2cc8c49#32, 0xaa0803e1#32, 0xa903ffff#32, 0xf2ee8ca9#32, 0xf9001bff#32, 0xca090169#32, 0xa90127ec#32,
  0x94000000#32, 0x52801fe8#32, 0x910003e0#32, 0xd10013a1#32, 0x52800022#32, 0x381fc3a8#32, 0x94000000#32, 0xa94327e8#32,
  0xa9412fea#32, 0xaa08e128#32, 0xa94033e9#32, 0xca0b010b#32, 0x8b090149#32, 0x8b0c016c#32, 0xcacacd2a#32, 0xcacbc18b#32,
  0x93c98129#32, 0x8b0a018c#32, 0x8b090169#32, 0x93cc818d#32, 0xcacabd8a#32, 0xcacbad2b#32, 0xca080128#32, 0xd2401da9#32,
  0x8b0a0108#32, 0x8b090169#32, 0xcacacd0a#32, 0x93c88108#32, 0xcacbc12b#32, 0x8b090149#32, 0x8b080168#32, 0xcacabd2a#32,
  0x93c98129#32, 0xcacbad0b#32, 0x8b080148#32, 0x8b090169#32, 0xcacacd0a#32, 0x93c88108#32, 0xcacbc12b#32, 0x8b090149#32,
  0x8b080168#32, 0x93c9812c#32, 0xcacabd29#32, 0xcacbad0b#32, 0x8b080128#32, 0x8b0c016a#32, 0xcac9cd08#32, 0xcacbc14b#32,
  0x93cbad69#32, 0xcac8bd29#32, 0x8b0a0108#32, 0xcac88129#32, 0xca080120#32, 0xa9457bfd#32, 0x910183ff#32, 0xd65f03c0#32
]

/-- Canonical 352-byte machine code of `RandomState::hash_one::<&String>`. -/
@[expose] def hashOneStringTemplateBytes : List (BitVec 8) := wordsToBytes hashOneStringTemplateWords

/-- Structural check matching any crate-emitted `RandomState::hash_one::<&String>` atom whose two
    `.call26` relocations at `+0x80` and `+0x98` target `writeTarget`. -/
structure HashOneStringAtomOk (writeTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  bytes_eq : atom.bytes = hashOneStringTemplateBytes := by decide
  relocs_eq : atom.relocs = [
    { offset := 0x80, kind := .call26, target := writeTarget, addend := 0 },
    { offset := 0x98, kind := .call26, target := writeTarget, addend := 0 }
  ] := by decide

/-! ## 2. Spatial Representation & Public `AbiSpec` Contracts -/

/-- Exclusive 72-byte memory layout of `core::hash::sip::Hasher<Sip13Rounds>`:
    `[v0 (+0), v2 (+8), v1 (+16), v3 (+24), k0 (+32), k1 (+40), length (+48), tail (+56), ntail (+64)]`. -/
@[expose] def SipHasher13Own (ptr : BitVec 64) (s : SipState13) : SepProp :=
  ⌜ptr.toNat + 72 ≤ 2 ^ 64 ∧ s.ntail < 8⌝ ∗
  ptsToU64 ptr .full s.lanes.v0 ∗
  ptsToU64 (ptr + 8#64) .full s.lanes.v2 ∗
  ptsToU64 (ptr + 16#64) .full s.lanes.v1 ∗
  ptsToU64 (ptr + 24#64) .full s.lanes.v3 ∗
  ptsToU64 (ptr + 32#64) .full s.k0 ∗
  ptsToU64 (ptr + 40#64) .full s.k1 ∗
  ptsToU64 (ptr + 48#64) .full s.length ∗
  ptsToU64 (ptr + 56#64) .full s.tail ∗
  ptsToU64 (ptr + 64#64) .full (BitVec.ofNat 64 s.ntail)

/-- Non-vacuity witness for `SipHasher13Own` from concrete 72-byte field ownership. -/
theorem SipHasher13Own_init (ptr k0 k1 : BitVec 64) (hbnd : ptr.toNat + 72 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (SipState13.init k0 k1).lanes.v0 ∗
      ptsToU64 (ptr + 8#64) .full (SipState13.init k0 k1).lanes.v2 ∗
      ptsToU64 (ptr + 16#64) .full (SipState13.init k0 k1).lanes.v1 ∗
      ptsToU64 (ptr + 24#64) .full (SipState13.init k0 k1).lanes.v3 ∗
      ptsToU64 (ptr + 32#64) .full (SipState13.init k0 k1).k0 ∗
      ptsToU64 (ptr + 40#64) .full (SipState13.init k0 k1).k1 ∗
      ptsToU64 (ptr + 48#64) .full (SipState13.init k0 k1).length ∗
      ptsToU64 (ptr + 56#64) .full (SipState13.init k0 k1).tail ∗
      ptsToU64 (ptr + 64#64) .full (BitVec.ofNat 64 (SipState13.init k0 k1).ntail)) ⊢
      SipHasher13Own ptr (SipState13.init k0 k1) := by
  unfold SipHasher13Own
  exact pure_sepConj_intro_left ⟨hbnd, by simp [SipState13.init]⟩ Entails.rfl

/-- `AbiSpec` for `core::hash::sip::Hasher::<Sip13Rounds>::write(&mut self, bytes: &[u8])`. -/
@[expose] def sip13WriteSpec (hPtr inPtr : BitVec 64) (s : SipState13)
    (dqIn : Dfrac) (inBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜inBytes.length < 2 ^ 63 ∧
      inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧
      rb.x0 = hPtr ∧
      rb.x1 = inPtr ∧
      rb.x2 = BitVec.ofNat 64 inBytes.length⌝ ∗
    SipHasher13Own hPtr s ∗
    ptsTo inPtr dqIn inBytes
  post := fun _ _ =>
    SipHasher13Own hPtr (sipWrite s inBytes) ∗
    ptsTo inPtr dqIn inBytes

#derive_abi_frames sip13WriteSpec

/-- `AbiSpec` for `std::hash::random::RandomState::hash_one::<&str>(&self, x: &str) -> u64`. -/
@[expose] def hashOneStrSpec (stPtr inPtr k0 k1 : BitVec 64)
    (dqSt dqIn : Dfrac) (inBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜stPtr.toNat + 16 ≤ 2 ^ 64 ∧
      inBytes.length < 2 ^ 63 ∧
      inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧
      rb.x0 = stPtr ∧
      rb.x1 = inPtr ∧
      rb.x2 = BitVec.ofNat 64 inBytes.length⌝ ∗
    ptsToU64 stPtr dqSt k0 ∗
    ptsToU64 (stPtr + 8#64) dqSt k1 ∗
    ptsTo inPtr dqIn inBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = sipHash13Str k0 k1 inBytes⌝ ∗
    ptsToU64 stPtr dqSt k0 ∗
    ptsToU64 (stPtr + 8#64) dqSt k1 ∗
    ptsTo inPtr dqIn inBytes

#derive_abi_frames hashOneStrSpec

/-- `AbiSpec` for `std::hash::random::RandomState::hash_one::<&String>(&self, x: &String) -> u64`,
    producing the identical `sipHash13Str k0 k1 inBytes` digest as `hash_one::<&str>`. -/
@[expose] def hashOneStringSpec (stPtr strPtr inPtr k0 k1 : BitVec 64)
    (dqSt dqHdr dqIn : Dfrac) (inBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜stPtr.toNat + 16 ≤ 2 ^ 64 ∧
      strPtr.toNat + 24 ≤ 2 ^ 64 ∧
      inBytes.length < 2 ^ 63 ∧
      inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧
      rb.x0 = stPtr ∧
      rb.x1 = strPtr⌝ ∗
    ptsToU64 stPtr dqSt k0 ∗
    ptsToU64 (stPtr + 8#64) dqSt k1 ∗
    ptsToU64 (strPtr + 8#64) dqHdr inPtr ∗
    ptsToU64 (strPtr + 16#64) dqHdr (BitVec.ofNat 64 inBytes.length) ∗
    ptsTo inPtr dqIn inBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = sipHash13Str k0 k1 inBytes⌝ ∗
    ptsToU64 stPtr dqSt k0 ∗
    ptsToU64 (stPtr + 8#64) dqSt k1 ∗
    ptsToU64 (strPtr + 8#64) dqHdr inPtr ∗
    ptsToU64 (strPtr + 16#64) dqHdr (BitVec.ofNat 64 inBytes.length) ∗
    ptsTo inPtr dqIn inBytes

#derive_abi_frames hashOneStringSpec

/-! ## 3. Canonical Atoms & Private Spatial/BitVec Helpers -/

private abbrev sip13WriteCanonAtom : CodeAtom :=
  { id := ⟨"ruststd_sip13_write", 0⟩
    debugName := "ruststd_sip13_write"
    align := 4
    bytes := sip13WriteTemplateBytes
    relocs := [] }

private abbrev hashOneStrCanonAtom : CodeAtom :=
  { id := ⟨"ruststd_hash_one_str", 0⟩
    debugName := "ruststd_hash_one_str"
    align := 4
    bytes := hashOneStrTemplateBytes
    relocs := [
      { offset := 0x78, kind := .call26, target := .atom sip13WriteCanonAtom.id 0, addend := 0 },
      { offset := 0x90, kind := .call26, target := .atom sip13WriteCanonAtom.id 0, addend := 0 }
    ] }

private abbrev hashOneStringCanonAtom : CodeAtom :=
  { id := ⟨"ruststd_hash_one_string", 0⟩
    debugName := "ruststd_hash_one_string"
    align := 4
    bytes := hashOneStringTemplateBytes
    relocs := [
      { offset := 0x80, kind := .call26, target := .atom sip13WriteCanonAtom.id 0, addend := 0 },
      { offset := 0x98, kind := .call26, target := .atom sip13WriteCanonAtom.id 0, addend := 0 }
    ] }

private theorem bv64_le_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_lt_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_add_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by bv_omega

private theorem bv64_sub_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by bv_omega

private theorem sp_sub_bnd {sp : BitVec 64} {n : Nat} (h : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 64 := by bv_omega

private theorem pack_sipHasher13 (hPtr : BitVec 64) (s : SipState13)
    (hbnd : hPtr.toNat + 72 ≤ 2 ^ 64) (hnt : s.ntail < 8) :
    ptsToU64 hPtr .full s.lanes.v0 ∗
    ptsToU64 (hPtr + 8#64) .full s.lanes.v2 ∗
    ptsToU64 (hPtr + 16#64) .full s.lanes.v1 ∗
    ptsToU64 (hPtr + 24#64) .full s.lanes.v3 ∗
    ptsToU64 (hPtr + 32#64) .full s.k0 ∗
    ptsToU64 (hPtr + 40#64) .full s.k1 ∗
    ptsToU64 (hPtr + 48#64) .full s.length ∗
    ptsToU64 (hPtr + 56#64) .full s.tail ∗
    ptsToU64 (hPtr + 64#64) .full (BitVec.ofNat 64 s.ntail) ⊢
    SipHasher13Own hPtr s :=
  pure_sepConj_intro_left ⟨hbnd, hnt⟩ (Entails.refl _)

private theorem pack_sipHasher13_init (sp k0 k1 : BitVec 64) (hbnd : sp.toNat + 72 ≤ 2 ^ 64) :
    ptsTo sp .full
      (leBytes64 (k0 ^^^ 0x736f6d6570736575#64) ++ leBytes64 (k0 ^^^ 0x6c7967656e657261#64)) ∗
    ptsTo (sp + 16#64) .full
      (leBytes64 (k1 ^^^ 0x646f72616e646f6d#64) ++ leBytes64 (k1 ^^^ 0x7465646279746573#64)) ∗
    ptsTo (sp + 32#64) .full (leBytes64 k0 ++ leBytes64 k1) ∗
    ptsToU64 (sp + 48#64) .full 0#64 ∗
    ptsTo (sp + 56#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ⊢
    SipHasher13Own sp (SipState13.init k0 k1) := by
  have h16 (p a b : BitVec 64) :
      ptsTo p .full (leBytes64 a ++ leBytes64 b) =
        ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b := by
    rw [ptsTo_append (by simp [leBytes64])]; rfl
  rw [h16, h16, h16, h16]; simp only [BitVec.add_assoc]
  refine Entails.trans ?_ (pack_sipHasher13 sp (SipState13.init k0 k1) hbnd (show 0 < 8 by decide))
  dsimp only [SipState13.init, SipLanes.init]; sep_perm

private theorem ptsTo_split2 (p : BitVec 64) (dq : Dfrac) (a b : List (BitVec 8))
    (h : a.length + b.length ≤ 2 ^ 64) :
    ptsTo p dq (a ++ b) = ptsTo p dq a ∗ ptsTo (p + BitVec.ofNat 64 a.length) dq b :=
  ptsTo_append h

private theorem ptsTo_split3 (p : BitVec 64) (dq : Dfrac) (a b c : List (BitVec 8))
    (h : a.length + (b.length + c.length) ≤ 2 ^ 64) :
    ptsTo p dq (a ++ b ++ c) =
      ptsTo p dq a ∗ (ptsTo (p + BitVec.ofNat 64 a.length) dq b ∗
        ptsTo (p + BitVec.ofNat 64 (a.length + b.length)) dq c) := by
  rw [List.append_assoc, ptsTo_append (by simp; omega), ptsTo_append (by omega),
      BitVec.add_assoc, bv64_add_nat]

private theorem ptsTo_split4 (p : BitVec 64) (dq : Dfrac) (a b c d : List (BitVec 8))
    (h : a.length + (b.length + (c.length + d.length)) ≤ 2 ^ 64) :
    ptsTo p dq (a ++ b ++ c ++ d) =
      ptsTo p dq a ∗ (ptsTo (p + BitVec.ofNat 64 a.length) dq b ∗
        (ptsTo (p + BitVec.ofNat 64 (a.length + b.length)) dq c ∗
          ptsTo (p + BitVec.ofNat 64 (a.length + b.length + c.length)) dq d)) := by
  rw [show a ++ b ++ c ++ d = a ++ b ++ (c ++ d) by simp [List.append_assoc],
      ptsTo_split3 p dq a b (c ++ d) (by simp; omega),
      ptsTo_append (by omega), BitVec.add_assoc, bv64_add_nat]

private theorem finish_drop_code (atom : CodeAtom) (pl : LinkPlacement) {LHS RHS : SepProp}
    (hperm : LHS ⊢ CodeAtomLoaded atom pl ∗ RHS) :
    LHS ⊢ |==> RHS :=
  Entails.trans hperm (Entails.trans (sepConj_elim_right _ _) (bupd_intro _))

/-! ## 4. Machine Proof of Canonical `Hasher::<Sip13Rounds>::write` -/

local macro "sip_pack_head_close0 " hcont:ident hx1:ident : tactic => `(tactic| (
  sym_bind_regs rb1
  refine Reaches.mono_pre (by sep_perm)
    ($hcont rb1 rfl ($hx1).symm rfl rfl rfl
      (by dsimp only [rb1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [packShortLE, word32OfBytesLE, word16OfBytesLE, hi])
      rfl rfl (by constructor <;> rfl))))

local macro "sip_pack_head_close " hcont:ident hx1:ident rwEq:ident : tactic => `(tactic| (
  sym_bind_regs rb1
  refine Reaches.mono_pre (by have h_ := $rwEq; rw [h_]; sep_perm)
    ($hcont rb1 rfl ($hx1).symm rfl rfl rfl
      (by dsimp only [rb1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [packShortLE, word32OfBytesLE, word16OfBytesLE, hi])
      rfl rfl (by constructor <;> rfl))))

/-- Phase 1 (`+0x024` → `+0x080`): pack `fill ∈ {0..7}` bytes from `[inPtr]` into `x10`. -/
private theorem step_sip_pack_head {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp} {rb : MachineRegs}
    {inPtr : BitVec 64} {dqIn : Dfrac} {inBytes : List (BitVec 8)} {fill : Nat}
    {post : BitVec 64 → SepProp}
    (hfill8 : fill < 8) (hfill_le : fill ≤ inBytes.length)
    (hbnd : inPtr.toNat + inBytes.length ≤ 2 ^ 64)
    (hx1 : rb.x1 = inPtr) (hx11 : rb.x11 = BitVec.ofNat 64 fill)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x0 = rb.x0 → rb'.x1 = rb.x1 → rb'.x2 = rb.x2 →
      rb'.x8 = rb.x8 → rb'.x9 = rb.x9 → rb'.x10 = packShortLE inBytes fill →
      rb'.x30 = rb.x30 → rb'.sp = rb.sp → CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr sip13WriteCanonAtom.id + 0x080#64)
        (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb' ∗ ptsTo inPtr dqIn inBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr sip13WriteCanonAtom.id + 0x024#64)
      (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb ∗ ptsTo inPtr dqIn inBytes ∗ R) post := by
  have hz4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 := by decide
  have hz2 : (0#64 ||| 2#64 : BitVec 64) = 2#64 := by decide
  have hz6 : (4#64 ||| 2#64 : BitVec 64) = 6#64 := by decide
  obtain _ | _ | _ | _ | _ | _ | _ | _ | fill := fill
  · norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x080; sip_pack_head_close0 hcont hx1
  · rcases inBytes with _ | ⟨b0, rest⟩; · simp at hfill_le
    have hsp_in : ptsTo inPtr dqIn (b0 :: rest) =
        ptsTo inPtr dqIn [b0] ∗ ptsTo (inPtr + 1#64) dqIn rest :=
      ptsTo_split2 inPtr dqIn [b0] rest (by simp at hbnd ⊢; omega)
    rw [hsp_in]; norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x080; sip_pack_head_close hcont hx1 hsp_in
  · rcases inBytes with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;> try (simp at hfill_le; done)
    have hsp_in : ptsTo inPtr dqIn (b0 :: b1 :: rest) =
        ptsTo inPtr dqIn [b0, b1] ∗ ptsTo (inPtr + 2#64) dqIn rest :=
      ptsTo_split2 inPtr dqIn [b0, b1] rest (by simp at hbnd ⊢; omega)
    rw [hsp_in]; norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x080; sip_pack_head_close hcont hx1 hsp_in
  · rcases inBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩ <;> try (simp at hfill_le; done)
    have hsp_in : ptsTo inPtr dqIn (b0 :: b1 :: b2 :: rest) =
        ptsTo inPtr dqIn [b0, b1] ∗ (ptsTo (inPtr + 2#64) dqIn [b2] ∗ ptsTo (inPtr + 3#64) dqIn rest) :=
      ptsTo_split3 inPtr dqIn [b0, b1] [b2] rest (by simp at hbnd ⊢; omega)
    rw [hsp_in]; norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x070; conv => arg 3; simp only [hz2]
    sym_steps to 0x080; sip_pack_head_close hcont hx1 hsp_in
  · rcases inBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (simp at hfill_le; done)
    have hsp_in : ptsTo inPtr dqIn (b0 :: b1 :: b2 :: b3 :: rest) =
        ptsTo inPtr dqIn [b0, b1, b2, b3] ∗ ptsTo (inPtr + 4#64) dqIn rest :=
      ptsTo_split2 inPtr dqIn [b0, b1, b2, b3] rest (by simp at hbnd ⊢; omega)
    rw [hsp_in]; norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x080; sip_pack_head_close hcont hx1 hsp_in
  · rcases inBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
      try (simp at hfill_le; done)
    have hsp_in : ptsTo inPtr dqIn (b0 :: b1 :: b2 :: b3 :: b4 :: rest) =
        ptsTo inPtr dqIn [b0, b1, b2, b3] ∗ (ptsTo (inPtr + 4#64) dqIn [b4] ∗ ptsTo (inPtr + 5#64) dqIn rest) :=
      ptsTo_split3 inPtr dqIn [b0, b1, b2, b3] [b4] rest (by simp at hbnd ⊢; omega)
    rw [hsp_in]; norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x070; conv => arg 3; simp only [hz4]
    sym_steps to 0x080; sip_pack_head_close hcont hx1 hsp_in
  · rcases inBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, rest⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hfill_le; done)
    have hsp_in : ptsTo inPtr dqIn (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) =
        ptsTo inPtr dqIn [b0, b1, b2, b3] ∗ (ptsTo (inPtr + 4#64) dqIn [b4, b5] ∗ ptsTo (inPtr + 6#64) dqIn rest) :=
      ptsTo_split3 inPtr dqIn [b0, b1, b2, b3] [b4, b5] rest (by simp at hbnd ⊢; omega)
    rw [hsp_in]; norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x054; conv => arg 3; simp only [hz4]
    sym_steps to 0x080; sip_pack_head_close hcont hx1 hsp_in
  · rcases inBytes with
      _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, rest⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hfill_le; done)
    have hsp_in : ptsTo inPtr dqIn (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest) =
        ptsTo inPtr dqIn [b0, b1, b2, b3] ∗
          (ptsTo (inPtr + 4#64) dqIn [b4, b5] ∗
            (ptsTo (inPtr + 6#64) dqIn [b6] ∗ ptsTo (inPtr + 7#64) dqIn rest)) :=
      ptsTo_split4 inPtr dqIn [b0, b1, b2, b3] [b4, b5] [b6] rest (by simp at hbnd ⊢; omega)
    rw [hsp_in]; norm_regs; conv => arg 3; simp only [hx1, hx11]
    sym_steps to 0x054; conv => arg 3; simp only [hz4]
    sym_steps to 0x070; conv => arg 3; simp only [hz6]
    sym_steps to 0x080; sip_pack_head_close hcont hx1 hsp_in
  · omega

/-- Phase 2 (`+0x104` → `+0x144`): absorb `k + 1` consecutive 8-byte blocks into registers
    `(x14, x11, x13, x12) = (v0, v1, v2, v3)`. -/
private theorem step_sip_blocks_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {inPtr : BitVec 64} {dqIn : Dfrac} {inBytes : List (BitVec 8)}
    {baseOff : Nat} (hbase8 : baseOff < 8) (k : Nat)
    {done : Nat} {lanes : SipLanes} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (htot_le : baseOff + 8 * (done + (k + 1)) ≤ inBytes.length)
    (hlen63 : inBytes.length < 2 ^ 63) (hbnd : inPtr.toNat + inBytes.length ≤ 2 ^ 64)
    (hx1 : rb.x1 = inPtr) (hx8 : rb.x8 = BitVec.ofNat 64 (baseOff + 8 * done))
    (hx10 : rb.x10 = BitVec.ofNat 64 (8 * (done + (k + 1))))
    (hv0 : rb.x14 = lanes.v0) (hv1 : rb.x11 = lanes.v1)
    (hv2 : rb.x13 = lanes.v2) (hv3 : rb.x12 = lanes.v3)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x0 = rb.x0 → rb'.x1 = rb.x1 →
      rb'.x8 = BitVec.ofNat 64 (baseOff + 8 * (done + (k + 1))) → rb'.x9 = rb.x9 →
      rb'.x14 = (compressBlocks lanes inBytes (baseOff + 8 * done) (k + 1)).v0 →
      rb'.x11 = (compressBlocks lanes inBytes (baseOff + 8 * done) (k + 1)).v1 →
      rb'.x13 = (compressBlocks lanes inBytes (baseOff + 8 * done) (k + 1)).v2 →
      rb'.x12 = (compressBlocks lanes inBytes (baseOff + 8 * done) (k + 1)).v3 →
      rb'.x30 = rb.x30 → rb'.sp = rb.sp → CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr sip13WriteCanonAtom.id + 0x144#64)
        (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb' ∗ ptsTo inPtr dqIn inBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr sip13WriteCanonAtom.id + 0x104#64)
      (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb ∗ ptsTo inPtr dqIn inBytes ∗ R) post := by
  norm_regs; conv => arg 3; simp only [hx1, hx8, hx10, hv0, hv1, hv2, hv3]
  ptsTo_focus inPtr (baseOff + 8 * done) 8
  have hsl8 : (readSlice inBytes (baseOff + 8 * done) 8).length = 8 := by
    rw [readSlice]; simp; omega
  sym_steps to 0x140; ptsTo_unfocus inPtr
  have hadd8 : BitVec.ofNat 64 (baseOff + 8 * done) + 8#64 =
      BitVec.ofNat 64 (baseOff + 8 * (done + 1)) := by bv_omega
  have hblk := sip_hw_write_block_eq lanes (word64OfBytesLE inBytes (baseOff + 8 * done))
  sym_branch hmore
  · cases k with
    | zero =>
      exfalso; rw [hadd8] at hmore
      have := (bv64_lt_iff_nat (by omega) (by omega)).mp (of_decide_eq_true hmore); omega
    | succ k =>
      sym_generalize_regs rbMid keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x8, x9, x10,
        x11, x12, x13, x14]
      have htot_eq : done + (k + 1 + 1) = (done + 1) + (k + 1) := by omega
      have hoff_eq : baseOff + 8 * done + 8 = baseOff + 8 * (done + 1) := by omega
      refine Reaches.mono_pre (by sep_perm)
        (step_sip_blocks_loop hbase8 k (done := done + 1)
          (lanes := lanes.compressBlock (word64OfBytesLE inBytes (baseOff + 8 * done)))
          (rb := rbMid) (by omega) hlen63 hbnd (by simp [*]) (by rw [‹rbMid.x8 = _›, hadd8])
          (by rw [‹rbMid.x10 = _›, ← htot_eq])
          (by rw [‹rbMid.x14 = _›]; simpa [sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v0 hblk)
          (by rw [‹rbMid.x11 = _›]; simpa [sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v1 hblk)
          (by rw [‹rbMid.x13 = _›]; simpa [sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v2 hblk)
          (by rw [‹rbMid.x12 = _›]; simpa [sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v3 hblk)
          fun rbEnd hx0_e hx1_e hx8_e hx9_e hv0_e hv1_e hv2_e hv3_e hx30_e hsp_e hcs_e =>
            hcont rbEnd (hx0_e.trans ‹rbMid.x0 = _›) (by rw [hx1_e]; simp [*])
              (by rw [hx8_e, ← htot_eq]) (hx9_e.trans ‹rbMid.x9 = _›)
              (by simpa [compressBlocks, hoff_eq] using hv0_e)
              (by simpa [compressBlocks, hoff_eq] using hv1_e)
              (by simpa [compressBlocks, hoff_eq] using hv2_e)
              (by simpa [compressBlocks, hoff_eq] using hv3_e)
              (hx30_e.trans ‹rbMid.x30 = _›) (hsp_e.trans ‹rbMid.sp = _›)
              (CalleeSavedPreserved.trans (by constructor <;> simp [*]) hcs_e))
  · cases k with
    | zero =>
      sym_generalize_regs rbExit keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x8, x9, x11, x12, x13, x14]
      exact Reaches.mono_pre (by sep_perm)
        (hcont rbExit ‹rbExit.x0 = _› (by simp [*]) (by rw [‹rbExit.x8 = _›, hadd8]) ‹rbExit.x9 = _›
          (by rw [‹rbExit.x14 = _›]; simpa [compressBlocks, sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v0 hblk)
          (by rw [‹rbExit.x11 = _›]; simpa [compressBlocks, sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v1 hblk)
          (by rw [‹rbExit.x13 = _›]; simpa [compressBlocks, sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v2 hblk)
          (by rw [‹rbExit.x12 = _›]; simpa [compressBlocks, sip_word64OfBytesLE_readSlice_eight] using congrArg SipLanes.v3 hblk)
          ‹rbExit.x30 = _› ‹rbExit.sp = _› (by constructor <;> simp [*]))
    | succ k =>
      exfalso; rw [hadd8] at hmore
      have hnlt : ¬ (baseOff + 8 * (done + 1) < 8 * (done + (k + 1 + 1))) := fun hlt =>
        absurd ((bv64_lt_iff_nat (by omega) (by omega)).mpr hlt) (of_decide_eq_false hmore)
      omega
termination_by k

local macro "sip_pack_tail_close0 " hcont:ident hsplit:ident hdrop:ident
    bs:term "," n:num "," rhs:term : tactic => `(tactic| (
  sym_step; sym_bind_regs rb1
  have hp : $rhs = packShortLE $bs $n := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [packShortLE, word32OfBytesLE, word16OfBytesLE, hi]
  refine Reaches.mono_pre ?_ ($hcont rb1 rfl rfl (by constructor <;> rfl))
  have hdrop' := $hdrop; have hsplit' := $hsplit
  rw [hdrop', ← hp, hsplit', hdrop']; sep_perm))

local macro "sip_pack_tail_close " hcont:ident hsplit:ident hdrop:ident
    bs:term "," n:num "," rhs:term "," rwEq:ident : tactic => `(tactic| (
  sym_step; sym_bind_regs rb1
  have hp : $rhs = packShortLE $bs $n := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [packShortLE, word32OfBytesLE, word16OfBytesLE, hi]
  refine Reaches.mono_pre ?_ ($hcont rb1 rfl rfl (by constructor <;> rfl))
  have hdrop' := $hdrop; have hsplit' := $hsplit; have ht' := $rwEq
  rw [hdrop', ← hp, hsplit', hdrop', ht']; sep_perm))

/-- Phase 3 (`+0x14c` → `ret`): pack `left ∈ {0..7}` trailing bytes at `inPtr + off` into
    `[hPtr + 56, hPtr + 64]` and return to `rb.x30`. -/
private theorem step_sip_pack_tail {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp} {rb : MachineRegs}
    {hPtr inPtr oldTail oldNtail : BitVec 64}
    {dqIn : Dfrac} {inBytes : List (BitVec 8)} {off left : Nat}
    {post : BitVec 64 → SepProp}
    (hleft8 : left < 8) (hsum : off + left = inBytes.length)
    (hlen63 : inBytes.length < 2 ^ 63)
    (_hbnd : inPtr.toNat + inBytes.length ≤ 2 ^ 64) (_hhbnd : hPtr.toNat + 72 ≤ 2 ^ 64)
    (hx0 : rb.x0 = hPtr) (hx1 : rb.x1 = inPtr)
    (hx8 : rb.x8 = BitVec.ofNat 64 off) (hx9 : rb.x9 = BitVec.ofNat 64 left)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x30 = rb.x30 → rb'.sp = rb.sp → CalleeSavedPreserved rb rb' →
      Reaches onExit rb.x30
        (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb' ∗
          ptsToU64 (hPtr + 56#64) .full (packShortLE (inBytes.drop off) left) ∗
          ptsToU64 (hPtr + 64#64) .full (BitVec.ofNat 64 left) ∗
          ptsTo inPtr dqIn inBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr sip13WriteCanonAtom.id + 0x14c#64)
      (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb ∗
        ptsToU64 (hPtr + 56#64) .full oldTail ∗ ptsToU64 (hPtr + 64#64) .full oldNtail ∗
        ptsTo inPtr dqIn inBytes ∗ R) post := by
  have hsplit := ptsTo_split_at_eq (base := inPtr) (dq := dqIn) (bs := inBytes) (k := off)
    (by omega) (by omega)
  have hdlen : (inBytes.drop off).length = left := by simp; omega
  have hz4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 := by decide
  have hoff_add (d : Nat) :
      (inPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 d = inPtr + BitVec.ofNat 64 (off + d) := by
    rw [BitVec.add_assoc, bv64_add_nat]
  have hoff_comm (d : Nat) :
      BitVec.ofNat 64 d + BitVec.ofNat 64 off = BitVec.ofNat 64 (off + d) := by
    rw [BitVec.add_comm, bv64_add_nat]
  rw [hsplit]
  obtain _ | _ | _ | _ | _ | _ | _ | _ | left := left
  · rcases hdrop : inBytes.drop off with _ | _ <;> try (rw [hdrop] at hdlen; simp at hdlen; done)
    norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x180; sym_step
    sym_generalize_regs rb1 keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
      x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30]
    refine Reaches.mono_pre ?_ (hcont rb1 ‹rb1.x30 = _› ‹rb1.sp = _› (by constructor <;> simp [*]))
    simp only [hdrop, packShortLE]; rw [hsplit, hdrop]; sep_perm
  · rcases hdrop : inBytes.drop off with _ | ⟨b0, _ | _⟩ <;>
      try (rw [hdrop] at hdlen; simp at hdlen; done)
    norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x1ac
    conv => arg 3; simp only [BitVec.zero_add]
    sym_steps to 0x1bc
    sip_pack_tail_close0 hcont hsplit hdrop [b0], 1, (BitVec.zeroExtend 64 b0)
  · rcases hdrop : inBytes.drop off with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;>
      try (rw [hdrop] at hdlen; simp at hdlen; done)
    norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x180
    sip_pack_tail_close0 hcont hsplit hdrop [b0, b1], 2, (BitVec.zeroExtend 64 (word16OfBytesLE [b0, b1] 0))
  · rcases hdrop : inBytes.drop off with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;>
      try (rw [hdrop] at hdlen; simp at hdlen; done)
    have hsp_t : ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2] =
        ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1] ∗
          ptsTo (inPtr + BitVec.ofNat 64 (off + 2)) dqIn [b2] := by
      simpa [hoff_add 2] using ptsTo_split2 (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1] [b2] (by simp)
    rw [hsp_t]; norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x1ac; conv => arg 3; simp only [hoff_comm 2]
    sym_steps to 0x1bc
    sip_pack_tail_close hcont hsplit hdrop [b0, b1, b2], 3,
      ((BitVec.zeroExtend 64 b2 <<< 16) ||| BitVec.zeroExtend 64 (word16OfBytesLE [b0, b1] 0)), hsp_t
  · rcases hdrop : inBytes.drop off with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
      try (rw [hdrop] at hdlen; simp at hdlen; done)
    norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x180
    sip_pack_tail_close0 hcont hsplit hdrop [b0, b1, b2, b3], 4, (BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0))
  · rcases hdrop : inBytes.drop off with
      _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩ <;>
      try (rw [hdrop] at hdlen; simp at hdlen; done)
    have hsp_t : ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3, b4] =
        ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3] ∗
          ptsTo (inPtr + BitVec.ofNat 64 (off + 4)) dqIn [b4] := by
      simpa [hoff_add 4] using ptsTo_split2 (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3] [b4] (by simp)
    rw [hsp_t]; norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x168; conv => arg 3; simp only [hz4]
    sym_steps to 0x1ac; conv => arg 3; simp only [hoff_comm 4]
    sym_steps to 0x1bc
    sip_pack_tail_close hcont hsplit hdrop [b0, b1, b2, b3, b4], 5,
      ((BitVec.zeroExtend 64 b4 <<< 32) ||| BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0)), hsp_t
  · rcases hdrop : inBytes.drop off with
      _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try (rw [hdrop] at hdlen; simp at hdlen; done)
    have hsp_t : ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3, b4, b5] =
        ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3] ∗
          ptsTo (inPtr + BitVec.ofNat 64 (off + 4)) dqIn [b4, b5] := by
      simpa [hoff_add 4] using ptsTo_split2 (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3] [b4, b5] (by simp)
    rw [hsp_t]; norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x168; conv => arg 3; simp only [hz4]
    sym_steps to 0x180
    sip_pack_tail_close hcont hsplit hdrop [b0, b1, b2, b3, b4, b5], 6,
      ((BitVec.zeroExtend 64 (word16OfBytesLE [b4, b5] 0) <<< 32) |||
        BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0)), hsp_t
  · rcases hdrop : inBytes.drop off with
      _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (rw [hdrop] at hdlen; simp at hdlen; done)
    have hsp_t : ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3, b4, b5, b6] =
        ptsTo (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3] ∗
          (ptsTo (inPtr + BitVec.ofNat 64 (off + 4)) dqIn [b4, b5] ∗
            ptsTo (inPtr + BitVec.ofNat 64 (off + 6)) dqIn [b6]) := by
      simpa [hoff_add 4, hoff_add 6] using
        ptsTo_split3 (inPtr + BitVec.ofNat 64 off) dqIn [b0, b1, b2, b3] [b4, b5] [b6] (by simp)
    rw [hsp_t]; norm_regs; conv => arg 3; simp only [hx0, hx1, hx8, hx9]
    sym_steps to 0x168; conv => arg 3; simp only [hz4]
    sym_steps to 0x1ac; conv => arg 3; simp only [hoff_comm 6]
    sym_steps to 0x1bc
    sip_pack_tail_close hcont hsplit hdrop [b0, b1, b2, b3, b4, b5, b6], 7,
      ((BitVec.zeroExtend 64 b6 <<< 48) |||
        ((BitVec.zeroExtend 64 (word16OfBytesLE [b4, b5] 0) <<< 32) |||
          BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0))), hsp_t
  · omega

/-- Shared Phase 2 + Phase 3 continuation from `+0x0e8` (`rem = inBytes.length - baseOff`). -/
private theorem step_sip_from_0e8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp} {rb : MachineRegs}
    {hPtr inPtr k0 k1 newLen curTail curNtail : BitVec 64}
    {lanes : SipLanes} {dqIn : Dfrac} {inBytes : List (BitVec 8)} {baseOff : Nat}
    {post : BitVec 64 → SepProp}
    (hbase8 : baseOff < 8) (hbase_le : baseOff ≤ inBytes.length)
    (hlen63 : inBytes.length < 2 ^ 63) (hbnd : inPtr.toNat + inBytes.length ≤ 2 ^ 64)
    (hhbnd : hPtr.toNat + 72 ≤ 2 ^ 64)
    (hx0 : rb.x0 = hPtr) (hx1 : rb.x1 = inPtr)
    (hx2 : rb.x2 = BitVec.ofNat 64 inBytes.length) (hx8 : rb.x8 = BitVec.ofNat 64 baseOff)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x30 = rb.x30 → rb'.sp = rb.sp → CalleeSavedPreserved rb rb' →
      Reaches onExit rb.x30
        (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb' ∗
          SipHasher13Own hPtr
            { lanes := compressBlocks lanes inBytes baseOff ((inBytes.length - baseOff) / 8)
              k0 := k0, k1 := k1, length := newLen
              tail := packShortLE
                (inBytes.drop (baseOff + 8 * ((inBytes.length - baseOff) / 8)))
                ((inBytes.length - baseOff) % 8)
              ntail := (inBytes.length - baseOff) % 8 } ∗
          ptsTo inPtr dqIn inBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr sip13WriteCanonAtom.id + 0x0e8#64)
      (CodeAtomLoaded sip13WriteCanonAtom pl ∗ regsOwn rb ∗
        ptsToU64 hPtr .full lanes.v0 ∗ ptsToU64 (hPtr + 8#64) .full lanes.v2 ∗
        ptsToU64 (hPtr + 16#64) .full lanes.v1 ∗ ptsToU64 (hPtr + 24#64) .full lanes.v3 ∗
        ptsToU64 (hPtr + 32#64) .full k0 ∗ ptsToU64 (hPtr + 40#64) .full k1 ∗
        ptsToU64 (hPtr + 48#64) .full newLen ∗ ptsToU64 (hPtr + 56#64) .full curTail ∗
        ptsToU64 (hPtr + 64#64) .full curNtail ∗ ptsTo inPtr dqIn inBytes ∗ R) post := by
  let rem := inBytes.length - baseOff
  let sOut : SipState13 :=
    { lanes := compressBlocks lanes inBytes baseOff (rem / 8)
      k0, k1, length := newLen
      tail := packShortLE (inBytes.drop (baseOff + 8 * (rem / 8))) (rem % 8)
      ntail := rem % 8 }
  have hsub_rem : BitVec.ofNat 64 inBytes.length - BitVec.ofNat 64 baseOff =
      BitVec.ofNat 64 rem := bv64_sub_nat hbase_le (by omega)
  norm_regs; conv => arg 3; simp only [hx0, hx1, hx2, hx8]
  sym_steps to 0x0f8
  conv => arg 3; simp only [hsub_rem, sip_and_mask_align8 rem (by omega), sip_and_mask_mod8 rem (by omega)]
  cases hnblk : rem / 8 with
  | zero =>
    conv => arg 3; simp only [hnblk]
    sym_branch hskip
    · sym_generalize_regs rbTail keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x8, x9]
      refine Reaches.mono_pre (by sep_perm)
        (step_sip_pack_tail (rb := rbTail) (oldTail := curTail) (oldNtail := curNtail)
          (dqIn := dqIn) (off := baseOff) (left := rem % 8) (Nat.mod_lt _ (by decide))
          (by omega) hlen63 hbnd hhbnd ‹rbTail.x0 = _› ‹rbTail.x1 = _› ‹rbTail.x8 = _› ‹rbTail.x9 = _›
          fun rbEnd hx30_e hsp_e hcs_e => ?_)
      rw [‹rbTail.x30 = _›]
      have hp := pack_sipHasher13 hPtr sOut hhbnd (Nat.mod_lt _ (by decide))
      conv at hp => lhs; simp only [sOut, hnblk, compressBlocks, Nat.mul_zero, Nat.add_zero]
      sep_apply hp
      exact Reaches.mono_pre (by sep_perm)
        (hcont rbEnd (hx30_e.trans ‹rbTail.x30 = _›) (hsp_e.trans ‹rbTail.sp = _›)
          (CalleeSavedPreserved.trans (by constructor <;> simp [*]) hcs_e))
    · exfalso
      exact absurd ((bv64_le_iff_nat (by decide) (by omega)).mpr (Nat.zero_le _))
        (of_decide_eq_false hskip)
  | succ k =>
    conv => arg 3; simp only [hnblk]
    sym_branch hskip
    · exfalso
      have hge := (bv64_le_iff_nat (by have := Nat.mul_div_le rem 8; omega) (by omega)).mp
        (of_decide_eq_true hskip)
      omega
    · sym_steps to 0x104
      sym_generalize_regs rbLoop0 keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x8, x9, x10,
        x11, x12, x13, x14]
      have htot0 : 0 + (k + 1) = k + 1 := Nat.zero_add _
      have hoff0 : baseOff + 8 * 0 = baseOff := by omega
      refine Reaches.mono_pre (by sep_perm)
        (step_sip_blocks_loop (dqIn := dqIn) hbase8 k (done := 0) (lanes := lanes) (rb := rbLoop0)
          (by have := Nat.mul_div_le rem 8; omega) hlen63 hbnd ‹rbLoop0.x1 = _›
          (by rw [‹rbLoop0.x8 = _›, hoff0]) (by rw [‹rbLoop0.x10 = _›, htot0])
          ‹rbLoop0.x14 = _› ‹rbLoop0.x11 = _› ‹rbLoop0.x13 = _› ‹rbLoop0.x12 = _›
          fun rbLoopEnd hx0_l hx1_l hx8_l hx9_l hv0_l hv1_l hv2_l hv3_l hx30_l hsp_l hcs_l => ?_)
      simp only [hoff0] at hv0_l hv1_l hv2_l hv3_l
      norm_regs; conv => arg 3; simp only [hx0_l, ‹rbLoop0.x0 = _›, hv0_l, hv1_l, hv2_l, hv3_l]
      sym_steps to 0x14c
      sym_generalize_regs rbTail keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x8, x9]
      refine Reaches.mono_pre (by sep_perm)
        (step_sip_pack_tail (rb := rbTail) (oldTail := curTail) (oldNtail := curNtail)
          (dqIn := dqIn) (off := baseOff + 8 * (k + 1)) (left := rem % 8)
          (Nat.mod_lt _ (by decide)) (by have := Nat.div_add_mod rem 8; omega)
          hlen63 hbnd hhbnd ‹rbTail.x0 = _›
          (by rw [‹rbTail.x1 = _›, hx1_l, ‹rbLoop0.x1 = _›])
          (by rw [‹rbTail.x8 = _›, hx8_l, htot0])
          (by rw [‹rbTail.x9 = _›, hx9_l, ‹rbLoop0.x9 = _›])
          fun rbEnd hx30_e hsp_e hcs_e => ?_)
      rw [‹rbTail.x30 = _›, hx30_l, ‹rbLoop0.x30 = _›]
      have hp := pack_sipHasher13 hPtr sOut hhbnd (Nat.mod_lt _ (by decide))
      conv at hp => lhs; simp only [sOut, hnblk]
      sep_apply hp
      exact Reaches.mono_pre (by sep_perm)
        (hcont rbEnd
          (hx30_e.trans (‹rbTail.x30 = _›.trans (hx30_l.trans ‹rbLoop0.x30 = _›)))
          (hsp_e.trans (‹rbTail.sp = _›.trans (hsp_l.trans ‹rbLoop0.sp = _›)))
          (CalleeSavedPreserved.trans
            (CalleeSavedPreserved.trans (by constructor <;> simp [*]) hcs_l)
            (CalleeSavedPreserved.trans (by constructor <;> simp [*]) hcs_e)))

private theorem sip13_write_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPtr inPtr : BitVec 64) (s : SipState13)
    (dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr sip13WriteCanonAtom.id)
      (CodeAtomLoaded sip13WriteCanonAtom pl)
      (sip13WriteSpec hPtr inPtr s dqIn inBytes) := by
  sym_open_inv SipHasher13Own as ⟨hlen63, hbnd, hx0, hx1, hx2, hhbnd, hnt8⟩
  norm_regs; conv => arg 3; simp only [hx0, hx1, hx2]
  by_cases hnt0 : s.ntail = 0
  · conv => arg 3; simp only [hnt0]
    sym_steps to 0x0e8
    sym_generalize_regs rbE8 keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
      x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8]
    refine Reaches.mono_pre (by sep_perm)
      (step_sip_from_0e8 (rb := rbE8) (lanes := s.lanes) (k0 := s.k0) (k1 := s.k1)
        (newLen := s.length + BitVec.ofNat 64 inBytes.length)
        (curTail := s.tail) (curNtail := 0#64) (dqIn := dqIn)
        (baseOff := 0) (by decide) (Nat.zero_le _)
        hlen63 hbnd hhbnd ‹rbE8.x0 = _› ‹rbE8.x1 = _› ‹rbE8.x2 = _› ‹rbE8.x8 = _›
        fun rbEnd _ _ hcs_e => ?_)
    have hwrite_eq : sipWrite s inBytes =
        { s with
          lanes := compressBlocks s.lanes inBytes 0 (inBytes.length / 8)
          length := s.length + BitVec.ofNat 64 inBytes.length
          tail := packShortLE (inBytes.drop (8 * (inBytes.length / 8))) (inBytes.length % 8)
          ntail := inBytes.length % 8 } := by dsimp only [sipWrite]; simp [hnt0]
    conv => arg 3; simp only [Nat.sub_zero, Nat.zero_add]
    rw [hwrite_eq]
    exact Reaches.ret ‹rbE8.x30 = _›
      (CalleeSavedPreserved.trans (by constructor <;> simp [*]) hcs_e)
      (finish_drop_code sip13WriteCanonAtom pl (by sep_perm))
  · let needed := 8 - s.ntail
    let fill := min needed inBytes.length
    sym_steps to 0x010; sym_branch hcbz
    · exfalso
      have h0 : (BitVec.ofNat 64 s.ntail).toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true hcbz)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; exact hnt0 h0
    · sym_steps to 0x024
      sym_generalize_regs rb24 keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8, x9, x11]
      have hneed_eq :
          BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) - BitVec.ofNat 64 s.ntail =
            BitVec.ofNat 64 needed := by
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 by decide,
            bv64_sub_nat (by omega) (by decide)]
      have hfill_eq : rb24.x11 = BitVec.ofNat 64 fill := by
        rw [‹rb24.x11 = _›, hneed_eq]
        by_cases hlt : needed < inBytes.length
        · simp [(bv64_lt_iff_nat (by omega) (by omega)).mpr hlt, show fill = needed by omega]
        · have hnlt : ¬ (BitVec.ofNat 64 needed < BitVec.ofNat 64 inBytes.length) := fun h =>
            hlt ((bv64_lt_iff_nat (by omega) (by omega)).mp h)
          simp [hnlt, show fill = inBytes.length by omega]
      refine Reaches.mono_pre (by sep_perm)
        (step_sip_pack_head (rb := rb24) (dqIn := dqIn) (fill := fill)
          (by omega) (Nat.min_le_right _ _) hbnd ‹rb24.x1 = _› hfill_eq
          fun rb80 hx0_80 hx1_80 hx2_80 hx8_80 hx9_80 hx10_80 hx30_80 _ hcs_80 => ?_)
      norm_regs
      conv => arg 3; simp only [hx0_80, hx1_80, hx2_80, hx8_80, hx9_80, hx10_80,
        ‹rb24.x0 = _›, ‹rb24.x1 = _›, ‹rb24.x2 = _›, ‹rb24.x8 = _›, ‹rb24.x9 = _›, hneed_eq]
      sym_steps to 0x098
      conv => arg 3; simp only [sip_ubfiz_shift_eq s.ntail hnt8]
      by_cases hshort : inBytes.length < needed
      · sym_branch hge
        · exfalso; have := (bv64_le_iff_nat (by omega) (by omega)).mp (of_decide_eq_true hge); omega
        · sym_steps to 0x0a4; sym_step
          sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30]
          let sShort : SipState13 :=
            { s with
              length := s.length + BitVec.ofNat 64 inBytes.length
              tail := s.tail ||| ((packShortLE inBytes fill) <<< ((s.ntail % 8) * 8))
              ntail := s.ntail + inBytes.length }
          have hwrite_eq : sipWrite s inBytes = sShort := by
            dsimp only [sipWrite]; simp [hnt0, needed, fill, hshort, sShort]
          conv => arg 3; simp only [bv64_add_nat s.ntail inBytes.length]
          have hp := pack_sipHasher13 hPtr sShort hhbnd (show sShort.ntail < 8 by dsimp [sShort]; omega)
          conv at hp => lhs; dsimp only [sShort]
          sep_apply hp; rw [hwrite_eq]
          have hcs_tot : CalleeSavedPreserved rb0 rbEnd :=
            CalleeSavedPreserved.trans (by constructor <;> simp [*])
              (CalleeSavedPreserved.trans hcs_80 (by constructor <;> simp [*]))
          exact Reaches.ret (hx30_80.trans ‹rb24.x30 = _›) hcs_tot
            (finish_drop_code sip13WriteCanonAtom pl (by sep_perm))
      · sym_branch hge
        · generalize hword :
              s.tail ||| ((packShortLE inBytes fill) <<< ((s.ntail % 8) * 8)) = word
          sym_steps to 0x0e8
          sym_generalize_regs rbE8 keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8]
          have hblk := sip_hw_write_block_eq s.lanes word
          have hv0_eq := congrArg SipLanes.v0 hblk
          have hv1_eq := congrArg SipLanes.v1 hblk
          have hv2_eq := congrArg SipLanes.v2 hblk
          have hv3_eq := congrArg SipLanes.v3 hblk
          dsimp only at hv0_eq hv1_eq hv2_eq hv3_eq
          conv => arg 3; simp only [BitVec.truncate_eq_setWidth, hv0_eq, hv1_eq, hv2_eq, hv3_eq]
          refine Reaches.mono_pre (by sep_perm)
            (step_sip_from_0e8 (R := CodeAtomLoaded sip13WriteCanonAtom pl ∗ StackBelow rb0.sp 0)
              (rb := rbE8) (lanes := s.lanes.compressBlock word)
              (k0 := s.k0) (k1 := s.k1) (newLen := s.length + BitVec.ofNat 64 inBytes.length)
              (curTail := word) (curNtail := BitVec.ofNat 64 s.ntail) (dqIn := dqIn)
              (baseOff := needed) (by omega) (by omega) hlen63 hbnd hhbnd
              ‹rbE8.x0 = _› ‹rbE8.x1 = _› ‹rbE8.x2 = _› ‹rbE8.x8 = _›
              fun rbEnd _ _ hcs_e => ?_)
          have hwrite_eq : sipWrite s inBytes =
              { s with
                lanes := compressBlocks (s.lanes.compressBlock word) inBytes needed
                  ((inBytes.length - needed) / 8)
                length := s.length + BitVec.ofNat 64 inBytes.length
                tail := packShortLE (inBytes.drop (needed + 8 * ((inBytes.length - needed) / 8)))
                  ((inBytes.length - needed) % 8)
                ntail := (inBytes.length - needed) % 8 } := by
            dsimp only [sipWrite]; simp [hnt0, needed, fill, hshort, hword]
          rw [hwrite_eq]
          exact Reaches.ret (‹rbE8.x30 = _›.trans (hx30_80.trans ‹rb24.x30 = _›))
            (CalleeSavedPreserved.trans (by constructor <;> simp [*])
              (CalleeSavedPreserved.trans hcs_80
                (CalleeSavedPreserved.trans (by constructor <;> simp [*]) hcs_e)))
            (finish_drop_code sip13WriteCanonAtom pl (by sep_perm))
        · exfalso
          exact absurd ((bv64_le_iff_nat (by omega) (by omega)).mpr (by omega))
            (of_decide_eq_false hge)

/-- Placement-generic `AbiCallOk` template for any crate-emitted `Hasher::<Sip13Rounds>::write`
    atom matching `Sip13WriteAtomOk`. -/
theorem sip13_write_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hok : Sip13WriteAtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hPtr inPtr : BitVec 64) (s : SipState13)
    (dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (sip13WriteSpec hPtr inPtr s dqIn inBytes) := by
  let pl' : LinkPlacement :=
    { pl with
      atomAddr := fun id => if id == sip13WriteCanonAtom.id then pl.atomAddr atom.id else pl.atomAddr id
      veneerAt := fun _ _ => none }
  have hbase : pl.atomAddr atom.id = pl'.atomAddr sip13WriteCanonAtom.id := by simp [pl']
  have hloaded : CodeAtomLoaded atom pl = CodeAtomLoaded sip13WriteCanonAtom pl' :=
    codeAtomLoaded_branch26_map_eq atom sip13WriteCanonAtom pl pl' id
      hok.align_eq hok.bytes_eq hbase (by rw [hok.relocs_eq]; rfl)
      (by intro r hr; rw [hok.relocs_eq] at hr; cases hr)
      (by intro r hr; rw [hok.relocs_eq] at hr; cases hr)
      hven (fun _ => rfl)
  rw [hbase]
  exact AbiCallOk.mono_ctx (hcode.trans (Entails.of_eq hloaded))
    (sip13_write_canon_ok onExit pl' hPtr inPtr s dqIn inBytes)

/-! ## 5. Machine Proofs of `RandomState::hash_one::<&str>` & `::<&String>` -/

local macro "sip_finalize " hfin:ident o0:num o1:num o2:num o3:num
    s2:ident d1:ident d2:ident hs2:ident hd1:ident hd2:ident : tactic => `(tactic| (
  generalize $hs2 :
    (let s1 := ($hfin).lanes.compressBlock ((($hfin).length <<< 56) ||| ($hfin).tail);
     { s1 with v2 := s1.v2 ^^^ 0xff#64 }) = $s2
  generalize $hd1 : sipRound $s2 = $d1
  generalize $hd2 : sipRound $d1 = $d2
  sym_steps to $o0
  rcases sip_hw_fin_r0_lanes $hs2 with ⟨hr0_v0, hr0_v1, hr0_v2, hr0_v3⟩
  conv => arg 3; simp only [hr0_v0, hr0_v1, hr0_v2, hr0_v3]
  sym_steps to $o1
  rcases sip_hw_fin_r1_lanes $hd1 with ⟨hr1_v0, hr1_v1, hr1_v2, hr1_v3⟩
  conv => arg 3; simp only [hr1_v0, hr1_v1, hr1_v2, hr1_v3]
  sym_steps to $o2
  rcases sip_hw_fin_r2_lanes $hd2 with ⟨hr2_v0, hr2_v1, hr2_v2, hr2_v3⟩
  conv => arg 3; simp only [hr2_v0, hr2_v1, hr2_v2, hr2_v3]
  sym_steps to $o3))

local macro "sip_hash_one_finish " hwrite:ident oWrite:num o0:num o1:num o2:num o3:num
    rb0:ident hsp_bound:ident k0:ident k1:ident inPtr:ident dqIn:ident inBytes:ident : tactic => `(tactic| (
  have hsp96 : (($rb0).sp - 96#64).toNat + 96 ≤ 2 ^ 64 := sp_sub_bnd $hsp_bound
  sep_apply (pack_sipHasher13_init (($rb0).sp - 96#64) $k0 $k1 (by omega))
  generalize hh0 : SipState13.init $k0 $k1 = h0
  sym_call ($hwrite (($rb0).sp - 96#64) $inPtr h0 $dqIn $inBytes)
  sym_open_inv; generalize hh1 : sipWrite h0 $inBytes = h1
  sym_steps to $oWrite
  have h76_bnd : ((($rb0).sp - 96#64) + 76#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  conv => arg 3; simp only [
    show ((($rb0).sp - 96#64) + 80#64) - 4#64 = (($rb0).sp - 96#64) + 76#64 by bv_omega,
    show [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 255#64))] = [0xff#8] by decide]
  sym_call ($hwrite (($rb0).sp - 96#64) ((($rb0).sp - 96#64) + 76#64) h1 .full [0xff#8])
  generalize hhfin : sipWrite h1 [0xff#8] = hfin
  sym_open_inv SipHasher13Own
  sip_finalize hfin $o0 $o1 $o2 $o3 s2 d1 d2 hs2 hd1 hd2
  stack_frame join (($rb0).sp - 96#64); sym_stack_free
  sym_pack_post
  · rw [sip_hw_fin_r3_xor_eq d2, ← hd2, ← hd1, ← hs2, ← hhfin, ← hh1, ← hh0]; rfl))

private theorem hash_one_str_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded hashOneStrCanonAtom pl)
    (hven1 : pl.veneerAt hashOneStrCanonAtom.id 0x78 = none)
    (hven2 : pl.veneerAt hashOneStrCanonAtom.id 0x90 = none)
    (hwrite : ∀ (hPtr inPtr : BitVec 64) (s : SipState13) (dqIn : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr sip13WriteCanonAtom.id) ctx (sip13WriteSpec hPtr inPtr s dqIn bs))
    (stPtr inPtr k0 k1 : BitVec 64) (dqSt dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hashOneStrCanonAtom.id) ctx
      (hashOneStrSpec stPtr inPtr k0 k1 dqSt dqIn inBytes) := by
  sym_open_inv as ⟨hst_bnd, hlen63, hin_bnd, hx0, hx1, hx2⟩
  sym_stack_alloc 96
  stack_frame split (rb0.sp - 96#64) [16, 16, 16, 8, 16, 4, 1, 3, 16]
  norm_regs; conv => arg 3; simp only [hx0, hx1, hx2]
  sym_steps to 0x078
  sip_hash_one_finish hwrite 0x090 0x0d8 0x100 0x128 0x154
    rb0 hsp_bound k0 k1 inPtr dqIn inBytes

private theorem hash_one_string_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded hashOneStringCanonAtom pl)
    (hven1 : pl.veneerAt hashOneStringCanonAtom.id 0x80 = none)
    (hven2 : pl.veneerAt hashOneStringCanonAtom.id 0x98 = none)
    (hwrite : ∀ (hPtr inPtr : BitVec 64) (s : SipState13) (dqIn : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr sip13WriteCanonAtom.id) ctx (sip13WriteSpec hPtr inPtr s dqIn bs))
    (stPtr strPtr inPtr k0 k1 : BitVec 64) (dqSt dqHdr dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hashOneStringCanonAtom.id) ctx
      (hashOneStringSpec stPtr strPtr inPtr k0 k1 dqSt dqHdr dqIn inBytes) := by
  sym_open_inv as ⟨hst_bnd, hstr_bnd, hlen63, hin_bnd, hx0, hx1⟩
  sym_stack_alloc 96
  stack_frame split (rb0.sp - 96#64) [16, 16, 16, 8, 16, 4, 1, 3, 16]
  norm_regs; conv => arg 3; simp only [hx0, hx1]
  sym_steps to 0x080
  sip_hash_one_finish hwrite 0x098 0x0e0 0x108 0x130 0x15c
    rb0 hsp_bound k0 k1 inPtr dqIn inBytes

/-- General template theorem for `RandomState::hash_one::<&str>` given any verified `Sip13Rounds::write`
    callee contract at `pl.resolveTarget writeTarget 0`. -/
theorem hash_one_str_of_write_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeTarget : TargetRef) (hashAtom : CodeAtom)
    (hok : HashOneStrAtomOk writeTarget hashAtom)
    (hven : ∀ off, pl.veneerAt hashAtom.id off = none)
    (hnonweak : pl.isUndefWeakTarget writeTarget = false)
    (hcode : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hwrite : ∀ (hPtr inPtr : BitVec 64) (s : SipState13) (dqIn : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.resolveTarget writeTarget 0) ctx (sip13WriteSpec hPtr inPtr s dqIn bs))
    (stPtr inPtr k0 k1 : BitVec 64) (dqSt dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hashAtom.id) ctx
      (hashOneStrSpec stPtr inPtr k0 k1 dqSt dqIn inBytes) := by
  let pl' : LinkPlacement :=
    { pl with
      atomAddr := fun id =>
        if id == hashOneStrCanonAtom.id then pl.atomAddr hashAtom.id
        else if id == sip13WriteCanonAtom.id then pl.resolveTarget writeTarget 0
        else pl.atomAddr id
      veneerAt := fun _ _ => none }
  have hbase : pl.atomAddr hashAtom.id = pl'.atomAddr hashOneStrCanonAtom.id := by simp [pl']
  have hwrite_addr : pl'.atomAddr sip13WriteCanonAtom.id = pl.resolveTarget writeTarget 0 := by
    simp [pl', show sip13WriteCanonAtom.id ≠ hashOneStrCanonAtom.id by decide]
  let f : RelocSite → RelocSite := fun r =>
    { r with target := .atom sip13WriteCanonAtom.id 0 }
  have hloaded : CodeAtomLoaded hashAtom pl = CodeAtomLoaded hashOneStrCanonAtom pl' :=
    codeAtomLoaded_branch26_map_eq hashAtom hashOneStrCanonAtom pl pl' f
      hok.align_eq hok.bytes_eq hbase (by rw [hok.relocs_eq]; rfl)
      (by
        intro r hr; rw [hok.relocs_eq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact Or.inl rfl)
      (by
        intro r hr; rw [hok.relocs_eq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          exact ⟨rfl, rfl, by simp [f, LinkPlacement.resolveTarget, hwrite_addr],
            by change pl.isUndefWeakTarget writeTarget = false; exact hnonweak⟩)
      hven (fun _ => rfl)
  rw [hbase]
  exact hash_one_str_canon_ok (pl := pl') (hcode.trans (Entails.of_eq hloaded))
    rfl rfl (by simpa [hwrite_addr] using hwrite) stPtr inPtr k0 k1 dqSt dqIn inBytes

/-- Ready-to-use template theorem for `RandomState::hash_one::<&str>` paired with a crate-emitted
    `Sip13Rounds::write` atom. -/
theorem hash_one_str_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeAtom hashAtom : CodeAtom)
    (hwok : Sip13WriteAtomOk writeAtom)
    (hhok : HashOneStrAtomOk (.atom writeAtom.id 0) hashAtom)
    (hven_write : ∀ off, pl.veneerAt writeAtom.id off = none)
    (hven_hash : ∀ off, pl.veneerAt hashAtom.id off = none)
    (hcode_write : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcode_hash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (stPtr inPtr k0 k1 : BitVec 64) (dqSt dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hashAtom.id) ctx
      (hashOneStrSpec stPtr inPtr k0 k1 dqSt dqIn inBytes) :=
  hash_one_str_of_write_atom_ok (.atom writeAtom.id 0) hashAtom hhok hven_hash rfl hcode_hash
    (fun hPtr inPtr s dqIn bs => by
      simpa [LinkPlacement.resolveTarget] using
        sip13_write_atom_ok writeAtom hwok hven_write hcode_write hPtr inPtr s dqIn bs)
    stPtr inPtr k0 k1 dqSt dqIn inBytes

/-- General template theorem for `RandomState::hash_one::<&String>` given any verified
    `Sip13Rounds::write` callee contract at `pl.resolveTarget writeTarget 0`. -/
theorem hash_one_string_of_write_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeTarget : TargetRef) (hashAtom : CodeAtom)
    (hok : HashOneStringAtomOk writeTarget hashAtom)
    (hven : ∀ off, pl.veneerAt hashAtom.id off = none)
    (hnonweak : pl.isUndefWeakTarget writeTarget = false)
    (hcode : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hwrite : ∀ (hPtr inPtr : BitVec 64) (s : SipState13) (dqIn : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.resolveTarget writeTarget 0) ctx (sip13WriteSpec hPtr inPtr s dqIn bs))
    (stPtr strPtr inPtr k0 k1 : BitVec 64) (dqSt dqHdr dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hashAtom.id) ctx
      (hashOneStringSpec stPtr strPtr inPtr k0 k1 dqSt dqHdr dqIn inBytes) := by
  let pl' : LinkPlacement :=
    { pl with
      atomAddr := fun id =>
        if id == hashOneStringCanonAtom.id then pl.atomAddr hashAtom.id
        else if id == sip13WriteCanonAtom.id then pl.resolveTarget writeTarget 0
        else pl.atomAddr id
      veneerAt := fun _ _ => none }
  have hbase : pl.atomAddr hashAtom.id = pl'.atomAddr hashOneStringCanonAtom.id := by simp [pl']
  have hwrite_addr : pl'.atomAddr sip13WriteCanonAtom.id = pl.resolveTarget writeTarget 0 := by
    simp [pl', show sip13WriteCanonAtom.id ≠ hashOneStringCanonAtom.id by decide]
  let f : RelocSite → RelocSite := fun r =>
    { r with target := .atom sip13WriteCanonAtom.id 0 }
  have hloaded : CodeAtomLoaded hashAtom pl = CodeAtomLoaded hashOneStringCanonAtom pl' :=
    codeAtomLoaded_branch26_map_eq hashAtom hashOneStringCanonAtom pl pl' f
      hok.align_eq hok.bytes_eq hbase (by rw [hok.relocs_eq]; rfl)
      (by
        intro r hr; rw [hok.relocs_eq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact Or.inl rfl)
      (by
        intro r hr; rw [hok.relocs_eq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          exact ⟨rfl, rfl, by simp [f, LinkPlacement.resolveTarget, hwrite_addr],
            by change pl.isUndefWeakTarget writeTarget = false; exact hnonweak⟩)
      hven (fun _ => rfl)
  rw [hbase]
  exact hash_one_string_canon_ok (pl := pl') (hcode.trans (Entails.of_eq hloaded))
    rfl rfl (by simpa [hwrite_addr] using hwrite) stPtr strPtr inPtr k0 k1 dqSt dqHdr dqIn inBytes

/-- Ready-to-use template theorem for `RandomState::hash_one::<&String>` paired with a crate-emitted
    `Sip13Rounds::write` atom. -/
theorem hash_one_string_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeAtom hashAtom : CodeAtom)
    (hwok : Sip13WriteAtomOk writeAtom)
    (hhok : HashOneStringAtomOk (.atom writeAtom.id 0) hashAtom)
    (hven_write : ∀ off, pl.veneerAt writeAtom.id off = none)
    (hven_hash : ∀ off, pl.veneerAt hashAtom.id off = none)
    (hcode_write : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcode_hash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (stPtr strPtr inPtr k0 k1 : BitVec 64) (dqSt dqHdr dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hashAtom.id) ctx
      (hashOneStringSpec stPtr strPtr inPtr k0 k1 dqSt dqHdr dqIn inBytes) :=
  hash_one_string_of_write_atom_ok (.atom writeAtom.id 0) hashAtom hhok hven_hash rfl hcode_hash
    (fun hPtr inPtr s dqIn bs => by
      simpa [LinkPlacement.resolveTarget] using
        sip13_write_atom_ok writeAtom hwok hven_write hcode_write hPtr inPtr s dqIn bs)
    stPtr strPtr inPtr k0 k1 dqSt dqHdr dqIn inBytes

end VerifiedLibraries.RustStd.Collections
