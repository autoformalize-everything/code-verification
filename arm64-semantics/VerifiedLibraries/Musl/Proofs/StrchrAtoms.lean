/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types

/-!
# Canonical Atoms for Musl 1.2.5 `strchr` & `__strchrnul` (`VerifiedLibraries.Musl.Proofs.StrchrAtoms`)

Stock `aarch64-linux-musl` 1.2.5 `libc.a` machine-code templates parameterized by arbitrary
`id : AtomId`:
- `strchrCanonAtom` / `strchrAtomOf` (`11` insns, `44` B, `1` reloc `CALL26 __strchrnul`)
- `strchrnulCanonAtom` / `strchrnulAtomOf` (`42` insns, `168` B, `1` reloc `CALL26 strlen`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open AtomSep.ObjLink

public section

/-- Canonical template `CodeAtom` for musl 1.2.5 `strchr` (`44` B, `11` insns, `1` reloc
    `CALL26 __strchrnul`). -/
@[expose] def strchrCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strchr", 0⟩
  debugName := ".text.strchr"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf3#8, 0x03#8, 0x01#8, 0x2a#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x01#8, 0x00#8, 0x40#8, 0x39#8, 0x3f#8, 0x00#8, 0x33#8, 0x6b#8, 0x00#8, 0x00#8, 0x9f#8, 0x9a#8,
    0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := [
    { offset := 16, kind := .call26, target := .sym "__strchrnul" false, addend := 0 }
  ]
}

/-- Canonical machine-code bytes for musl 1.2.5 `strchr` (`44` B, `11` insns). -/
@[expose] def strchrBytes : List (BitVec 8) := strchrCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for musl 1.2.5 `strchr`. -/
@[expose] def strchrAtomOf (id : AtomId) : CodeAtom := { strchrCanonAtom with id := id }

/-- Canonical template `CodeAtom` for musl 1.2.5 `__strchrnul` / `strchrnul` (`168` B, `42` insns,
    `1` reloc `CALL26 strlen`). -/
@[expose] def strchrnulCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strchrnul", 0⟩
  debugName := ".text.__strchrnul"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0x21#8, 0x1c#8, 0x00#8, 0x72#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xa1#8, 0x00#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x73#8, 0x02#8, 0x00#8, 0x8b#8,
    0x08#8, 0x00#8, 0x00#8, 0x14#8, 0x73#8, 0x06#8, 0x00#8, 0x91#8, 0x7f#8, 0x0a#8, 0x40#8, 0xf2#8, 0x20#8, 0x01#8, 0x00#8, 0x54#8,
    0x60#8, 0x02#8, 0x40#8, 0x39#8, 0x1f#8, 0x00#8, 0x01#8, 0x6b#8, 0x40#8, 0x00#8, 0x00#8, 0x34#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x26#8, 0x7c#8, 0x40#8, 0x93#8, 0xe0#8, 0xc3#8, 0x00#8, 0xb2#8, 0xe3#8, 0xdb#8, 0x07#8, 0xb2#8, 0xe3#8, 0xdf#8, 0x9f#8, 0xf2#8,
    0xc6#8, 0x7c#8, 0x00#8, 0x9b#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x02#8, 0x00#8, 0x06#8, 0xca#8, 0x05#8, 0x00#8, 0x03#8, 0x8b#8,
    0x44#8, 0x00#8, 0x03#8, 0x8b#8, 0xa0#8, 0x00#8, 0x20#8, 0x8a#8, 0x82#8, 0x00#8, 0x22#8, 0x8a#8, 0x00#8, 0x00#8, 0x02#8, 0xaa#8,
    0x1f#8, 0xc0#8, 0x01#8, 0xf2#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8, 0x73#8, 0x22#8, 0x00#8, 0x91#8, 0xf6#8, 0xff#8, 0xff#8, 0x17#8,
    0x73#8, 0x06#8, 0x00#8, 0x91#8, 0x60#8, 0x02#8, 0x40#8, 0x39#8, 0x1f#8, 0x00#8, 0x01#8, 0x6b#8, 0x20#8, 0xfd#8, 0xff#8, 0x34#8,
    0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xe7#8, 0xff#8, 0xff#8, 0x17#8
  ]
  relocs := [
    { offset := 24, kind := .call26, target := .sym "strlen" false, addend := 0 }
  ]
}

/-- Canonical machine-code bytes for musl 1.2.5 `__strchrnul` (`168` B, `42` insns). -/
@[expose] def strchrnulBytes : List (BitVec 8) := strchrnulCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for musl 1.2.5 `__strchrnul`. -/
@[expose] def strchrnulAtomOf (id : AtomId) : CodeAtom := { strchrnulCanonAtom with id := id }

end

end VerifiedLibraries.Musl
