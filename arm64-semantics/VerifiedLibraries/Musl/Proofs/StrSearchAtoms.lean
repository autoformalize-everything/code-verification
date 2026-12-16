/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types

/-!
# Canonical Atoms for `strrchr` & `strstr` (`VerifiedLibraries.Musl.Proofs.StrSearchAtoms`)

Stock Zig 0.17.1 / musl 1.2.5 (`libzigc.a`) AArch64 machine-code templates:
- `strrchrCanonAtom` / `strrchrAtomOf` (`19` insns, `76` B, `0` relocs)
- `strstrCanonAtom` / `strstrAtomOf` (`28` insns, `112` B, `1` reloc `CALL26 .atom memFindCanonId 0`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open AtomSep.ObjLink

public section

/-- Canonical template `CodeAtom` for stock Zig/musl `strrchr` (`76` B, `19` insns, `0` relocs). -/
@[expose] def strrchrCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strrchr", 0⟩
  debugName := ".text.c.string.strrchr"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x68#8, 0x68#8, 0x38#8,
    0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xc9#8, 0xff#8, 0xff#8, 0x35#8, 0x2a#8, 0x1c#8, 0x00#8, 0x12#8, 0x0b#8, 0x04#8, 0x00#8, 0xd1#8,
    0xe9#8, 0x03#8, 0x08#8, 0xaa#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0x68#8, 0x69#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x0a#8, 0x6b#8,
    0x28#8, 0x05#8, 0x00#8, 0xd1#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8, 0x08#8, 0x00#8, 0x08#8, 0x8b#8, 0x3f#8, 0x01#8, 0x00#8, 0xf1#8,
    0xe0#8, 0x03#8, 0x88#8, 0x9a#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `strrchr` (`76` B, `19` insns, `0` relocs). -/
@[expose] def strrchrBytes : List (BitVec 8) := strrchrCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `strrchr`. -/
@[expose] def strrchrAtomOf (id : AtomId) : CodeAtom := { strrchrCanonAtom with id := id }

/-- Canonical `AtomId` placeholder for Zig `libzigc.a`'s local `mem.find` callee
    (`.text.mem.find__func_53`). Caller placements remap `memFindCanonId` to their own extracted
    `mem.find` `AtomId` via `remapAtomPlacement` / `matchesCodeAtomTemplate`. -/
@[expose] def memFindCanonId : AtomId := ⟨"musl_tpl_mem_find", 0⟩

/-- Canonical template `CodeAtom` for stock Zig/musl `strstr` (`112` B, `28` insns, `1` reloc
    `CALL26 .atom memFindCanonId 0`). -/
@[expose] def strstrCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strstr", 0⟩
  debugName := ".text.c.string.strstr"
  align := 4
  bytes := [
    0xff#8, 0xc3#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xf3#8, 0x13#8, 0x00#8, 0xf9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8,
    0xe3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x68#8, 0x6a#8, 0x69#8, 0x38#8,
    0x29#8, 0x05#8, 0x00#8, 0x91#8, 0xc8#8, 0xff#8, 0xff#8, 0x35#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x22#8, 0x05#8, 0x00#8, 0xd1#8,
    0x69#8, 0x68#8, 0x68#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xc9#8, 0xff#8, 0xff#8, 0x35#8, 0x04#8, 0x05#8, 0x00#8, 0xd1#8,
    0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x23#8, 0x40#8, 0x39#8,
    0xe9#8, 0x03#8, 0x40#8, 0xf9#8, 0x69#8, 0x02#8, 0x09#8, 0x8b#8, 0x1f#8, 0x01#8, 0x00#8, 0x72#8, 0x20#8, 0x11#8, 0x9f#8, 0x9a#8,
    0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xf3#8, 0x13#8, 0x40#8, 0xf9#8, 0xff#8, 0xc3#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := [
    { offset := 72, kind := .call26, target := .atom memFindCanonId 0, addend := 0 }
  ]
}

/-- Canonical machine-code bytes for stock Zig/musl `strstr` (`112` B, `28` insns). -/
@[expose] def strstrBytes : List (BitVec 8) := strstrCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `strstr` calling `findId`. -/
@[expose] def strstrAtomOf (id findId : AtomId) : CodeAtom := {
  strstrCanonAtom with
  id := id
  relocs := [{ offset := 72, kind := .call26, target := .atom findId 0, addend := 0 }]
}

end

end VerifiedLibraries.Musl
