/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types

/-!
# Canonical Zero-Relocation Atoms for `strcpy` & `strncpy` (`VerifiedLibraries.Musl.Proofs.StrCopyAtoms`)

Stock Zig 0.17.1 / musl 1.2.5 (`libzigc.a`) AArch64 machine-code templates (`0` relocations each)
parameterized by arbitrary `id : AtomId`:
- `strcpyCanonAtom` / `strcpyAtomOf` (`15` insns, `60` B, `0` relocs)
- `strncpyCanonAtom` / `strncpyAtomOf` (`34` insns, `136` B, `0` relocs)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open AtomSep.ObjLink

public section

/-- Canonical template `CodeAtom` for stock Zig/musl `strcpy` (`60` B, `15` insns, `0` relocs). -/
@[expose] def strcpyCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strcpy", 0⟩
  debugName := ".text.c.string.strcpy"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x29#8, 0x68#8, 0x68#8, 0x38#8,
    0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xc9#8, 0xff#8, 0xff#8, 0x35#8, 0xe8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x2a#8, 0x68#8, 0x69#8, 0x38#8, 0x0a#8, 0x68#8, 0x29#8, 0x38#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x83#8, 0xff#8, 0xff#8, 0x54#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `strcpy` (`60` B, `15` insns, `0` relocs). -/
@[expose] def strcpyBytes : List (BitVec 8) := strcpyCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `strcpy`. -/
@[expose] def strcpyAtomOf (id : AtomId) : CodeAtom := { strcpyCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Zig/musl `strncpy` (`136` B, `34` insns, `0` relocs). -/
@[expose] def strncpyCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strncpy", 0⟩
  debugName := ".text.c.string.strncpy"
  align := 4
  bytes := [
    0xa2#8, 0x01#8, 0x00#8, 0xb4#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x29#8, 0x68#8, 0x68#8, 0x38#8, 0x69#8, 0x01#8, 0x00#8, 0x34#8,
    0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x5f#8, 0x00#8, 0x08#8, 0xeb#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x29#8, 0x68#8, 0x68#8, 0x38#8, 0x09#8, 0x68#8, 0x28#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x02#8, 0xeb#8,
    0x83#8, 0xff#8, 0xff#8, 0x54#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x5f#8, 0x00#8, 0x08#8, 0xeb#8, 0x49#8, 0x30#8, 0x88#8, 0x9a#8,
    0xe9#8, 0x00#8, 0x00#8, 0xb4#8, 0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0x2b#8, 0x68#8, 0x6a#8, 0x38#8, 0x0b#8, 0x68#8, 0x2a#8, 0x38#8,
    0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x83#8, 0xff#8, 0xff#8, 0x54#8, 0x4a#8, 0x00#8, 0x08#8, 0xeb#8,
    0xa9#8, 0xfe#8, 0xff#8, 0x54#8, 0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x00#8, 0x09#8, 0x8b#8,
    0xe9#8, 0x33#8, 0x8a#8, 0x9a#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x1f#8, 0x15#8, 0x00#8, 0x38#8, 0xc1#8, 0xff#8, 0xff#8, 0x54#8,
    0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `strncpy` (`136` B, `34` insns, `0` relocs). -/
@[expose] def strncpyBytes : List (BitVec 8) := strncpyCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `strncpy`. -/
@[expose] def strncpyAtomOf (id : AtomId) : CodeAtom := { strncpyCanonAtom with id := id }

end

end VerifiedLibraries.Musl
