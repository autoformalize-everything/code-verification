/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types

/-!
# Canonical Zero-Relocation Atoms for `bcmp`, `memcmp`, `strlen`, `strnlen`, & `memchr`

Stock Zig/musl AArch64 machine-code templates (`0` relocations each) parameterized by arbitrary
`id : AtomId`:
- `bcmpAtomOf` (`17` insns, `68` B)
- `memcmpAtomOf` (`15` insns, `60` B)
- `strlenAtomOf` (`9` insns, `36` B)
- `strnlenAtomOf` (`16` insns, `64` B)
- `memchrAtomOf` (`15` insns, `60` B)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open AtomSep.ObjLink

public section

/-- Canonical template `CodeAtom` for stock Zig/musl `bcmp` (`68` B, `17` insns, `0` relocs). -/
@[expose] def bcmpCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_bcmp", 0⟩
  debugName := ".text.compiler_rt.bcmp"
  align := 4
  bytes := [
    0x82#8, 0x01#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x14#8, 0x40#8, 0x38#8,
    0x29#8, 0x14#8, 0x40#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x01#8, 0x01#8, 0x00#8, 0x54#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
    0x61#8, 0xff#8, 0xff#8, 0x54#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `bcmp` (`68` B, `17` insns, `0` relocs). -/
@[expose] def bcmpBytes : List (BitVec 8) := bcmpCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `bcmp`. -/
@[expose] def bcmpAtomOf (id : AtomId) : CodeAtom := { bcmpCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Zig/musl `memcmp` (`60` B, `15` insns, `0` relocs). -/
@[expose] def memcmpCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_memcmp", 0⟩
  debugName := ".text.compiler_rt.memcmp"
  align := 4
  bytes := [
    0xa2#8, 0x01#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x14#8, 0x40#8, 0x38#8,
    0x29#8, 0x14#8, 0x40#8, 0x38#8, 0x08#8, 0x01#8, 0x09#8, 0x6b#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
    0x61#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xe0#8, 0x03#8, 0x08#8, 0x2a#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `memcmp` (`60` B, `15` insns, `0` relocs). -/
@[expose] def memcmpBytes : List (BitVec 8) := memcmpCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `memcmp`. -/
@[expose] def memcmpAtomOf (id : AtomId) : CodeAtom := { memcmpCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Zig/musl `strlen` (`36` B, `9` insns, `0` relocs). -/
@[expose] def strlenCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strlen", 0⟩
  debugName := ".text.compiler_rt.strlen"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x68#8, 0x68#8, 0x38#8,
    0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xc9#8, 0xff#8, 0xff#8, 0x35#8, 0x00#8, 0x05#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `strlen` (`36` B, `9` insns, `0` relocs). -/
@[expose] def strlenBytes : List (BitVec 8) := strlenCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `strlen`. -/
@[expose] def strlenAtomOf (id : AtomId) : CodeAtom := { strlenCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Zig/musl `strnlen` (`64` B, `16` insns, `0` relocs). -/
@[expose] def strnlenCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_strnlen", 0⟩
  debugName := ".text.c.string.strnlen"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x61#8, 0x01#8, 0x00#8, 0xb4#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8,
    0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x69#8, 0x60#8, 0x38#8, 0x09#8, 0x01#8, 0x00#8, 0x34#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x3f#8, 0x00#8, 0x00#8, 0xeb#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `strnlen` (`64` B, `16` insns, `0` relocs). -/
@[expose] def strnlenBytes : List (BitVec 8) := strnlenCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `strnlen`. -/
@[expose] def strnlenAtomOf (id : AtomId) : CodeAtom := { strnlenCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Zig/musl `memchr` (`60` B, `15` insns, `0` relocs). -/
@[expose] def memchrCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_memchr", 0⟩
  debugName := ".text.c.string.memchr"
  align := 4
  bytes := [
    0xa2#8, 0x01#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x28#8, 0x1c#8, 0x00#8, 0x12#8,
    0x09#8, 0x00#8, 0x40#8, 0x39#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0xa0#8, 0x00#8, 0x00#8, 0x54#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig/musl `memchr` (`60` B, `15` insns, `0` relocs). -/
@[expose] def memchrBytes : List (BitVec 8) := memchrCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `memchr`. -/
@[expose] def memchrAtomOf (id : AtomId) : CodeAtom := { memchrCanonAtom with id := id }

end

end VerifiedLibraries.Musl
