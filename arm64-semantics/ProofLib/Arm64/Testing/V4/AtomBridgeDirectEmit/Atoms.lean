/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types

/-!
# Synthetic AArch64 `CodeAtom` Fixtures for Direct `tools/vdec` `Arm64AtomBridge` E2E Tests

Provides two relocatable AArch64 `CodeAtom`s consumed directly by `arm64-decompile --v4-atom-bridge`:
1. `bridgeDemoAtom`: 4-block atom with a 32-byte stack frame (`sub sp, sp, #32`, `stp x29, x30`),
   16-byte local alloca (`[sp]`), `ADRP+ADD` symbol reference (`kData`), and `.call26` (`helper`).
2. `tailWrapAtom`: 3-block atom with `ADRP+ADD` (`roData + 4`), `.jump26` tail call (`tailTarget`),
   and a cold `brk #0` block (`0x14`) elided via `--v4-dead-offset 0x14`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

open AtomSep.ObjLink

@[expose] def helperAtomId : AtomId := ⟨"ab_e2e", 0⟩
@[expose] def roDataAtomId : AtomId := ⟨"ab_e2e", 1⟩
@[expose] def tailTargetAtomId : AtomId := ⟨"ab_e2e", 2⟩
@[expose] def bridgeDemoAtomId : AtomId := ⟨"ab_e2e", 3⟩
@[expose] def tailWrapAtomId : AtomId := ⟨"ab_e2e", 4⟩

/-- 4-block AArch64 atom with local stack alloca, `stp/ldp x29, x30`, `ADRP+ADD`, and `bl helper`:
    - `0x00`: `sub sp, sp, #32`         (`0xd100_83ff`)
    - `0x04`: `stp x29, x30, [sp, #16]` (`0xa901_7bfd`)
    - `0x08`: `str x0, [sp]`            (`0xf900_03e0`)
    - `0x0c`: `cbz x0, +20 (-> 0x20)`   (`0xb400_00a0`)
    - `0x10`: `adrp x1, kData`          (`0x9000_0001`)
    - `0x14`: `add x1, x1, :lo12:kData` (`0x9100_0021`)
    - `0x18`: `bl helper`               (`0x9400_0000`)
    - `0x1c`: `b +8 (-> 0x24)`          (`0x1400_0002`)
    - `0x20`: `ldr x0, [sp]`            (`0xf940_03e0`)
    - `0x24`: `ldp x29, x30, [sp, #16]` (`0xa941_7bfd`)
    - `0x28`: `add sp, sp, #32`         (`0x9100_83ff`)
    - `0x2c`: `ret`                     (`0xd65f_03c0`) -/
@[expose] def bridgeDemoAtom : CodeAtom := {
  id := bridgeDemoAtomId,
  align := 4,
  bytes := [0xff#8, 0x83#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xa0#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0x03#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0x83#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8],
  relocs := [
    { offset := 0x10, kind := .adrpHi21, target := .sym "kData" false, addend := 0 },
    { offset := 0x14, kind := .addLo12, target := .sym "kData" false, addend := 0 },
    { offset := 0x18, kind := .call26, target := .atom helperAtomId 0, addend := 0 }
  ]
}

/-- 3-block AArch64 atom with `ADRP+ADD` (+4 addend), `.jump26` tail call, and dead `brk #0`:
    - `0x00`: `cbz x0, +20 (-> 0x14)`        (`0xb400_00a0`)
    - `0x04`: `adrp x1, roData+4`            (`0x9000_0001`)
    - `0x08`: `add x1, x1, :lo12:(roData+4)` (`0x9100_0021`)
    - `0x0c`: `add x0, x0, x2`               (`0x8b02_0000`)
    - `0x10`: `b tailTarget`                 (`0x1400_0000`)
    - `0x14`: `brk #0` (cold dead block)     (`0xd420_0000`) -/
@[expose] def tailWrapAtom : CodeAtom := {
  id := tailWrapAtomId,
  align := 4,
  bytes := [0xa0#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x02#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0x00#8, 0x00#8, 0x20#8, 0xd4#8],
  relocs := [
    { offset := 0x04, kind := .adrpHi21, target := .atom roDataAtomId 0, addend := 4 },
    { offset := 0x08, kind := .addLo12, target := .atom roDataAtomId 0, addend := 4 },
    { offset := 0x10, kind := .jump26, target := .atom tailTargetAtomId 0, addend := 0 }
  ]
}

end ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms
