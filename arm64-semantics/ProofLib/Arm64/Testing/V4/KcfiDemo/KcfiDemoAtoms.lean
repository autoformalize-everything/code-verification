/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import Arm64.Trusted.Surface.IncludeBytes

/-!
# Clang KCFI AArch64 Prototype Demo — AtomSep.ObjLink Atoms

- **Crate directory**: `scratch/kcfi-exp/build_demo` ()
- **Object `kcfi_demo.o` (archive)**: archive `libkcfi_demo.a` member `kcfi_demo.o`, 3296 bytes, sha256 876f8ff8c57fd3911d79dfa8e8f7d1d132ac9eae1d1a8ec7df4a6fa94fa20d5d; 8 sections (`.text`, `.text.add_op`, `.text.apply_tail`, `.text.apply_twice`, `.text.xor_direct`, `.text.dispatch`, `.text.sub_op`, `.text._start`), 31 symbols, 8 relocations
- **Externs**: 0 functions, 0 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/elf2lean/src/{trusted_common,trusted_extractor}` sha256 243b89d903f3629bc1166fce688a6ad1a86d23668532de811de48e6c330a2f12
- **Translation config**: `../../../../brain/7b07323c-ad4b-4220-874b-103b41f87c24/scratch/kcfi-exp/build_demo/translation.toml` sha256 b50f962e7bf16e648feeeb70803286ad310349c78f5109b32453e6a0e806f82c
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace ProofLib.Arm64.Testing.V4.KcfiDemo

@[expose] def kcfi_demo_text_s0AtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 0⟩
@[expose] def add_opAtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 1⟩
@[expose] def apply_tailAtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 2⟩
@[expose] def apply_twiceAtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 3⟩
@[expose] def xor_directAtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 4⟩
@[expose] def dispatchAtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 5⟩
@[expose] def sub_opAtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 6⟩
@[expose] def startAtomId : AtomSep.ObjLink.AtomId := ⟨"kcfi_demo", 7⟩

@[expose] def kcfi_demo_text_s0Atom : AtomSep.ObjLink.CodeAtom :=
  { id := kcfi_demo_text_s0AtomId
    debugName := ".text"
    align := 4
    bytes := []
    relocs := []  }

@[expose] def add_opAtom : AtomSep.ObjLink.CodeAtom :=
  { id := add_opAtomId
    debugName := ".text.add_op"
    align := 4
    bytes := [0xec#8, 0x61#8, 0xb0#8, 0x82#8, 0x20#8, 0x00#8, 0x00#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def apply_tailAtom : AtomSep.ObjLink.CodeAtom :=
  { id := apply_tailAtomId
    debugName := ".text.apply_tail"
    align := 4
    bytes := [0x13#8, 0xa6#8, 0x46#8, 0x5e#8, 0xe3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x02#8, 0xaa#8,
      0x70#8, 0xc0#8, 0x5f#8, 0xb8#8, 0x91#8, 0x3d#8, 0x8c#8, 0x72#8, 0x11#8, 0x56#8, 0xb0#8, 0x72#8, 0x1f#8, 0x02#8, 0x11#8, 0x6b#8,
      0x40#8, 0x00#8, 0x00#8, 0x54#8, 0x60#8, 0x44#8, 0x30#8, 0xd4#8, 0x60#8, 0x00#8, 0x1f#8, 0xd6#8]
    relocs := []  }

@[expose] def apply_twiceAtom : AtomSep.ObjLink.CodeAtom :=
  { id := apply_twiceAtomId
    debugName := ".text.apply_twice"
    align := 4
    bytes := include_bytes% "KcfiDemoAtoms.bin" 0 136
    relocs := [
      { offset := 0x70, kind := .call26, target := .atom xor_directAtomId 0, addend := 0 }
    ]  }

@[expose] def xor_directAtom : AtomSep.ObjLink.CodeAtom :=
  { id := xor_directAtomId
    debugName := ".text.xor_direct"
    align := 4
    bytes := [0x20#8, 0x00#8, 0x00#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def dispatchAtom : AtomSep.ObjLink.CodeAtom :=
  { id := dispatchAtomId
    debugName := ".text.dispatch"
    align := 4
    bytes := include_bytes% "KcfiDemoAtoms.bin" 136 100
    relocs := [
      { offset := 0x14, kind := .adrpHi21, target := .sym "add_op" false, addend := 0 },
      { offset := 0x18, kind := .addLo12, target := .sym "add_op" false, addend := 0 },
      { offset := 0x20, kind := .adrpHi21, target := .atom sub_opAtomId 0, addend := 4 },
      { offset := 0x24, kind := .addLo12, target := .atom sub_opAtomId 0, addend := 4 },
      { offset := 0x38, kind := .call26, target := .sym "apply_tail" false, addend := 0 },
      { offset := 0x4c, kind := .call26, target := .sym "apply_twice" false, addend := 0 }
    ]  }

@[expose] def sub_opAtom : AtomSep.ObjLink.CodeAtom :=
  { id := sub_opAtomId
    debugName := ".text.sub_op"
    align := 4
    bytes := [0xec#8, 0x61#8, 0xb0#8, 0x82#8, 0x00#8, 0x00#8, 0x01#8, 0xcb#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def startAtom : AtomSep.ObjLink.CodeAtom :=
  { id := startAtomId
    debugName := ".text._start"
    align := 4
    bytes := [0x0c#8, 0x67#8, 0x40#8, 0xa5#8, 0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8,
      0x41#8, 0x01#8, 0x80#8, 0x52#8, 0x62#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x0b#8, 0x80#8, 0x52#8,
      0x01#8, 0x00#8, 0x00#8, 0xd4#8]
    relocs := [
      { offset := 0x18, kind := .call26, target := .sym "dispatch" false, addend := 0 }
    ]  }

@[expose] def add_opExport : AtomSep.ObjLink.ExportDef :=
  { name := "add_op", atom := add_opAtomId, offset := 4, weak := false }

@[expose] def apply_tailExport : AtomSep.ObjLink.ExportDef :=
  { name := "apply_tail", atom := apply_tailAtomId, offset := 4, weak := false }

@[expose] def apply_twiceExport : AtomSep.ObjLink.ExportDef :=
  { name := "apply_twice", atom := apply_twiceAtomId, offset := 4, weak := false }

@[expose] def dispatchExport : AtomSep.ObjLink.ExportDef :=
  { name := "dispatch", atom := dispatchAtomId, offset := 4, weak := false }

@[expose] def startExport : AtomSep.ObjLink.ExportDef :=
  { name := "_start", atom := startAtomId, offset := 4, weak := false }

end ProofLib.Arm64.Testing.V4.KcfiDemo
end
