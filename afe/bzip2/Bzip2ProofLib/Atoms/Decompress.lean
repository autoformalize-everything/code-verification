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
# `projects/bzip2/prooflib/objects` (decompress.o) — AtomSep.ObjLink Atoms

- **Crate directory**: `projects/bzip2/prooflib/objects` (build.sh sha256:805fa0fdfd109365, ../../upstream/decompress.c sha256:31a89f8bf408ef0e)
- **Object `decompress.o` (prebuilt)**: prebuilt `build/decompress.o` (19600 bytes, sha256 6bc56ff5251be9df3fca3521385e5cba883134b92ae76c46a47e692270b2edf6); 4 sections (`.text`, `.text.BZ2_decompress`, `.text.makeMaps_d`, `.rodata.str1.1`), 17 symbols, 21 relocations
- **Externs**: 6 functions, 2 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/elf2lean/src/{trusted_common,trusted_extractor}` sha256 900107d5534300598b2a9a22d44cc7da91073e9fbc87577aa43c31f1b79701e2
- **Translation config**: `projects/bzip2/prooflib/objects/decompress.toml` sha256 d4d8ea3fc1c9374ee576412bc4b8cc71fb3817f52f50c51e70ce8780368f8a96
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Bzip2ProofLib.Atoms.Decompress

@[expose] def bZ2_decompressAtomId : AtomSep.ObjLink.AtomId := ⟨"decompress", 1⟩
@[expose] def makeMaps_dAtomId : AtomSep.ObjLink.AtomId := ⟨"decompress", 2⟩
@[expose] def str1_1_off0AtomId : AtomSep.ObjLink.AtomId := ⟨"decompress", 4⟩
@[expose] def str1_1_off14AtomId : AtomSep.ObjLink.AtomId := ⟨"decompress", 5⟩

@[expose] def bZ2_decompressAtom : AtomSep.ObjLink.CodeAtom :=
  { id := bZ2_decompressAtomId
    debugName := ".text.BZ2_decompress"
    align := 4
    bytes := include_bytes% "Decompress.bin" 0 17656
    relocs := [
      { offset := 0xb3c, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0xb44, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0x2330, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x2338, kind := .adrpHi21, target := .atom str1_1_off0AtomId 0, addend := 0 },
      { offset := 0x233c, kind := .addLo12, target := .atom str1_1_off0AtomId 0, addend := 0 },
      { offset := 0x2340, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x237c, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x2c4c, kind := .call26, target := .sym "BZ2_hbCreateDecodeTables" false, addend := 0 },
      { offset := 0x2d10, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x314c, kind := .call26, target := .atom makeMaps_dAtomId 0, addend := 0 },
      { offset := 0x40b0, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 },
      { offset := 0x40fc, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 },
      { offset := 0x4100, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 },
      { offset := 0x4304, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 },
      { offset := 0x43dc, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 },
      { offset := 0x43e8, kind := .ldst32Lo12, target := .sym "BZ2_rNums" false, addend := 0 },
      { offset := 0x4498, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x44a4, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x44a8, kind := .adrpHi21, target := .atom str1_1_off14AtomId 0, addend := 0 },
      { offset := 0x44ac, kind := .addLo12, target := .atom str1_1_off14AtomId 0, addend := 0 },
      { offset := 0x44d0, kind := .call26, target := .sym "fwrite" false, addend := 0 }
    ]  }

@[expose] def makeMaps_dAtom : AtomSep.ObjLink.CodeAtom :=
  { id := makeMaps_dAtomId
    debugName := ".text.makeMaps_d"
    align := 4
    bytes := [0xe9#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0a#8, 0xf0#8, 0x31#8, 0x91#8, 0x0b#8, 0x30#8, 0x36#8, 0x91#8,
      0x1f#8, 0x78#8, 0x0c#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x04#8, 0xf1#8,
      0x00#8, 0x01#8, 0x00#8, 0x54#8, 0x4c#8, 0x69#8, 0x68#8, 0x38#8, 0x8c#8, 0xff#8, 0xff#8, 0x34#8, 0x68#8, 0xc9#8, 0x29#8, 0x38#8,
      0x09#8, 0x78#8, 0x4c#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x11#8, 0x09#8, 0x78#8, 0x0c#8, 0xb9#8, 0xf7#8, 0xff#8, 0xff#8, 0x17#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def str1_1_off0Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off0AtomId
    debugName := ".rodata.str1.1.off0"
    kind := .rodata
    align := 1
    size := 20
    bytes := [0x0a#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x5b#8, 0x25#8, 0x64#8, 0x3a#8, 0x20#8, 0x68#8, 0x75#8, 0x66#8, 0x66#8, 0x2b#8, 0x6d#8,
      0x74#8, 0x66#8, 0x20#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off14Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off14AtomId
    debugName := ".rodata.str1.1.off14"
    kind := .rodata
    align := 1
    size := 7
    bytes := [0x72#8, 0x74#8, 0x2b#8, 0x72#8, 0x6c#8, 0x64#8, 0x00#8]
    relocs := []  }

@[expose] def bZ2_decompressExport : AtomSep.ObjLink.ExportDef :=
  { name := "BZ2_decompress", atom := bZ2_decompressAtomId, offset := 0, weak := false }

end Bzip2ProofLib.Atoms.Decompress
end
