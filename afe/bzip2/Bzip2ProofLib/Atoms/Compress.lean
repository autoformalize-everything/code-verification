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
# `projects/bzip2/prooflib/objects` (compress.o) — AtomSep.ObjLink Atoms

- **Crate directory**: `projects/bzip2/prooflib/objects` (build.sh sha256:805fa0fdfd109365, ../../upstream/compress.c sha256:0ea88741577fa6e1)
- **Object `compress.o` (prebuilt)**: prebuilt `build/compress.o` (17528 bytes, sha256 947e38b53c9a1cf0b1f81600005653d6c6abb6b1950e3de2029144eb0ea2afc9); 11 sections (`.text`, `.text.BZ2_bsInitWrite`, `.text.BZ2_compressBlock`, `.text.bsPutUChar`, `.text.bsPutUInt32`, `.text.bsW`, `.text.generateMTFValues`, `.text.sendMTFValues`, `.text.bsFinishWrite`, `.text.makeMaps_e`, `.rodata.str1.1`), 37 symbols, 224 relocations
- **Externs**: 7 functions, 1 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/elf2lean/src/{trusted_common,trusted_extractor}` sha256 900107d5534300598b2a9a22d44cc7da91073e9fbc87577aa43c31f1b79701e2
- **Translation config**: `projects/bzip2/prooflib/objects/compress.toml` sha256 13820d60bebde3f73880459bd29ae83792a7cdee1b8a8a392963d109f7245ac9
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Bzip2ProofLib.Atoms.Compress

@[expose] def bZ2_bsInitWriteAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 1⟩
@[expose] def bZ2_compressBlockAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 2⟩
@[expose] def bsPutUCharAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 3⟩
@[expose] def bsPutUInt32AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 4⟩
@[expose] def bsWAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 5⟩
@[expose] def generateMTFValuesAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 6⟩
@[expose] def sendMTFValuesAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 7⟩
@[expose] def bsFinishWriteAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 8⟩
@[expose] def makeMaps_eAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 9⟩
@[expose] def str1_1_off0AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 11⟩
@[expose] def str1_1_off3eAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 12⟩
@[expose] def str1_1_off62AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 13⟩
@[expose] def str1_1_offa2AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 14⟩
@[expose] def str1_1_offddAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 15⟩
@[expose] def str1_1_off106AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 16⟩
@[expose] def str1_1_off10aAtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 17⟩
@[expose] def str1_1_off124AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 18⟩
@[expose] def str1_1_off133AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 19⟩
@[expose] def str1_1_off145AtomId : AtomSep.ObjLink.AtomId := ⟨"compress", 20⟩

@[expose] def bZ2_bsInitWriteAtom : AtomSep.ObjLink.CodeAtom :=
  { id := bZ2_bsInitWriteAtomId
    debugName := ".text.BZ2_bsInitWrite"
    align := 4
    bytes := [0x1f#8, 0x40#8, 0x01#8, 0xf9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def bZ2_compressBlockAtom : AtomSep.ObjLink.CodeAtom :=
  { id := bZ2_compressBlockAtomId
    debugName := ".text.BZ2_compressBlock"
    align := 4
    bytes := [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0x05#8, 0x6c#8, 0x40#8, 0xb9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
      0xf4#8, 0x03#8, 0x01#8, 0x2a#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0x2b#8, 0x02#8, 0x00#8, 0x54#8,
      0x68#8, 0x8a#8, 0x42#8, 0xb9#8, 0x69#8, 0x8e#8, 0x42#8, 0xb9#8, 0x62#8, 0x96#8, 0x42#8, 0xb9#8, 0x04#8, 0x7d#8, 0xe9#8, 0x4a#8,
      0xe3#8, 0x03#8, 0x28#8, 0x2a#8, 0x5f#8, 0x08#8, 0x00#8, 0x71#8, 0x63#8, 0x8a#8, 0x02#8, 0xb9#8, 0x64#8, 0x8e#8, 0x02#8, 0xb9#8,
      0x4b#8, 0x00#8, 0x00#8, 0x54#8, 0x7f#8, 0x76#8, 0x00#8, 0xb9#8, 0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8,
      0xca#8, 0x0b#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x65#8, 0x6e#8, 0x40#8, 0xb9#8,
      0x68#8, 0x12#8, 0x40#8, 0xf9#8, 0x69#8, 0x96#8, 0x42#8, 0xb9#8, 0x08#8, 0xc1#8, 0x25#8, 0x8b#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8,
      0x68#8, 0x2a#8, 0x00#8, 0xf9#8, 0x21#8, 0x02#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x41#8, 0x08#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x41#8, 0x0b#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x0d#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x62#8, 0x4a#8, 0x39#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0xc1#8, 0x00#8, 0x11#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x65#8, 0x6e#8, 0x40#8, 0xb9#8, 0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0x4b#8, 0x04#8, 0x00#8, 0x54#8,
      0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x21#8, 0x08#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x0b#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xc1#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x61#8, 0x0a#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x21#8, 0x0b#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x61#8, 0x8a#8, 0x42#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x62#8, 0x32#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x03#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x9f#8, 0x1e#8, 0x00#8, 0x72#8, 0xa0#8, 0x03#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0xe1#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x41#8, 0x0e#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xa1#8, 0x08#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x07#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x01#8, 0x0a#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x01#8, 0x12#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x61#8, 0x8e#8, 0x42#8, 0xb9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x68#8, 0x92#8, 0x42#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xca#8, 0x01#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0xf4#8, 0x4f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8,
      0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x9e#8, 0xff#8, 0xff#8, 0x17#8,
      0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x62#8, 0x8e#8, 0x42#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8,
      0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]
    relocs := [
      { offset := 0x58, kind := .call26, target := .sym "BZ2_blockSort" false, addend := 0 },
      { offset := 0x7c, kind := .call26, target := .sym "BZ2_bsInitWrite" false, addend := 0 },
      { offset := 0x88, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x94, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0xa0, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0xb0, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0xe0, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0xec, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0xf8, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x104, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x110, kind := .call26, target := .atom bsPutUInt32AtomId 0, addend := 0 },
      { offset := 0x120, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x130, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x138, kind := .call26, target := .atom generateMTFValuesAtomId 0, addend := 0 },
      { offset := 0x140, kind := .call26, target := .atom sendMTFValuesAtomId 0, addend := 0 },
      { offset := 0x154, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x160, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x16c, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x178, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x184, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x190, kind := .call26, target := .atom bsPutUCharAtomId 0, addend := 0 },
      { offset := 0x19c, kind := .call26, target := .atom bsPutUInt32AtomId 0, addend := 0 },
      { offset := 0x1b8, kind := .jump26, target := .atom bsFinishWriteAtomId 0, addend := 0 },
      { offset := 0x1c8, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1cc, kind := .adrpHi21, target := .atom str1_1_off0AtomId 0, addend := 0 },
      { offset := 0x1d0, kind := .addLo12, target := .atom str1_1_off0AtomId 0, addend := 0 },
      { offset := 0x1d4, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1d8, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1e0, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1e8, kind := .adrpHi21, target := .atom str1_1_off3eAtomId 0, addend := 0 },
      { offset := 0x1ec, kind := .addLo12, target := .atom str1_1_off3eAtomId 0, addend := 0 },
      { offset := 0x1f0, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1f4, kind := .call26, target := .sym "fprintf" false, addend := 0 }
    ]  }

@[expose] def bsPutUCharAtom : AtomSep.ObjLink.CodeAtom :=
  { id := bsPutUCharAtomId
    debugName := ".text.bsPutUChar"
    align := 4
    bytes := [0x22#8, 0x1c#8, 0x00#8, 0x12#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]
    relocs := [
      { offset := 0x8, kind := .jump26, target := .atom bsWAtomId 0, addend := 0 }
    ]  }

@[expose] def bsPutUInt32Atom : AtomSep.ObjLink.CodeAtom :=
  { id := bsPutUInt32AtomId
    debugName := ".text.bsPutUInt32"
    align := 4
    bytes := [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0x22#8, 0x7c#8, 0x18#8, 0x53#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0x2a#8,
      0x01#8, 0x01#8, 0x80#8, 0x52#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x62#8, 0x5e#8, 0x10#8, 0x53#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x62#8, 0x3e#8, 0x08#8, 0x53#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x62#8, 0x1e#8, 0x00#8, 0x12#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]
    relocs := [
      { offset := 0x1c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x3c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x54, kind := .jump26, target := .atom bsWAtomId 0, addend := 0 }
    ]  }

@[expose] def bsWAtom : AtomSep.ObjLink.CodeAtom :=
  { id := bsWAtomId
    debugName := ".text.bsW"
    align := 4
    bytes := [0x09#8, 0x84#8, 0x42#8, 0xb9#8, 0x3f#8, 0x1d#8, 0x00#8, 0x71#8, 0x4d#8, 0x02#8, 0x00#8, 0x54#8, 0x08#8, 0x80#8, 0x42#8, 0xb9#8,
      0x0a#8, 0x74#8, 0x40#8, 0xb9#8, 0x09#8, 0x28#8, 0x40#8, 0xf9#8, 0x08#8, 0x7d#8, 0x18#8, 0x53#8, 0x28#8, 0xc9#8, 0x2a#8, 0x38#8,
      0x08#8, 0x74#8, 0x40#8, 0xb9#8, 0x09#8, 0x80#8, 0x42#8, 0xb9#8, 0x0b#8, 0x84#8, 0x42#8, 0xb9#8, 0x0a#8, 0x05#8, 0x00#8, 0x11#8,
      0x28#8, 0x5d#8, 0x18#8, 0x53#8, 0x69#8, 0x21#8, 0x00#8, 0x51#8, 0x7f#8, 0x3d#8, 0x00#8, 0x71#8, 0x0a#8, 0x74#8, 0x00#8, 0xb9#8,
      0x08#8, 0x80#8, 0x02#8, 0xb9#8, 0x09#8, 0x84#8, 0x02#8, 0xb9#8, 0x6c#8, 0xfe#8, 0xff#8, 0x54#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8,
      0x08#8, 0x80#8, 0x42#8, 0xb9#8, 0x29#8, 0x01#8, 0x01#8, 0x0b#8, 0xea#8, 0x03#8, 0x09#8, 0x4b#8, 0x09#8, 0x84#8, 0x02#8, 0xb9#8,
      0x4a#8, 0x20#8, 0xca#8, 0x1a#8, 0x08#8, 0x01#8, 0x0a#8, 0x2a#8, 0x08#8, 0x80#8, 0x02#8, 0xb9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def generateMTFValuesAtom : AtomSep.ObjLink.CodeAtom :=
  { id := generateMTFValuesAtomId
    debugName := ".text.generateMTFValues"
    align := 4
    bytes := [0xff#8, 0x03#8, 0x05#8, 0xd1#8, 0xfc#8, 0x5f#8, 0x11#8, 0xa9#8, 0xf6#8, 0x57#8, 0x12#8, 0xa9#8, 0x16#8, 0xdc#8, 0x43#8, 0xa9#8,
      0xf4#8, 0x4f#8, 0x13#8, 0xa9#8, 0x14#8, 0x24#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xfd#8, 0x7b#8, 0x10#8, 0xa9#8,
      0xfd#8, 0x03#8, 0x04#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x75#8, 0x7e#8, 0x40#8, 0xb9#8, 0xbf#8, 0x06#8, 0x00#8, 0x31#8,
      0xcb#8, 0x01#8, 0x00#8, 0x54#8, 0xa8#8, 0x0a#8, 0x00#8, 0x11#8, 0x60#8, 0x82#8, 0x0a#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8,
      0x02#8, 0x7d#8, 0x7e#8, 0xd3#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x06#8, 0x00#8, 0x71#8, 0xeb#8, 0x00#8, 0x00#8, 0x54#8,
      0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x03#8, 0x00#8, 0x91#8, 0x28#8, 0x69#8, 0x28#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
      0xbf#8, 0x02#8, 0x08#8, 0xeb#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8, 0x70#8, 0x6e#8, 0x40#8, 0xb9#8, 0x1f#8, 0x06#8, 0x00#8, 0x71#8,
      0x0b#8, 0x0b#8, 0x00#8, 0x54#8, 0xef#8, 0x03#8, 0x40#8, 0x39#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8,
      0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x6a#8, 0x02#8, 0x06#8, 0x91#8, 0x6b#8, 0x82#8, 0x0a#8, 0x91#8, 0xec#8, 0x03#8, 0x00#8, 0x91#8,
      0xed#8, 0x03#8, 0x0f#8, 0x2a#8, 0x0d#8, 0x00#8, 0x00#8, 0x14#8, 0xef#8, 0x01#8, 0x0c#8, 0x4b#8, 0xef#8, 0x05#8, 0x00#8, 0x11#8,
      0x8f#8, 0xda#8, 0x28#8, 0x78#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x70#8, 0xd9#8, 0x6f#8, 0xb8#8, 0x10#8, 0x06#8, 0x00#8, 0x11#8,
      0x70#8, 0xd9#8, 0x2f#8, 0xb8#8, 0xef#8, 0x03#8, 0x0d#8, 0x2a#8, 0x70#8, 0x6e#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8,
      0x3f#8, 0xc1#8, 0x30#8, 0xeb#8, 0xca#8, 0x05#8, 0x00#8, 0x54#8, 0xd1#8, 0x7a#8, 0x69#8, 0xb8#8, 0x31#8, 0x06#8, 0x00#8, 0x51#8,
      0x12#8, 0x7e#8, 0x91#8, 0x0a#8, 0x51#8, 0x02#8, 0x11#8, 0x0b#8, 0xf2#8, 0x03#8, 0x0d#8, 0x2a#8, 0xf1#8, 0xca#8, 0x71#8, 0x38#8,
      0x4d#8, 0x69#8, 0x71#8, 0x38#8, 0x5f#8, 0x02#8, 0x0d#8, 0x6b#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8,
      0xf3#8, 0xff#8, 0xff#8, 0x17#8, 0xd0#8, 0x05#8, 0x00#8, 0x71#8, 0xab#8, 0x02#8, 0x00#8, 0x54#8, 0x8e#8, 0xc6#8, 0x28#8, 0x8b#8,
      0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xd0#8, 0x00#8, 0x00#8, 0x37#8, 0x72#8, 0x01#8, 0x40#8, 0xb9#8, 0xf1#8, 0x03#8, 0x1f#8, 0x2a#8,
      0x52#8, 0x06#8, 0x00#8, 0x11#8, 0x72#8, 0x01#8, 0x00#8, 0xb9#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8, 0x71#8, 0xa6#8, 0x42#8, 0xb9#8,
      0x31#8, 0x06#8, 0x00#8, 0x11#8, 0x71#8, 0xa6#8, 0x02#8, 0xb9#8, 0x31#8, 0x00#8, 0x80#8, 0x52#8, 0x10#8, 0x0a#8, 0x00#8, 0x71#8,
      0xd1#8, 0x25#8, 0x00#8, 0x78#8, 0xab#8, 0x00#8, 0x00#8, 0x54#8, 0x10#8, 0x7e#8, 0x01#8, 0x53#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8,
      0xf0#8, 0xfe#8, 0x07#8, 0x37#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf0#8, 0x07#8, 0x40#8, 0x39#8,
      0xef#8, 0x07#8, 0x00#8, 0x39#8, 0x8f#8, 0x01#8, 0x40#8, 0xb2#8, 0xbf#8, 0x01#8, 0x10#8, 0x6b#8, 0xe0#8, 0xf9#8, 0xff#8, 0x54#8,
      0x8f#8, 0x01#8, 0x40#8, 0xb2#8, 0xf1#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x1d#8, 0x40#8, 0x38#8, 0xf1#8, 0x01#8, 0x00#8, 0x39#8,
      0xbf#8, 0x01#8, 0x10#8, 0x6b#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0xca#8, 0x05#8, 0x00#8, 0x71#8,
      0xab#8, 0x02#8, 0x00#8, 0x54#8, 0x89#8, 0xc6#8, 0x28#8, 0x8b#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xca#8, 0x00#8, 0x00#8, 0x37#8,
      0x6c#8, 0xa2#8, 0x42#8, 0xb9#8, 0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x6c#8, 0xa2#8, 0x02#8, 0xb9#8,
      0x05#8, 0x00#8, 0x00#8, 0x14#8, 0x6b#8, 0xa6#8, 0x42#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x6b#8, 0xa6#8, 0x02#8, 0xb9#8,
      0x2b#8, 0x00#8, 0x80#8, 0x52#8, 0x4a#8, 0x09#8, 0x00#8, 0x71#8, 0x2b#8, 0x25#8, 0x00#8, 0x78#8, 0xcb#8, 0x00#8, 0x00#8, 0x54#8,
      0x4a#8, 0x7d#8, 0x01#8, 0x53#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xea#8, 0xfe#8, 0x07#8, 0x37#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8,
      0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xa9#8, 0x06#8, 0x00#8, 0x11#8, 0x89#8, 0xda#8, 0x28#8, 0x78#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8,
      0x69#8, 0xca#8, 0x29#8, 0x8b#8, 0x68#8, 0x9e#8, 0x02#8, 0xb9#8, 0xf4#8, 0x4f#8, 0x53#8, 0xa9#8, 0x2a#8, 0xa1#8, 0x42#8, 0xb9#8,
      0xf6#8, 0x57#8, 0x52#8, 0xa9#8, 0xfc#8, 0x5f#8, 0x51#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x50#8, 0xa9#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8,
      0x2a#8, 0xa1#8, 0x02#8, 0xb9#8, 0xff#8, 0x03#8, 0x05#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := [
      { offset := 0x24, kind := .call26, target := .atom makeMaps_eAtomId 0, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "memset" false, addend := 0 }
    ]  }

@[expose] def sendMTFValuesAtom : AtomSep.ObjLink.CodeAtom :=
  { id := sendMTFValuesAtomId
    debugName := ".text.sendMTFValues"
    align := 4
    bytes := include_bytes% "Compress.bin" 0 7736
    relocs := [
      { offset := 0x24, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x84, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0xac, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0xc0, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0xf0, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0x270, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x274, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x278, kind := .adrpHi21, target := .atom str1_1_offa2AtomId 0, addend := 0 },
      { offset := 0x27c, kind := .addLo12, target := .atom str1_1_offa2AtomId 0, addend := 0 },
      { offset := 0x2ac, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x34c, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x360, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x394, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x3c4, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x3f4, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x424, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0x450, kind := .call26, target := .sym "memset" false, addend := 0 },
      { offset := 0xf70, kind := .call26, target := .sym "BZ2_hbMakeCodeLengths" false, addend := 0 },
      { offset := 0xf8c, kind := .call26, target := .sym "BZ2_hbMakeCodeLengths" false, addend := 0 },
      { offset := 0xfb0, kind := .call26, target := .sym "BZ2_hbMakeCodeLengths" false, addend := 0 },
      { offset := 0xfd4, kind := .call26, target := .sym "BZ2_hbMakeCodeLengths" false, addend := 0 },
      { offset := 0xff8, kind := .call26, target := .sym "BZ2_hbMakeCodeLengths" false, addend := 0 },
      { offset := 0x101c, kind := .call26, target := .sym "BZ2_hbMakeCodeLengths" false, addend := 0 },
      { offset := 0x103c, kind := .call26, target := .sym "BZ2_hbMakeCodeLengths" false, addend := 0 },
      { offset := 0x1044, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x104c, kind := .adrpHi21, target := .atom str1_1_offddAtomId 0, addend := 0 },
      { offset := 0x1050, kind := .addLo12, target := .atom str1_1_offddAtomId 0, addend := 0 },
      { offset := 0x1054, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x105c, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1060, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1068, kind := .adrpHi21, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x106c, kind := .addLo12, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x1074, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1078, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1084, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x108c, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1098, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x10a0, kind := .call26, target := .sym "fputc" false, addend := 0 },
      { offset := 0x10ac, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x10b4, kind := .adrpHi21, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x10b8, kind := .addLo12, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x10bc, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x10c8, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x10d0, kind := .adrpHi21, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x10d4, kind := .addLo12, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x10d8, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x10e4, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x10ec, kind := .adrpHi21, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x10f0, kind := .addLo12, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x10f4, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1100, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1108, kind := .adrpHi21, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x110c, kind := .addLo12, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x1110, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x111c, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1124, kind := .adrpHi21, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x1128, kind := .addLo12, target := .atom str1_1_off106AtomId 0, addend := 0 },
      { offset := 0x112c, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1144, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0x1248, kind := .call26, target := .sym "BZ2_hbAssignCodes" false, addend := 0 },
      { offset := 0x12a4, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0x12bc, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0x13c0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x13d8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x13f0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1408, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1420, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1438, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1450, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1468, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1480, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1498, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x14b0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x14c8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x14e0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x14f8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1510, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1528, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1564, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x157c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1594, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x15ac, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x15c4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x15dc, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x15f4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x160c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1624, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x163c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1654, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x166c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1684, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x169c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x16b4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x16cc, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x16f0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1700, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x172c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1754, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x17ac, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x17d8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x17f8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1818, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1834, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1890, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x18a4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x18b8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x18cc, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x18e0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x18f4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1908, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x191c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1930, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1944, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1958, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x196c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1980, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1994, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x19a8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x19bc, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x19d0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x19e4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x19f8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a0c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a20, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a34, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a48, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a5c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a70, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a84, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1a98, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1aac, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1ac0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1ad4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1ae8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1afc, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b10, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b24, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b38, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b4c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b60, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b74, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b88, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1b9c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1bb0, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1bc4, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1bd8, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1bec, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1c00, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1c14, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1c28, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1c3c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1c50, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1c68, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1cb0, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0x1d10, kind := .call26, target := .atom bsWAtomId 0, addend := 0 },
      { offset := 0x1d28, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1d38, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 },
      { offset := 0x1d7c, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1d84, kind := .adrpHi21, target := .atom str1_1_off62AtomId 0, addend := 0 },
      { offset := 0x1d88, kind := .addLo12, target := .atom str1_1_off62AtomId 0, addend := 0 },
      { offset := 0x1d94, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1da0, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1da4, kind := .adrpHi21, target := .atom str1_1_off10aAtomId 0, addend := 0 },
      { offset := 0x1da8, kind := .addLo12, target := .atom str1_1_off10aAtomId 0, addend := 0 },
      { offset := 0x1dac, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1db4, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1dc0, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1dc4, kind := .adrpHi21, target := .atom str1_1_off124AtomId 0, addend := 0 },
      { offset := 0x1dc8, kind := .addLo12, target := .atom str1_1_off124AtomId 0, addend := 0 },
      { offset := 0x1dcc, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1dd4, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1de4, kind := .adrpHi21, target := .atom str1_1_off133AtomId 0, addend := 0 },
      { offset := 0x1de8, kind := .addLo12, target := .atom str1_1_off133AtomId 0, addend := 0 },
      { offset := 0x1dec, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1df4, kind := .call26, target := .sym "fprintf" false, addend := 0 },
      { offset := 0x1e00, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 },
      { offset := 0x1e04, kind := .adrpHi21, target := .atom str1_1_off145AtomId 0, addend := 0 },
      { offset := 0x1e08, kind := .addLo12, target := .atom str1_1_off145AtomId 0, addend := 0 },
      { offset := 0x1e34, kind := .jump26, target := .sym "fprintf" false, addend := 0 }
    ]  }

@[expose] def bsFinishWriteAtom : AtomSep.ObjLink.CodeAtom :=
  { id := bsFinishWriteAtomId
    debugName := ".text.bsFinishWrite"
    align := 4
    bytes := [0x08#8, 0x84#8, 0x42#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x0b#8, 0x02#8, 0x00#8, 0x54#8, 0x09#8, 0x80#8, 0x42#8, 0xb9#8,
      0x08#8, 0x74#8, 0x40#8, 0xb9#8, 0x0a#8, 0x28#8, 0x40#8, 0xf9#8, 0x29#8, 0x7d#8, 0x18#8, 0x53#8, 0x49#8, 0xc9#8, 0x28#8, 0x38#8,
      0x09#8, 0x80#8, 0x42#8, 0xb9#8, 0x08#8, 0x74#8, 0x40#8, 0xb9#8, 0x0a#8, 0x84#8, 0x42#8, 0xb9#8, 0x29#8, 0x5d#8, 0x18#8, 0x53#8,
      0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x4a#8, 0x21#8, 0x00#8, 0x71#8, 0x08#8, 0x74#8, 0x00#8, 0xb9#8, 0x09#8, 0x80#8, 0x02#8, 0xb9#8,
      0x0a#8, 0x84#8, 0x02#8, 0xb9#8, 0x8c#8, 0xfe#8, 0xff#8, 0x54#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def makeMaps_eAtom : AtomSep.ObjLink.CodeAtom :=
  { id := makeMaps_eAtomId
    debugName := ".text.makeMaps_e"
    align := 4
    bytes := [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x09#8, 0x20#8, 0x80#8, 0x52#8, 0x0a#8, 0x00#8, 0x06#8, 0x91#8, 0x1f#8, 0x7c#8, 0x00#8, 0xb9#8,
      0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8,
      0x4b#8, 0x01#8, 0x50#8, 0x38#8, 0x8b#8, 0xff#8, 0xff#8, 0x34#8, 0x48#8, 0x01#8, 0x00#8, 0x39#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8,
      0x08#8, 0x7c#8, 0x00#8, 0xb9#8, 0xf8#8, 0xff#8, 0xff#8, 0x17#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def str1_1_off0Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off0AtomId
    debugName := ".rodata.str1.1.off0"
    kind := .rodata
    align := 1
    size := 62
    bytes := [0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x62#8, 0x6c#8, 0x6f#8, 0x63#8, 0x6b#8, 0x20#8, 0x25#8, 0x64#8, 0x3a#8, 0x20#8, 0x63#8, 0x72#8,
      0x63#8, 0x20#8, 0x3d#8, 0x20#8, 0x30#8, 0x78#8, 0x25#8, 0x30#8, 0x38#8, 0x78#8, 0x2c#8, 0x20#8, 0x63#8, 0x6f#8, 0x6d#8, 0x62#8,
      0x69#8, 0x6e#8, 0x65#8, 0x64#8, 0x20#8, 0x43#8, 0x52#8, 0x43#8, 0x20#8, 0x3d#8, 0x20#8, 0x30#8, 0x78#8, 0x25#8, 0x30#8, 0x38#8,
      0x78#8, 0x2c#8, 0x20#8, 0x73#8, 0x69#8, 0x7a#8, 0x65#8, 0x20#8, 0x3d#8, 0x20#8, 0x25#8, 0x64#8, 0x0a#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off3eAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off3eAtomId
    debugName := ".rodata.str1.1.off3e"
    kind := .rodata
    align := 1
    size := 36
    bytes := [0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x66#8, 0x69#8, 0x6e#8, 0x61#8, 0x6c#8, 0x20#8, 0x63#8, 0x6f#8, 0x6d#8, 0x62#8, 0x69#8, 0x6e#8,
      0x65#8, 0x64#8, 0x20#8, 0x43#8, 0x52#8, 0x43#8, 0x20#8, 0x3d#8, 0x20#8, 0x30#8, 0x78#8, 0x25#8, 0x30#8, 0x38#8, 0x78#8, 0x0a#8,
      0x20#8, 0x20#8, 0x20#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off62Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off62AtomId
    debugName := ".rodata.str1.1.off62"
    kind := .rodata
    align := 1
    size := 64
    bytes := [0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x25#8, 0x64#8, 0x20#8, 0x69#8, 0x6e#8, 0x20#8, 0x62#8, 0x6c#8, 0x6f#8, 0x63#8,
      0x6b#8, 0x2c#8, 0x20#8, 0x25#8, 0x64#8, 0x20#8, 0x61#8, 0x66#8, 0x74#8, 0x65#8, 0x72#8, 0x20#8, 0x4d#8, 0x54#8, 0x46#8, 0x20#8,
      0x26#8, 0x20#8, 0x31#8, 0x2d#8, 0x32#8, 0x20#8, 0x63#8, 0x6f#8, 0x64#8, 0x69#8, 0x6e#8, 0x67#8, 0x2c#8, 0x20#8, 0x25#8, 0x64#8,
      0x2b#8, 0x32#8, 0x20#8, 0x73#8, 0x79#8, 0x6d#8, 0x73#8, 0x20#8, 0x69#8, 0x6e#8, 0x20#8, 0x75#8, 0x73#8, 0x65#8, 0x0a#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_offa2Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_offa2AtomId
    debugName := ".rodata.str1.1.offa2"
    kind := .rodata
    align := 1
    size := 59
    bytes := [0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x69#8, 0x61#8, 0x6c#8, 0x20#8, 0x67#8, 0x72#8,
      0x6f#8, 0x75#8, 0x70#8, 0x20#8, 0x25#8, 0x64#8, 0x2c#8, 0x20#8, 0x5b#8, 0x25#8, 0x64#8, 0x20#8, 0x2e#8, 0x2e#8, 0x20#8, 0x25#8,
      0x64#8, 0x5d#8, 0x2c#8, 0x20#8, 0x68#8, 0x61#8, 0x73#8, 0x20#8, 0x25#8, 0x64#8, 0x20#8, 0x73#8, 0x79#8, 0x6d#8, 0x73#8, 0x20#8,
      0x28#8, 0x25#8, 0x34#8, 0x2e#8, 0x31#8, 0x66#8, 0x25#8, 0x25#8, 0x29#8, 0x0a#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_offddAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_offddAtomId
    debugName := ".rodata.str1.1.offdd"
    kind := .rodata
    align := 1
    size := 41
    bytes := [0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x70#8, 0x61#8, 0x73#8, 0x73#8, 0x20#8, 0x25#8, 0x64#8, 0x3a#8, 0x20#8, 0x73#8,
      0x69#8, 0x7a#8, 0x65#8, 0x20#8, 0x69#8, 0x73#8, 0x20#8, 0x25#8, 0x64#8, 0x2c#8, 0x20#8, 0x67#8, 0x72#8, 0x70#8, 0x20#8, 0x75#8,
      0x73#8, 0x65#8, 0x73#8, 0x20#8, 0x61#8, 0x72#8, 0x65#8, 0x20#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off106Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off106AtomId
    debugName := ".rodata.str1.1.off106"
    kind := .rodata
    align := 1
    size := 4
    bytes := [0x25#8, 0x64#8, 0x20#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off10aAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off10aAtomId
    debugName := ".rodata.str1.1.off10a"
    kind := .rodata
    align := 1
    size := 26
    bytes := [0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x20#8, 0x62#8, 0x79#8, 0x74#8, 0x65#8, 0x73#8, 0x3a#8, 0x20#8, 0x6d#8, 0x61#8, 0x70#8,
      0x70#8, 0x69#8, 0x6e#8, 0x67#8, 0x20#8, 0x25#8, 0x64#8, 0x2c#8, 0x20#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off124Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off124AtomId
    debugName := ".rodata.str1.1.off124"
    kind := .rodata
    align := 1
    size := 15
    bytes := [0x73#8, 0x65#8, 0x6c#8, 0x65#8, 0x63#8, 0x74#8, 0x6f#8, 0x72#8, 0x73#8, 0x20#8, 0x25#8, 0x64#8, 0x2c#8, 0x20#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off133Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off133AtomId
    debugName := ".rodata.str1.1.off133"
    kind := .rodata
    align := 1
    size := 18
    bytes := [0x63#8, 0x6f#8, 0x64#8, 0x65#8, 0x20#8, 0x6c#8, 0x65#8, 0x6e#8, 0x67#8, 0x74#8, 0x68#8, 0x73#8, 0x20#8, 0x25#8, 0x64#8, 0x2c#8,
      0x20#8, 0x00#8]
    relocs := []  }

@[expose] def str1_1_off145Atom : AtomSep.ObjLink.ObjDataAtom :=
  { id := str1_1_off145AtomId
    debugName := ".rodata.str1.1.off145"
    kind := .rodata
    align := 1
    size := 10
    bytes := [0x63#8, 0x6f#8, 0x64#8, 0x65#8, 0x73#8, 0x20#8, 0x25#8, 0x64#8, 0x0a#8, 0x00#8]
    relocs := []  }

@[expose] def bZ2_bsInitWriteExport : AtomSep.ObjLink.ExportDef :=
  { name := "BZ2_bsInitWrite", atom := bZ2_bsInitWriteAtomId, offset := 0, weak := false }

@[expose] def bZ2_compressBlockExport : AtomSep.ObjLink.ExportDef :=
  { name := "BZ2_compressBlock", atom := bZ2_compressBlockAtomId, offset := 0, weak := false }

end Bzip2ProofLib.Atoms.Compress
end
