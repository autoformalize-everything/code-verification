/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Process
import Specs.Dsl.Linux

/-!
# Static ELF64 Loader Hardening Regression Tests (`Arm64.Testing.Regression.Elf64Hardening`)

Regression suite verifying the fail-closed header and section-table hardening guards in
`AsmCore.Process.ElfImage.parseFor`, `AsmCore.Process.parseSymtab`, and
`Specs.Dsl.findUniqueFuncAddrBy?`:

1. Explicit rejection of `e_phoff == 0`.
2. Treating `e_shoff == 0` as absent section headers (even when `e_shnum > 0`), without reading
   bytes `0..63` of the ELF header as `shdr[0]`.
3. Rejecting `SHF_COMPRESSED` (`0x800`) on `SHT_SYMTAB` and on its linked `SHT_STRTAB` while
   continuing to accept uncompressed section flags.
4. Explicit rejection of the extended program-header count sentinel `e_phnum == PN_XNUM` (`0xffff`).
5. Rejecting `e_version != 1` (`EV_CURRENT`).
6. Explicit rejection of extended section numbering (`e_shnum == 0` with `e_shoff != 0`).
-/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace Arm64.Testing.Regression.Elf64Hardening

open Arm64.Process

private def u16le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (n >>> 8)]

private def u32le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (n >>> 8),
   BitVec.ofNat 8 (n >>> 16), BitVec.ofNat 8 (n >>> 24)]

private def u64le (n : Nat) : List (BitVec 8) :=
  u32le n ++ u32le (n >>> 32)

private def mkPhdr (pType pFlags pOffset pVaddr pFilesz pMemsz pAlign : Nat) : List (BitVec 8) :=
  u32le pType ++ u32le pFlags ++ u64le pOffset ++ u64le pVaddr ++
  u64le pVaddr ++ u64le pFilesz ++ u64le pMemsz ++ u64le pAlign

private def mkShdr (shName shType shFlags shAddr shOffset shSize shLink shInfo
    shAddrAlign shEntsize : Nat) : List (BitVec 8) :=
  u32le shName ++ u32le shType ++ u64le shFlags ++ u64le shAddr ++
  u64le shOffset ++ u64le shSize ++ u32le shLink ++ u32le shInfo ++
  u64le shAddrAlign ++ u64le shEntsize

private def mkSym (stName stInfo stOther stShndx stValue stSize : Nat) : List (BitVec 8) :=
  u32le stName ++ [BitVec.ofNat 8 stInfo, BitVec.ofNat 8 stOther] ++
  u16le stShndx ++ u64le stValue ++ u64le stSize

/-- Build a compact 376-byte static AArch64 `ET_EXEC` ELF64 fixture with configurable header and
    section-flag fields:
    - `0x00..0x40`: `Elf64_Ehdr`
    - `0x40..0x78`: single `PT_LOAD` (`PF_R | PF_X`, mapping `[0x00, 0x80)` at `0x400000`)
    - `0x78..0x80`: entry code (`ret; nop` at `e_entry = 0x400078`)
    - `0x80..0x88`: `.strtab` (`"\0foo\0"`, `sh_size = 5`, plus 3 padding bytes)
    - `0x88..0xb8`: `.symtab` (2 entries: null + global `STT_FUNC` `"foo"` at `0x400078`)
    - `0xb8..0x178`: 3 section headers (`SHT_NULL`, `SHT_STRTAB`, `SHT_SYMTAB`). -/
private def mkTestElf
    (eVersion : Nat := 1)
    (ePhoff : Nat := 64)
    (eShoff : Nat := 0xb8)
    (ePhnum : Nat := 1)
    (eShentsize : Nat := 64)
    (eShnum : Nat := 3)
    (symFlags : Nat := 0)
    (strFlags : Nat := 0) : List (BitVec 8) :=
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8,
     0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
    u16le 2 ++ u16le 183 ++ u32le eVersion ++
    u64le 0x400078 ++ u64le ePhoff ++ u64le eShoff ++
    u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le ePhnum ++
    u16le eShentsize ++ u16le eShnum ++ u16le 0
  let phdr := mkPhdr 1 5 0 0x400000 0x80 0x80 0x1000
  let code := u32le 0xd65f03c0 ++ u32le 0xd503201f
  let strtab : List (BitVec 8) := [0x00#8, 0x66#8, 0x6f#8, 0x6f#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
  let symtab :=
    mkSym 0 0 0 0 0 0 ++
    mkSym 1 0x12 0 1 0x400078 4
  let shdrs :=
    mkShdr 0 0 0 0 0 0 0 0 0 0 ++
    mkShdr 0 3 strFlags 0 0x80 5 0 0 1 0 ++
    mkShdr 0 2 symFlags 0 0x88 48 1 1 8 24
  ehdr ++ phdr ++ code ++ strtab ++ symtab ++ shdrs

private def baselineElf : List (BitVec 8) := mkTestElf

/-! ## Baseline Acceptance -/

theorem baseline_parse_ok :
    (match ElfImage.parse baselineElf with
     | .ok img => img.WellFormed && img.entry == 0x400078#64 &&
         img.symbols == [("foo", 0x400078#64)]
     | .error _ => false) = true := rfl

theorem baseline_dsl_lookup_ok :
    Specs.Dsl.findUniqueSymAddr? baselineElf "foo" = some 0x400078#64 := rfl

/-! ## Guard 1: Explicit `e_phoff != 0` -/

theorem reject_ePhoff_zero :
    ElfImage.parse (mkTestElf (ePhoff := 0)) =
      .error "ElfImage.parse: e_phoff is 0" := rfl

/-! ## Guard 2: `e_shoff == 0` Treated as Absent Section Headers -/

/-- `e_shoff == 0` with `e_shnum > 0` returns empty symbols rather than reading bytes `0..63` of
    the ELF header as `shdr[0]`, even when `e_shentsize` is zero. -/
theorem eShoff_zero_with_nonzero_shnum_yields_no_symbols :
    (match ElfImage.parse (mkTestElf (eShoff := 0) (eShentsize := 0) (eShnum := 3)) with
     | .ok img => img.WellFormed && img.symbols == []
     | .error _ => false) = true := rfl

theorem eShoff_zero_dsl_lookup_none :
    Specs.Dsl.findUniqueSymAddr? (mkTestElf (eShoff := 0) (eShentsize := 64) (eShnum := 3)) "foo" =
      none := rfl

theorem stripped_eShoff_zero_eShnum_zero_ok :
    (match ElfImage.parse (mkTestElf (eShoff := 0) (eShentsize := 0) (eShnum := 0)) with
     | .ok img => img.WellFormed && img.symbols == []
     | .error _ => false) = true := rfl

/-! ## Guard 3: Reject `SHF_COMPRESSED` (`0x800`) on `SHT_SYMTAB` and `SHT_STRTAB` -/

theorem reject_compressed_symtab :
    ElfImage.parse (mkTestElf (symFlags := 0x800)) =
      .error "ElfImage.parse: compressed SHT_SYMTAB (SHF_COMPRESSED) is not supported" := rfl

theorem reject_compressed_symtab_combined_flags :
    ElfImage.parse (mkTestElf (symFlags := 0x802)) =
      .error "ElfImage.parse: compressed SHT_SYMTAB (SHF_COMPRESSED) is not supported" := rfl

theorem reject_compressed_symtab_dsl_none :
    Specs.Dsl.findUniqueSymAddr? (mkTestElf (symFlags := 0x800)) "foo" = none := rfl

theorem reject_compressed_strtab :
    ElfImage.parse (mkTestElf (strFlags := 0x800)) =
      .error "ElfImage.parse: compressed SHT_STRTAB (SHF_COMPRESSED) is not supported" := rfl

theorem reject_compressed_strtab_combined_flags :
    ElfImage.parse (mkTestElf (strFlags := 0x820)) =
      .error "ElfImage.parse: compressed SHT_STRTAB (SHF_COMPRESSED) is not supported" := rfl

theorem reject_compressed_strtab_dsl_none :
    Specs.Dsl.findUniqueSymAddr? (mkTestElf (strFlags := 0x800)) "foo" = none := rfl

theorem accept_uncompressed_section_flags :
    (match ElfImage.parse (mkTestElf (symFlags := 0x2) (strFlags := 0x20)) with
     | .ok img => img.WellFormed && img.symbols == [("foo", 0x400078#64)]
     | .error _ => false) = true := rfl

/-! ## Guard 4: Explicit Rejection of `e_phnum == PN_XNUM` (`0xffff`) -/

theorem reject_ePhnum_pn_xnum :
    ElfImage.parse (mkTestElf (ePhnum := 0xffff)) =
      .error "ElfImage.parse: extended e_phnum (PN_XNUM = 0xffff) is not supported" := rfl

/-! ## Guard 5: Require `e_version == EV_CURRENT` (`1`) -/

theorem reject_eVersion_zero :
    ElfImage.parse (mkTestElf (eVersion := 0)) =
      .error s!"ElfImage.parse: expected EV_CURRENT (1), got e_version={0}" := rfl

theorem reject_eVersion_two :
    ElfImage.parse (mkTestElf (eVersion := 2)) =
      .error s!"ElfImage.parse: expected EV_CURRENT (1), got e_version={2}" := rfl

/-! ## Guard 6: Reject Extended Section Count (`e_shnum == 0` with `e_shoff != 0`) -/

theorem reject_extended_eShnum :
    ElfImage.parse (mkTestElf (eShoff := 0xb8) (eShnum := 0)) =
      .error "ElfImage.parse: extended e_shnum (e_shnum=0 with e_shoff!=0) is not supported" := rfl

theorem extended_eShnum_dsl_none :
    Specs.Dsl.findUniqueSymAddr? (mkTestElf (eShoff := 0xb8) (eShnum := 0)) "foo" = none := rfl

end Arm64.Testing.Regression.Elf64Hardening
