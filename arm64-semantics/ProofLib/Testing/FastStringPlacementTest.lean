/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Process.StaticCarve

/-!
# Regression Tests for Linear-Time Kernel `String` & `LinkPlacement` Verification

Verifies that 250-character mangled symbols check in milliseconds in Lean 4.35 without triggering
`O(L²)` `String.ofList → List.toByteArray → ByteArray.push` kernel reduction across:
1. `ProofLib.Object.FastString` (`str_toByteArray_toList_of_asciiNats`,
   `str_toByteArray_toList_of_chars`, `str_beq_of_bytes`, `str_ne_of_bytes`, `str_lt_of_ofList`,
   `targetRef_beq_sym_of_bytes`, `list_contains_str_of_bytes`).
2. `fast_pl` tactic (`pl.symAddr`, `pl.atomAddr`, `pl.undefWeak`, `pl.gotSlot`, `==`, `≠`, `<`,
   `≤`, alignment `% 8 = 0`, placement structures, and `maskDeadSyms`).
3. `ProofLib.Process.FastPlacement` congruence theorems (`fastCheckCodeAtomWithLoads_of_sim`,
   `fastCodeAtomRealizesSlice_of_sim`, `fastCheckRODataAtomWithLoads_of_sim`,
   `fastDataAtomRealizesSlice_of_sim`, `fastCheckBssAtomWithLoads_of_addr`,
   `fastPhdrMapsWithLoads_of_addr`, `bytesLE8_eq_of_targetBase`) covering `call26`, same-target
   relaxable `ADRP+ADD`, differing-target adjacent `ADRP+ADD`, `GOT` pairs, undef-weak calls, and
   `.abs64` data tables.
4. `elab_static_carve` with a 250-character GOT slot target and `masking [...]` with a
   250-character dead symbol.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace ProofLib.Testing.FastStringPlacementTest

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process

/-! ## 1. 250-Character Mangled Symbol Fixtures & Factored `LinkPlacement` -/

private def sym0 : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklm0"

private def sym1 : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklm1"

private def symWeak : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklmW"

private def symDead : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklmZ"

private def longUnit : String :=
  "widget_crate_very_long_codegen_unit_name_exceeding_threshold_0.rcgu.o"

private def _tst_pl_d4 (bs : List UInt8) : List UInt8 :=
  List.casesOn bs [] fun _ bs1 =>
  List.casesOn bs1 [] fun _ bs2 =>
  List.casesOn bs2 [] fun _ bs3 =>
  List.casesOn bs3 [] fun _ bs4 => bs4

private def _tst_pl_d16 (bs : List UInt8) : List UInt8 :=
  _tst_pl_d4 (_tst_pl_d4 (_tst_pl_d4 (_tst_pl_d4 bs)))

private def _tst_pl_hcode (bs : List UInt8) : Nat :=
  List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val

private def _tst_pl_drop249 (bs : List UInt8) : List UInt8 :=
  -- 15 * 16 + 2 * 4 + 1 = 249, matching `elf_placement.rs`'s strided `d16`/`d4` trie skip
  let bs := _tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 bs))))
  let bs := _tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 bs))))
  let bs := _tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 (_tst_pl_d16 bs))))
  (_tst_pl_d4 (_tst_pl_d4 bs)).tail

private def _tst_pl_symAddrBytes (bs : List UInt8) : BitVec 64 :=
  let c := _tst_pl_hcode (_tst_pl_drop249 bs)
  bif Nat.beq c 49 then 0x200100#64
  else bif Nat.beq c 50 then 0x200140#64
  else bif Nat.beq c 91 then 0x200180#64
  else 0#64

private def _tst_pl_undefWeakBytes (bs : List UInt8) : Bool :=
  Nat.beq (_tst_pl_hcode (_tst_pl_drop249 bs)) 88

private def _tst_pl_gotSlotSymBytes (weak : Bool) (bs : List UInt8) : BitVec 64 :=
  bif weak then 0#64
  else bif Nat.beq (_tst_pl_hcode (_tst_pl_drop249 bs)) 50 then 0x201200#64
  else 0#64

private def _tst_pl_atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  bif Nat.beq (_tst_pl_hcode unitBytes) 120 then
    bif Nat.beq idx 0 then 0x2000c0#64
    else bif Nat.beq idx 1 then 0x2001c0#64
    else bif Nat.beq idx 2 then 0x201240#64
    else 0#64
  else 0#64

private def tstPl : LinkPlacement where
  atomAddr id := _tst_pl_atomAddrBytes id.idx id.unit.toByteArray.data.toList
  symAddr name := _tst_pl_symAddrBytes name.toByteArray.data.toList
  undefWeak name := _tst_pl_undefWeakBytes name.toByteArray.data.toList
  gotSlot t :=
    match t with
    | .atom _ _ => 0#64
    | .sym name weak => _tst_pl_gotSlotSymBytes weak name.toByteArray.data.toList

/-! ## 2. `fast_pl` Tactic Tests on 250-Char Symbols & Placement Structures -/

private structure SampleLongPlacement (pl : LinkPlacement) : Prop where
  sym0_ok : pl.symAddr sym0 = 0x200100#64
  sym1_ok : pl.symAddr sym1 = 0x200140#64
  sym0_align : (pl.symAddr sym0).toNat % 8 = 0
  weak_true : pl.undefWeak symWeak = true
  weak_false : pl.undefWeak sym0 = false
  got_ok : pl.gotSlot (.sym sym1 false) = 0x201200#64
  atom_ok : pl.atomAddr ⟨longUnit, 0⟩ = 0x2000c0#64

private theorem test_fast_pl_struct : SampleLongPlacement tstPl := by
  fast_pl

private theorem test_fast_pl_eq_same : (sym0 == sym0) = true := by fast_pl
private theorem test_fast_pl_eq_diff : (sym0 == sym1) = false := by fast_pl
private theorem test_fast_pl_ne : sym0 ≠ sym1 := by fast_pl
private theorem test_fast_pl_lt : sym0 < sym1 := by fast_pl
private theorem test_fast_pl_le : sym0 ≤ sym1 := by fast_pl
private theorem test_fast_pl_le_refl : sym0 ≤ sym0 := by fast_pl

private theorem test_fast_pl_maskDeadSyms :
    (maskDeadSyms tstPl [symDead]).symAddr symDead = 0#64 ∧
    (maskDeadSyms tstPl [symDead]).symAddr sym0 = 0x200100#64 := by
  fast_pl

private theorem test_non_ascii_utf8 :
    ("αβγ_widget").toByteArray.data.toList =
      ([Char.ofNat 945, Char.ofNat 946, Char.ofNat 947, Char.ofNat 95,
        Char.ofNat 119, Char.ofNat 105, Char.ofNat 100, Char.ofNat 103,
        Char.ofNat 101, Char.ofNat 116] : List Char).flatMap String.utf8EncodeChar :=
  str_toByteArray_toList_of_chars _ _ rfl

/-! ## 3. `CodeRelocsSim` / `DataRelocsSim` / `FastPlacement` End-to-End ELF Slice Tests -/

private def mkU16 (n : Nat) : List (BitVec 8) := Arm64.Obj.bytesLE 2 (BitVec.ofNat 64 n)
private def mkU32 (n : Nat) : List (BitVec 8) := Arm64.Obj.bytesLE 4 (BitVec.ofNat 64 n)
private def mkU64 (n : Nat) : List (BitVec 8) := Arm64.Obj.bytesLE 8 (BitVec.ofNat 64 n)

private def mkPhdr (pFlags pOff pVaddr pFilesz pMemsz : Nat) : List (BitVec 8) :=
  mkU32 1 ++ mkU32 pFlags ++ mkU64 pOff ++ mkU64 pVaddr ++
  mkU64 pVaddr ++ mkU64 pFilesz ++ mkU64 pMemsz ++ mkU64 0x1000

-- Two PT_LOAD segments on distinct 4 KiB pages:
--   seg0 (RX, flags=5): file [0x0, 0x200) -> vaddr [0x200000, 0x200200)
--   seg1 (RW, flags=6): file [0x200, 0x240) -> vaddr [0x201200, 0x201280) (with .bss at [0x201240, 0x201280))
private def tstHdrBytes : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
  mkU16 2 ++ mkU16 183 ++ mkU32 1 ++
  mkU64 0x2000c0 ++ mkU64 64 ++ mkU64 0 ++ mkU32 0 ++
  mkU16 64 ++ mkU16 56 ++ mkU16 2 ++ mkU16 0 ++ mkU16 0 ++ mkU16 0 ++
  mkPhdr 5 0 0x200000 0x200 0x200 ++
  mkPhdr 6 0x200 0x201200 0x40 0x80

private def tstPtLoads : List ParsedPtLoad := [
  { pFlags := 5, pOffset := 0,     pVaddr := 0x200000, pFilesz := 0x200, pMemsz := 0x200 },
  { pFlags := 6, pOffset := 0x200, pVaddr := 0x201200, pFilesz := 0x40,  pMemsz := 0x80 }
]

private theorem tst_phdr_valid : ParsedPhdrValid tstHdrBytes 2 tstPtLoads := by
  exact fastParsedPhdrValid_sound (by exact_refl_true)

-- CodeAtom at 0x2000c0 (file offset 0xc0):
--   +0x00: BL sym0 (call26)
--   +0x04: ADRP x0, sym0 + ADD x0, x0, :lo12:sym0 (same-target relaxable pair)
--   +0x0c: ADRP x1, sym0 + ADD x1, x1, :lo12:sym1 (differing-target adjacent pair)
--   +0x14: BL symWeak (undef-weak -> NOP)
--   +0x18: ADRP x2, :got:sym1 + LDR x2, [x2, :got_lo12:sym1] (GOT pair)
private def tstCodeAtom : CodeAtom :=
  { id := ⟨longUnit, 0⟩
    align := 4
    bytes :=
      Arm64.leBytes32 0x94000000#32 ++
      Arm64.leBytes32 0x90000000#32 ++
      Arm64.leBytes32 0x91000000#32 ++
      Arm64.leBytes32 0x90000001#32 ++
      Arm64.leBytes32 0x91000021#32 ++
      Arm64.leBytes32 0x94000000#32 ++
      Arm64.leBytes32 0x90000002#32 ++
      Arm64.leBytes32 0xf9400042#32
    relocs := [
      { offset := 0x00, kind := .call26,        target := .sym sym0 false,    addend := 0 },
      { offset := 0x04, kind := .adrpHi21,      target := .sym sym0 false,    addend := 0 },
      { offset := 0x08, kind := .addLo12,       target := .sym sym0 false,    addend := 0 },
      { offset := 0x0c, kind := .adrpHi21,      target := .sym sym0 false,    addend := 0 },
      { offset := 0x10, kind := .addLo12,       target := .sym sym1 false,    addend := 0 },
      { offset := 0x14, kind := .call26,        target := .sym symWeak true,  addend := 0 },
      { offset := 0x18, kind := .adrGotPage,    target := .sym sym1 false,    addend := 0 },
      { offset := 0x1c, kind := .ld64GotLo12Nc, target := .sym sym1 false,    addend := 0 }
    ] }

private def tstCodeSlice : List (BitVec 8) :=
  Arm64.leBytes32 (Arm64.Obj.branchWord 0x94000000#32 0x2000c0#64 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000000#32 0x2000c4#64 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 0 0x91000000#32 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000001#32 0x2000cc#64 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 0 0x91000021#32 0x200140#64) ++
  Arm64.leBytes32 0xd503201f#32 ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000002#32 0x2000d8#64 0x201200#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 3 0xf9400042#32 0x201200#64)

-- ROData vtable atom at 0x2001c0 (file offset 0x1c0) with 250-char .abs64 entries
private def tstRoAtom : ObjDataAtom :=
  { id := ⟨longUnit, 1⟩
    kind := .rodata
    align := 8
    size := 16
    bytes := List.replicate 16 0#8
    relocs := [
      { offset := 0, kind := .abs64, target := .sym sym0 false, addend := 0 },
      { offset := 8, kind := .abs64, target := .sym sym1 false, addend := 0 }
    ] }

private def tstRoSlice : List (BitVec 8) :=
  Arm64.leBytes64 0x200100#64 ++ Arm64.leBytes64 0x200140#64

-- BSS atom at 0x200240 with long unit name
private def tstBssAtom : ObjDataAtom :=
  { id := ⟨longUnit, 2⟩
    kind := .bss
    align := 8
    size := 16 }

-- GOT slot at 0x200200 (file offset 0x200) for sym1
private def tstGot0Slice : List (BitVec 8) := Arm64.leBytes64 0x200140#64

-- Cached O(L) placement lemmas (mirroring `elf2lean` emission)
private theorem h_sym0 : tstPl.symAddr sym0 = 0x200100#64 := by fast_pl
private theorem h_sym1 : tstPl.symAddr sym1 = 0x200140#64 := by fast_pl
private theorem h_weak_addr : tstPl.symAddr symWeak = 0#64 := by fast_pl
private theorem h_weak_flag : tstPl.undefWeak symWeak = true := by fast_pl
private theorem h_got1 : tstPl.gotSlot (.sym sym1 false) = 0x201200#64 := by fast_pl
private theorem h_atom0 : tstPl.atomAddr tstCodeAtom.id = 0x2000c0#64 := by fast_pl
private theorem h_atom1 : tstPl.atomAddr tstRoAtom.id = 0x2001c0#64 := by fast_pl
private theorem h_atom2 : tstPl.atomAddr tstBssAtom.id = 0x201240#64 := by fast_pl
private theorem h_sym0_ne_sym1 :
    ((TargetRef.sym sym0 false) == (TargetRef.sym sym1 false)) = false := by fast_pl

private theorem tst_code_slice_ok :
    checkPhdrSliceCodeAtom tstHdrBytes 0xc0 tstCodeAtom tstPl tstCodeSlice = true := by
  let _pl : LinkPlacement := {
    atomAddr := fun id =>
      bif Nat.beq id.idx 0 then 0x2000c0#64
      else bif Nat.beq id.idx 1 then 0x200100#64
      else bif Nat.beq id.idx 2 then 0x200140#64
      else 0#64
    undefWeak := fun _ => true
    gotSlot := fun t => match t with
      | .atom id _ => bif Nat.beq id.idx 2 then 0x201200#64 else 0#64
      | .sym _ _ => 0#64
  }
  let _rs : List RelocSite := [
    { offset := 0x00, kind := .call26,        target := .atom ⟨"", 1⟩ 0, addend := 0 },
    { offset := 0x04, kind := .adrpHi21,      target := .atom ⟨"", 1⟩ 0, addend := 0 },
    { offset := 0x08, kind := .addLo12,       target := .atom ⟨"", 1⟩ 0, addend := 0 },
    { offset := 0x0c, kind := .adrpHi21,      target := .atom ⟨"", 1⟩ 0, addend := 0 },
    { offset := 0x10, kind := .addLo12,       target := .atom ⟨"", 2⟩ 0, addend := 0 },
    { offset := 0x14, kind := .call26,        target := .sym "0" true,   addend := 0 },
    { offset := 0x18, kind := .adrGotPage,    target := .atom ⟨"", 2⟩ 0, addend := 0 },
    { offset := 0x1c, kind := .ld64GotLo12Nc, target := .atom ⟨"", 2⟩ 0, addend := 0 }
  ]
  exact fastCheckCodeAtomWithLoads_of_sim_adj tst_phdr_valid (id₂ := ⟨"", 0⟩) (rs₂ := _rs) (pl₂ := _pl)
    (atomAddr_eq_of_val h_atom0 rfl)
    (by exact_refl_true)
    ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym0 rfl, rfl, trivial, rfl, trivial,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym0 rfl, trivial, trivial, trivial,
       relaxTargetEq_of_eq (beq_self_eq_true _) rfl,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym0 rfl, trivial, trivial, trivial, trivial,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym0 rfl, trivial, trivial, trivial,
       relaxTargetEq_of_eq h_sym0_ne_sym1 rfl,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym1 rfl, trivial, trivial, trivial, trivial,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_weak_addr rfl,
       isUndefWeakTarget_sym_eq h_weak_flag rfl, trivial, rfl, trivial,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym1 rfl, trivial, gotSlot_eq_of_val h_got1 rfl, trivial,
       relaxTargetEq_of_eq (beq_self_eq_true _) rfl,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym1 rfl, trivial, gotSlot_eq_of_val h_got1 rfl, trivial,
       trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩
    (by exact_refl_true)

private theorem tst_ro_slice_ok :
    checkPhdrSliceRODataAtom tstHdrBytes 0x1c0 tstRoAtom tstPl tstRoSlice = true := by
  let _pl : LinkPlacement := {
    atomAddr := fun id =>
      bif Nat.beq id.idx 0 then 0x2001c0#64
      else bif Nat.beq id.idx 1 then 0x200100#64
      else bif Nat.beq id.idx 2 then 0x200140#64
      else 0#64
  }
  let _rs : List RelocSite := [
    { offset := 0, kind := .abs64, target := .atom ⟨"", 1⟩ 0, addend := 0 },
    { offset := 8, kind := .abs64, target := .atom ⟨"", 2⟩ 0, addend := 0 }
  ]
  exact fastCheckRODataAtomWithLoads_of_sim tst_phdr_valid (id₂ := ⟨"", 0⟩) (rs₂ := _rs) (pl₂ := _pl)
    (atomAddr_eq_of_val h_atom1 rfl)
    ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym0 rfl,
     ⟨rfl, rfl, rfl, targetBase_sym_eq h_sym1 rfl, trivial⟩⟩
    (by exact_refl_true)

private theorem tst_bss_ok :
    checkPhdrBssDataAtom tstHdrBytes tstBssAtom tstPl = true := by
  exact fastCheckBssAtomWithLoads_of_addr tst_phdr_valid h_atom2 (by exact_refl_true)

private theorem tst_got0_phdr_ok :
    phdrMapsFileSlice tstHdrBytes 2 0x200 (tstPl.gotSlot (.sym sym1 false)) 8 6 1 = true := by
  exact fastPhdrMapsWithLoads_of_addr tst_phdr_valid h_got1 (by exact_refl_true)

private theorem tst_got0_bytes_ok :
    tstGot0Slice = Arm64.Obj.bytesLE 8 (tstPl.targetBase (.sym sym1 false)) :=
  bytesLE8_eq_of_symAddr h_sym1 rfl

/-! ## 4. `elab_static_carve` + `masking [...]` with 250-Char Symbols & Long Unit Names -/

private def tstElfBytes : List (BitVec 8) :=
  tstHdrBytes ++
  List.replicate (0xc0 - tstHdrBytes.length) 0#8 ++
  tstCodeSlice ++
  List.replicate (0x1c0 - 0xc0 - tstCodeSlice.length) 0#8 ++
  tstRoSlice ++
  List.replicate (0x200 - 0x1c0 - tstRoSlice.length) 0#8 ++
  tstGot0Slice ++
  List.replicate (0x40 - 8) 0#8

private def tstStaticEntries : Array StaticAtomEntry := #[
  { vaddr := 0x2000c0#64, size := 32,
    kind := .codeSlice 0xc0 ``tstCodeAtom ``tstCodeSlice ``tst_code_slice_ok },
  { vaddr := 0x2001c0#64, size := 16,
    kind := .roDataSlice 0x1c0 ``tstRoAtom ``tstRoSlice ``tst_ro_slice_ok },
  { vaddr := 0x201200#64, size := 8,
    kind := .gotSlot 0x200 true (.sym sym1 false) ``tstGot0Slice ``tst_got0_phdr_ok ``tst_got0_bytes_ok },
  { vaddr := 0x201240#64, size := 16,
    kind := .bssDataAtom ``tstBssAtom ``tst_bss_ok }
]

private def tstStaticConfig : StaticElfConfig where
  placementConst := ``tstPl
  hdrBytesConst := ``tstHdrBytes
  phdrBytesConst? := none
  phdrVaddr := 0x200040#64
  entryVaddr := 0x2000c0#64
  ePhnum := 2
  elfFileSize := tstElfBytes.length
  elfRelPath := none
  entries := tstStaticEntries

elab_static_carve tstCarve from tstElfBytes using tstStaticConfig masking [symDead]

private theorem test_carved_masked_dead :
    tstCarvePl.symAddr symDead = 0#64 :=
  tstCarvePl_masked_zero symDead

/-- info: '_private.ProofLib.Testing.FastStringPlacementTest.0.ProofLib.Testing.FastStringPlacementTest.tst_code_slice_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tst_code_slice_ok

/-- info: '_private.ProofLib.Testing.FastStringPlacementTest.0.ProofLib.Testing.FastStringPlacementTest.tstCarve_carve_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tstCarve_carve_static

end ProofLib.Testing.FastStringPlacementTest
