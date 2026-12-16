/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import ProofLib.Object.StaticTypes
public import ProofLib.Process.FastElf
public import ProofLib.Arm64.Testing.V4.KcfiDemo.KcfiDemoAtoms
public import Arm64.Trusted.Surface.IncludeBytes

/-!
# Clang KCFI AArch64 Prototype Demo — ELF64 Placement Witness

- **Crate directory**: `scratch/kcfi-exp/build_demo` ()
- **Object `kcfi_demo.o` (archive)**: archive `libkcfi_demo.a` member `kcfi_demo.o`, 3296 bytes, sha256 876f8ff8c57fd3911d79dfa8e8f7d1d132ac9eae1d1a8ec7df4a6fa94fa20d5d; 8 sections (`.text`, `.text.add_op`, `.text.apply_tail`, `.text.apply_twice`, `.text.xor_direct`, `.text.dispatch`, `.text.sub_op`, `.text._start`), 31 symbols, 8 relocations
- **Externs**: 0 functions, 0 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/elf2lean/src/{trusted_common,trusted_extractor}` sha256 243b89d903f3629bc1166fce688a6ad1a86d23668532de811de48e6c330a2f12
- **Translation config**: `../../../../brain/7b07323c-ad4b-4220-874b-103b41f87c24/scratch/kcfi-exp/build_demo/translation.toml` sha256 b50f962e7bf16e648feeeb70803286ad310349c78f5109b32453e6a0e806f82c
- **ELF binary**: `kcfi_demo.elf` sha256 66e8081fbb068d29b387936b24ff835f047028241679a9fad3f55e56546579cc
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace ProofLib.Arm64.Testing.V4.KcfiDemo

@[expose] def kcfiDemoHdrBytes : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0 288

@[expose] def kcfiDemoPhdrBytes : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 64 224

@[expose] noncomputable def kcfiDemoAddOpSlice : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0x20c 12

@[expose] noncomputable def kcfiDemoApplyTailSlice : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0x218 44

@[expose] noncomputable def kcfiDemoApplyTwiceSlice : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0x244 136

@[expose] noncomputable def kcfiDemoXorDirectSlice : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0x2cc 8

@[expose] noncomputable def kcfiDemoDispatchSlice : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0x2d4 100

@[expose] noncomputable def kcfiDemoSubOpSlice : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0x338 12

@[expose] noncomputable def kcfiDemoStartSlice : List (BitVec 8) :=
  include_bytes% "kcfi_demo.elf" 0x344 36

section
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

@[expose] def _kcfiDemo_pl_d4 (bs : List UInt8) : List UInt8 :=
  List.casesOn bs [] fun _ bs1 =>
  List.casesOn bs1 [] fun _ bs2 =>
  List.casesOn bs2 [] fun _ bs3 =>
  List.casesOn bs3 [] fun _ bs4 => bs4

@[expose] def _kcfiDemo_pl_d16 (bs : List UInt8) : List UInt8 :=
  _kcfiDemo_pl_d4 (_kcfiDemo_pl_d4 (_kcfiDemo_pl_d4 (_kcfiDemo_pl_d4 bs)))

@[expose] def _kcfiDemo_pl_hcode (bs : List UInt8) : Nat :=
  List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val

@[expose] def _kcfiDemo_pl_withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) fun m => k (Nat.succ m)

@[expose] def _kcfiDemo_pl_withU8 {α : Type} (bs : List UInt8) (k : List UInt8 → α) : α :=
  List.casesOn bs (k []) fun b rest => k (b :: rest)

@[expose] def _kcfiDemo_pl_eqBytes : List UInt8 → List Nat → Bool
  | [], [] => true
  | b :: bs, c :: cs => bif Nat.beq b.toBitVec.toFin.val c then _kcfiDemo_pl_eqBytes bs cs else false
  | _, _ => false

@[expose] def _kcfiDemo_pl_matchPfx {α : Type} : List UInt8 → List Nat → (List UInt8 → α) → α → α
  | bs, [], k, _ => k bs
  | [], _ :: _, _, d => d
  | b :: bs, c :: cs, k, d =>
    bif Nat.beq b.toBitVec.toFin.val c then _kcfiDemo_pl_matchPfx bs cs k d else d

@[expose] def _kcfiDemo_pl_atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  _kcfiDemo_pl_withNat idx fun _idx =>
  bif Nat.ble _idx 4 then
    bif Nat.ble _idx 2 then
      bif Nat.ble _idx 1 then
        bif Nat.beq _idx 1 then
          _kcfiDemo_pl_withU8 unitBytes fun _u0 =>
          bif _kcfiDemo_pl_eqBytes _u0 [107, 99, 102, 105, 95, 100, 101, 109, 111] then 0x21020c#64 else 0#64
        else 0#64
      else
        bif Nat.beq _idx 2 then
          _kcfiDemo_pl_withU8 unitBytes fun _u0 =>
          bif _kcfiDemo_pl_eqBytes _u0 [107, 99, 102, 105, 95, 100, 101, 109, 111] then 0x210218#64 else 0#64
        else 0#64
    else
      bif Nat.ble _idx 3 then
        bif Nat.beq _idx 3 then
          _kcfiDemo_pl_withU8 unitBytes fun _u0 =>
          bif _kcfiDemo_pl_eqBytes _u0 [107, 99, 102, 105, 95, 100, 101, 109, 111] then 0x210244#64 else 0#64
        else 0#64
      else
        bif Nat.beq _idx 4 then
          _kcfiDemo_pl_withU8 unitBytes fun _u0 =>
          bif _kcfiDemo_pl_eqBytes _u0 [107, 99, 102, 105, 95, 100, 101, 109, 111] then 0x2102cc#64 else 0#64
        else 0#64
  else
    bif Nat.ble _idx 6 then
      bif Nat.ble _idx 5 then
        bif Nat.beq _idx 5 then
          _kcfiDemo_pl_withU8 unitBytes fun _u0 =>
          bif _kcfiDemo_pl_eqBytes _u0 [107, 99, 102, 105, 95, 100, 101, 109, 111] then 0x2102d4#64 else 0#64
        else 0#64
      else
        bif Nat.beq _idx 6 then
          _kcfiDemo_pl_withU8 unitBytes fun _u0 =>
          bif _kcfiDemo_pl_eqBytes _u0 [107, 99, 102, 105, 95, 100, 101, 109, 111] then 0x210338#64 else 0#64
        else 0#64
    else
      bif Nat.beq _idx 7 then
        _kcfiDemo_pl_withU8 unitBytes fun _u0 =>
        bif _kcfiDemo_pl_eqBytes _u0 [107, 99, 102, 105, 95, 100, 101, 109, 111] then 0x210344#64 else 0#64
      else 0#64

@[expose] def _kcfiDemo_pl_symAddrBytes (nameBytes : List UInt8) : BitVec 64 :=
  _kcfiDemo_pl_withU8 nameBytes fun _s0 =>
  _kcfiDemo_pl_withNat (_kcfiDemo_pl_hcode _s0) fun _c0 =>
  bif Nat.ble _c0 101 then
    bif Nat.ble _c0 98 then
      bif Nat.ble _c0 96 then
        bif Nat.beq _c0 96 then
          _kcfiDemo_pl_withU8 _s0.tail fun _bt0 =>
          bif _kcfiDemo_pl_eqBytes _bt0 [115, 116, 97, 114, 116] then 0x210348#64 else 0#64
        else 0#64
      else
        bif Nat.beq _c0 98 then
          _kcfiDemo_pl_withU8 _s0.tail fun _bt0 =>
          _kcfiDemo_pl_withNat (_kcfiDemo_pl_hcode _bt0) fun _c1 =>
          bif Nat.ble _c1 101 then
            bif Nat.beq _c1 101 then
              _kcfiDemo_pl_withU8 _bt0.tail fun _bt1 =>
              bif _kcfiDemo_pl_eqBytes _bt1 [100, 95, 111, 112] then 0x210210#64 else 0#64
            else 0#64
          else
            bif Nat.beq _c1 113 then
              _kcfiDemo_pl_withU8 _bt0.tail fun _bt1 =>
              _kcfiDemo_pl_withU8 ((_kcfiDemo_pl_d4 (_bt1)).tail) fun _bs2 =>
              _kcfiDemo_pl_withNat (_kcfiDemo_pl_hcode _bs2) fun _c2 =>
              bif Nat.ble _c2 98 then
                bif Nat.beq _c2 98 then
                  _kcfiDemo_pl_withU8 _bs2.tail fun _bt2 =>
                  bif _kcfiDemo_pl_eqBytes _bt2 [105, 108] then 0x21021c#64 else 0#64
                else 0#64
              else
                bif Nat.beq _c2 120 then
                  _kcfiDemo_pl_withU8 _bs2.tail fun _bt2 =>
                  bif _kcfiDemo_pl_eqBytes _bt2 [105, 99, 101] then 0x210248#64 else 0#64
                else 0#64
            else 0#64
        else 0#64
    else
      bif Nat.beq _c0 101 then
        _kcfiDemo_pl_withU8 _s0.tail fun _bt0 =>
        bif _kcfiDemo_pl_eqBytes _bt0 [105, 115, 112, 97, 116, 99, 104] then 0x2102d8#64 else 0#64
      else 0#64
  else
    bif Nat.ble _c0 116 then
      bif Nat.beq _c0 116 then
        _kcfiDemo_pl_withU8 _s0.tail fun _bt0 =>
        bif _kcfiDemo_pl_eqBytes _bt0 [117, 98, 95, 111, 112] then 0x21033c#64 else 0#64
      else 0#64
    else
      bif Nat.beq _c0 121 then
        _kcfiDemo_pl_withU8 _s0.tail fun _bt0 =>
        bif Nat.beq (_kcfiDemo_pl_hcode _bt0) 112 && Nat.beq (_kcfiDemo_pl_hcode _bt0.tail) 115 then 0x2102cc#64 else 0#64
      else 0#64

@[expose] def kcfiDemoPl : AtomSep.ObjLink.LinkPlacement where
  atomAddr id := _kcfiDemo_pl_atomAddrBytes id.idx id.unit.toByteArray.data.toList
  symAddr name := _kcfiDemo_pl_symAddrBytes name.toByteArray.data.toList

theorem _kcfiDemo_pl_atomAddr_eq (id : AtomSep.ObjLink.AtomId) :
    kcfiDemoPl.atomAddr id = _kcfiDemo_pl_atomAddrBytes id.idx id.unit.toByteArray.data.toList := rfl

theorem _kcfiDemo_pl_symAddr_eq (name : String) :
    kcfiDemoPl.symAddr name = _kcfiDemo_pl_symAddrBytes name.toByteArray.data.toList := rfl

end

section
set_option Elab.async true
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

@[expose] def kcfiDemoPtLoads : List AtomSep.ObjLink.ParsedPtLoad := [
  { pFlags := 4, pOffset := 0x0, pVaddr := 0x200000, pFilesz := 0x20c, pMemsz := 0x20c },
  { pFlags := 5, pOffset := 0x20c, pVaddr := 0x21020c, pFilesz := 0x15c, pMemsz := 0x15c }
]

theorem kcfiDemo_phdr_valid :
    AtomSep.ObjLink.ParsedPhdrValid kcfiDemoHdrBytes 4 kcfiDemoPtLoads := by
  exact AtomSep.ObjLink.fastParsedPhdrValid_sound (by exact_refl_true)

theorem kcfiDemo_phdr_maps_ro :
    AtomSep.ObjLink.phdrMapsFileSlice kcfiDemoHdrBytes 4 64 0x200040#64 224 4 2 = true := by
  exact AtomSep.ObjLink.fastPhdrMapsWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

theorem kcfiDemo_add_op_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom kcfiDemoHdrBytes 0x20c add_opAtom kcfiDemoPl kcfiDemoAddOpSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

theorem kcfiDemo_apply_tail_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom kcfiDemoHdrBytes 0x218 apply_tailAtom kcfiDemoPl kcfiDemoApplyTailSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

theorem kcfiDemo_apply_twice_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom kcfiDemoHdrBytes 0x244 apply_twiceAtom kcfiDemoPl kcfiDemoApplyTwiceSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

theorem kcfiDemo_xor_direct_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom kcfiDemoHdrBytes 0x2cc xor_directAtom kcfiDemoPl kcfiDemoXorDirectSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

theorem kcfiDemo_dispatch_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom kcfiDemoHdrBytes 0x2d4 dispatchAtom kcfiDemoPl kcfiDemoDispatchSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

theorem kcfiDemo_sub_op_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom kcfiDemoHdrBytes 0x338 sub_opAtom kcfiDemoPl kcfiDemoSubOpSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

theorem kcfiDemo_start_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom kcfiDemoHdrBytes 0x344 startAtom kcfiDemoPl kcfiDemoStartSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound kcfiDemo_phdr_valid (by exact_refl_true)

end

@[expose] def kcfiDemoStaticEntries : Array AtomSep.ObjLink.StaticAtomEntry := #[
  { vaddr := 0x200040#64, size := 224, kind := .rawRoSlice 64 ``kcfiDemoPhdrBytes ``kcfiDemo_phdr_maps_ro },
  { vaddr := 0x21020c#64, size := 12, kind := .codeSlice 0x20c ``add_opAtom ``kcfiDemoAddOpSlice ``kcfiDemo_add_op_slice_ok },
  { vaddr := 0x210218#64, size := 44, kind := .codeSlice 0x218 ``apply_tailAtom ``kcfiDemoApplyTailSlice ``kcfiDemo_apply_tail_slice_ok },
  { vaddr := 0x210244#64, size := 136, kind := .codeSlice 0x244 ``apply_twiceAtom ``kcfiDemoApplyTwiceSlice ``kcfiDemo_apply_twice_slice_ok },
  { vaddr := 0x2102cc#64, size := 8, kind := .codeSlice 0x2cc ``xor_directAtom ``kcfiDemoXorDirectSlice ``kcfiDemo_xor_direct_slice_ok },
  { vaddr := 0x2102d4#64, size := 100, kind := .codeSlice 0x2d4 ``dispatchAtom ``kcfiDemoDispatchSlice ``kcfiDemo_dispatch_slice_ok },
  { vaddr := 0x210338#64, size := 12, kind := .codeSlice 0x338 ``sub_opAtom ``kcfiDemoSubOpSlice ``kcfiDemo_sub_op_slice_ok },
  { vaddr := 0x210344#64, size := 36, kind := .codeSlice 0x344 ``startAtom ``kcfiDemoStartSlice ``kcfiDemo_start_slice_ok }
]

@[expose] def kcfiDemoStaticConfig : AtomSep.ObjLink.StaticElfConfig where
  placementConst := ``kcfiDemoPl
  hdrBytesConst := ``kcfiDemoHdrBytes
  phdrBytesConst? := some ``kcfiDemoPhdrBytes
  phdrVaddr := 0x200040#64
  entryVaddr := 0x210348#64
  ePhnum := 4
  elfFileSize := 2280
  elfRelPath := some "kcfi_demo.elf"
  entries := kcfiDemoStaticEntries

end ProofLib.Arm64.Testing.V4.KcfiDemo
end
