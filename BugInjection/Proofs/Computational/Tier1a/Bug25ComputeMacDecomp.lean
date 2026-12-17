/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.VDecCompact

/-!
# Canonical VDec Decompilation for `bug25ComputeMac` (`Bug25ComputeMacDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug25ComputeMac`, using canonical `AtomId`
`⟨"tier1a_canon", 25⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

def bug25ComputeMac_ro_2500Id : AtomId := ⟨"tier1a_ro", 2500⟩

def savedSlots_0 := savedCalleeSlots 0 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp (-496)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_2 : List (Loc × SymVal) :=
  ([(.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_4 : List (Loc × SymVal) :=
  ([(.gpr 20#5, .entrySp (-352)), (.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)

def bug25ComputeMacHints : FnHints :=
  { layout := {
      frameSize := 496,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 400, .slot 0 400 8, .slot 1 408 8, .slot 2 416 8,
        .slot 3 424 8, .slot 4 432 8, .slot 5 440 8, .slot 6 448 8, .slot 7 456 8,
        .slot 8 464 8, .slot 9 472 8, .slot 10 480 8, .slot 11 488 8] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [0, 1, 2, 3, 4, 5, 6]),
      mkBIn (-496) symLocs_2 (g64 [2, 1, 3, 6, 5, 19]),
      mkBIn (-496) symLocs_2 (g64 [23, 22, 21, 20, 19]),
      mkBIn (-496) ([(.gpr 25#5, .entrySp (-496)), (.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0) (g64 [28, 24, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [22, 21, 20, 19]),
      mkBIn (-496) savedSlots_0 (g64 [19, 4, 0]),
      mkBIn (-496) symLocs_1 (g64 [23, 24, 28, 2, 26, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [24, 2, 28, 26, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [8, 25, 24, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [25, 2, 28, 26, 24, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [25, 28, 26, 24, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [24, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [22, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [23, 22, 26, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [22, 23, 26, 2, 25, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [23, 2, 26, 25, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [8, 24, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [24, 2, 26, 25, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [24, 26, 25, 23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [23, 22, 21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [21, 20, 19]),
      mkBIn (-496) symLocs_1 (g64 [20, 21, 23, 19]),
      mkBIn (-496) symLocs_0 (g64 [23, 21, 20, 2, 22, 19]),
      mkBIn (-496) symLocs_0 (g64 [20, 2, 23, 22, 19]),
      mkBIn (-496) symLocs_0 (g64 [21, 20, 19]),
      mkBIn (-496) symLocs_0 (g64 [20, 2, 22, 21, 19]),
      mkBIn (-496) symLocs_1 (g64 [20, 22, 21, 19]),
      mkBIn (-496) symLocs_1 (g64 [19]),
      mkBIn (-496) symLocs_4 (g64 [24, 23, 22, 19]),
      mkBIn (-496) symLocs_4 (g64 [24, 23, 22, 19]),
      mkBIn (-496) savedSlots_0 (g64 [0]),
      mkBIn (-496) [] [],
      mkBIn (-496) [] []
    ],
    retRegs := [(.gpr 0#5, .i64)] }

def bug25ComputeMacAtomId : AtomId := ⟨"tier1a_canon", 25⟩

def bug25ComputeMacBlocks : List CompactBlock := [
  { words := [
        0xd107c3ff#32, 0xa9197bfd#32, 0xa91a6ffc#32, 0xa91b67fa#32,
        0xa91c5ff8#32, 0xa91d57f6#32, 0xa91e4ff4#32, 0x910643fd#32,
        0xf100809f#32, 0xaa0003f3#32, 0x540005c1#32
      ] },
  { words := [
        0xaa0203f6#32, 0xaa0103f7#32, 0x910243e0#32, 0xaa0303e1#32,
        0x52800402#32, 0xaa0603f5#32, 0xaa0503f4#32, 0x94000000#32,
        0xf9404be8#32, 0xf100051f#32, 0x54002200#32
      ] },
  { words := [
        0x910243fb#32, 0xaa1703e0#32, 0x910003f9#32, 0x3cc68360#32,
        0x3cc78361#32, 0x3cc88362#32, 0x3cc58363#32, 0xad0307e0#32,
        0x3cc18360#32, 0x3cc28361#32, 0x3d8023e2#32, 0x3cc08362#32,
        0xad0087e0#32, 0x3cc38361#32, 0x3cc48360#32, 0x3d8017e3#32,
        0xad0183e1#32, 0x3d8003e2#32, 0x94000000#32, 0x3940fffc#32,
        0x52800808#32, 0xaa0103f7#32, 0xaa0003f8#32, 0xcb1c0102#32,
        0xeb02003a#32, 0x540001a2#32
      ] },
  { words := [
        0x8b1c0320#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x0b170388#32, 0x3900ffe8#32, 0xb5000517#32
      ] },
  { words := [
        0x1400002b#32
      ] },
  { words := [
        0xd2800208#32, 0xf2f00008#32, 0xa9001268#32, 0x140000e2#32
      ] },
  { words := [
        0xaa1703e8#32, 0xaa1803f9#32, 0x3400021c#32
      ] },
  { words := [
        0x910003e8#32, 0xaa1803e1#32, 0x8b020319#32, 0x8b1c0100#32,
        0x94000000#32, 0xf94033e8#32, 0x910003e1#32, 0x52800022#32,
        0x91000508#32, 0xf90033e8#32, 0x910003e8#32, 0x91010100#32,
        0x94000000#32, 0x3900ffff#32, 0xaa1a03e8#32
      ], hasTerm := false },
  { words := [
        0xd346fd02#32, 0x927ae11c#32, 0x9240151a#32, 0xb4000102#32
      ] },
  { words := [
        0xf94033e8#32, 0xaa1903e1#32, 0x8b020108#32, 0xf90033e8#32,
        0x910003e8#32, 0x91010100#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x910003e0#32, 0x8b1c0321#32, 0xaa1a03e2#32, 0x3900fffa#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xaa1603e0#32, 0x94000000#32, 0x3940fffa#32, 0x52800808#32,
        0xaa0103f6#32, 0xaa0003f7#32, 0x910003fc#32, 0xcb1a0102#32,
        0xeb020039#32, 0x54000142#32
      ] },
  { words := [
        0x910003e8#32, 0xaa1703e1#32, 0xaa1603e2#32, 0x8b1a0100#32,
        0x94000000#32, 0x0b160348#32, 0x3900ffe8#32, 0xb5000456#32
      ] },
  { words := [
        0x14000025#32
      ] },
  { words := [
        0xaa1603e8#32, 0xaa1703f8#32, 0x340001fa#32
      ] },
  { words := [
        0x910003e8#32, 0xaa1703e1#32, 0x8b0202f8#32, 0x8b1a0100#32,
        0x94000000#32, 0xf94033e8#32, 0x91010380#32, 0x910003e1#32,
        0x52800022#32, 0x91000508#32, 0xf90033e8#32, 0x94000000#32,
        0x3900ffff#32, 0xaa1903e8#32
      ], hasTerm := false },
  { words := [
        0xd346fd02#32, 0x927ae11a#32, 0x92401519#32, 0xb40000e2#32
      ] },
  { words := [
        0xf94033e8#32, 0x91010380#32, 0xaa1803e1#32, 0x8b020108#32,
        0xf90033e8#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x910003e0#32, 0x8b1a0301#32, 0xaa1903e2#32, 0x3900fff9#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0xaa1703e0#32, 0xaa1603e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40012b5#32
      ] },
  { words := [
        0x3940fff7#32, 0x52800808#32, 0xd10006b5#32, 0x91000694#32,
        0xcb170102#32, 0xeb0202b6#32, 0x54000122#32
      ] },
  { words := [
        0x910003e8#32, 0xaa1403e1#32, 0xaa1503e2#32, 0x8b170100#32,
        0x94000000#32, 0x0b1502e8#32, 0x3900ffe8#32, 0x14000020#32
      ] },
  { words := [
        0x34000217#32
      ] },
  { words := [
        0x910003e8#32, 0xaa1403e1#32, 0x8b020298#32, 0x8b170100#32,
        0x94000000#32, 0xf94033e8#32, 0x91010380#32, 0x910003e1#32,
        0x52800022#32, 0x91000508#32, 0xf90033e8#32, 0x94000000#32,
        0x3900ffff#32, 0xaa1603f5#32, 0xaa1803f4#32
      ], hasTerm := false },
  { words := [
        0xd346fea2#32, 0x927ae2b6#32, 0x924016b5#32, 0xb40000e2#32
      ] },
  { words := [
        0xf94033e8#32, 0x91010380#32, 0xaa1403e1#32, 0x8b020108#32,
        0xf90033e8#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x910003e0#32, 0x8b160281#32, 0xaa1503e2#32, 0x3900fff5#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0xad4307e0#32, 0x910243f4#32, 0x3dc023e2#32, 0x52801016#32,
        0x2a1f03e1#32, 0x91010295#32, 0xad0787e0#32, 0xad4107e0#32,
        0x3d8047e2#32, 0xad4013e2#32, 0xf9407bf8#32, 0x3d8033e1#32,
        0xad0503e4#32, 0xad420fe0#32, 0x39433ff7#32, 0x3d8027e2#32,
        0x8b170280#32, 0xd24016e2#32, 0xad068fe0#32, 0xd24016f9#32,
        0x38001416#32, 0x94000000#32, 0xf1001f3f#32, 0x540001a8#32
      ] },
  { words := [
        0xad4487e0#32, 0x91010280#32, 0xd10183a1#32, 0x52800022#32,
        0xad3d07a0#32, 0xad458be0#32, 0xad3e0ba0#32, 0x94000000#32,
        0x6f00e400#32, 0xf90063ff#32, 0xad0483e0#32, 0x3d802fe0#32
      ], hasTerm := false },
  { words := [
        0xd377db08#32, 0xad4487e0#32, 0x91010280#32, 0xd10183a1#32,
        0x52800022#32, 0xaa170d08#32, 0xad3d07a0#32, 0xdac00d08#32,
        0xf90067e8#32, 0xad4583e2#32, 0xad3e03a2#32, 0x94000000#32,
        0xad4687e0#32, 0x52802009#32, 0xf9408fe8#32, 0x3902c3f6#32,
        0x9101a280#32, 0xf802937f#32, 0xd10183a1#32, 0x52800022#32,
        0x6e200800#32, 0x6e200821#32, 0xaa082528#32, 0xf802137f#32,
        0xdac00d08#32, 0xa90c23ff#32, 0xad0487e0#32, 0xad4487e0#32,
        0xad3d07a0#32, 0xad4583e2#32, 0xad3e03a2#32, 0x94000000#32,
        0x6f00e400#32, 0x39033fff#32, 0x295f23e9#32, 0xad3d03a0#32,
        0xaa098108#32, 0x92800029#32, 0xad3e03a0#32, 0x3cda03a0#32,
        0x3cdb03a1#32, 0x3cdc03a2#32, 0x3cdd03a3#32, 0xdac00d08#32,
        0x3d8033e3#32, 0x3d802fe2#32, 0x3d802be1#32, 0x3d8027e0#32,
        0xa9002269#32
      ], hasTerm := false },
  { words := [
        0xa95e4ff4#32, 0xa95d57f6#32, 0xa95c5ff8#32, 0xa95b67fa#32,
        0xa95a6ffc#32, 0xa9597bfd#32, 0x9107c3ff#32, 0xd65f03c0#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x90000003#32, 0x91000063#32,
        0x90000004#32, 0x91000084#32, 0xd10047a2#32, 0x528004c1#32,
        0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true }
]

def bug25ComputeMacCompact : CompactFn :=
  { atomId := bug25ComputeMacAtomId
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0),
      (.sym
      "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
      false, 1, 2), (.sym "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, 3,
      1), (.sym "memcpy" false, 3, 1), (.sym "memset" false, 3, 1), (.atom
      rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
      0, 3, 1)]
    relocs := [
      { offset := 0x48, kind := .call26, target := .atom
          rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0xa0, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false, addend := 0 },
      { offset := 0xcc, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x10c, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x12c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x160, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x174, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x184, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x18c, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false, addend := 0 },
      { offset := 0x1c0, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x1f0, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x20c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x23c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x250, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x260, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x294, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x2b8, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x2d4, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x308, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x31c, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x374, kind := .call26, target := .sym "memset" false, addend := 0
          },
      { offset := 0x39c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x3dc, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x42c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x494, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_365AtomId 0, addend := 0 },
      { offset := 0x498, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_365AtomId 0, addend := 0 },
      { offset := 0x49c, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_243AtomId 0, addend := 0 },
      { offset := 0x4a0, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_243AtomId 0, addend := 0 },
      { offset := 0x4a4, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId 0, addend := 0 },
      { offset := 0x4a8, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId 0, addend := 0 },
      { offset := 0x4b4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false, addend := 0 },
      { offset := 0x4b8, kind := .adrpHi21, target := .atom
          bug25ComputeMac_ro_2500Id 0, addend := 0 },
      { offset := 0x4bc, kind := .addLo12, target := .atom bug25ComputeMac_ro_2500Id
          0, addend := 0 },
      { offset := 0x4cc, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail" false, addend :=
          0 }
    ]
    blocks := bug25ComputeMacBlocks
    tail := [
      0x90000003#32, 0x91000063#32, 0x52800020#32, 0xaa1f03e1#32,
      0xaa1f03e2#32, 0x94000000#32
    ]
    hints := bug25ComputeMacHints }

def bug25ComputeMac_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %7
      .pure .sub64 [3, 0],  -- %8
      .pure .subFlags64 [4, 1],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10]  -- %11
    ],
    term := .condBr (.flags .NE 2) 5 [0, 7, 11] 1 [9, 10, 8, 5, 6, 0] }

def bug25ComputeMac_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .pure (.const32 0x20#32) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 10],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 11],  -- %16
      .pure (.allocaAddr 0 144) [],  -- %17
      .pure .zext32to64 [5],  -- %18
      .call 5 [1, 7, 0] 1,  -- %19
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure (.const64 0x90#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .sub64 [1, 0],  -- %25
      .pure .subFlags64 [2, 1]  -- %26
    ],
    term := .condBr (.flags .EQ 0) 33 [] 2 [17, 19, 12, 10, 21] }

def bug25ComputeMac_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.allocaAddr 0 144) [],  -- %7
      .pure (.const64 0x68#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 144) [],  -- %11
      .pure (.const64 0x78#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadQ 0,  -- %14
      .pure (.allocaAddr 0 144) [],  -- %15
      .pure (.const64 0x88#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadQ 0,  -- %18
      .pure (.allocaAddr 0 144) [],  -- %19
      .pure (.const64 0x58#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .loadQ 0,  -- %22
      .pure (.allocaAddr 0 0) [],  -- %23
      .pure (.const64 0x60#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storePairQ 0 15 11,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %26
      .pure (.const64 0x18#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 144) [],  -- %30
      .pure (.const64 0x28#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 0) [],  -- %34
      .pure (.const64 0x80#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %37
      .pure (.const64 0x8#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .loadQ 0,  -- %40
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x10#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .storePairQ 0 14 10,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %44
      .pure (.const64 0x38#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .loadQ 0,  -- %47
      .pure (.allocaAddr 0 144) [],  -- %48
      .pure (.const64 0x48#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .loadQ 0,  -- %51
      .pure (.allocaAddr 0 0) [],  -- %52
      .pure (.const64 0x50#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 32,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %55
      .pure (.const64 0x30#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .storePairQ 0 10 6,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %58
      .storeQ 0 18,  -- effect
      .call 1 [52] 2,  -- %59..%60
      .pure (.allocaAddr 0 0) [],  -- %61
      .pure (.const64 0x3f#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .load .B8 false false 0,  -- %64
      .pure (.const32 0x40#32) [],  -- %65
      .pure (.const64 0x0#64) [],  -- %66
      .pure .or64 [0, 6],  -- %67
      .pure (.const64 0x0#64) [],  -- %68
      .pure .or64 [0, 9],  -- %69
      .pure .zext32to64 [4],  -- %70
      .pure .zext32to64 [6],  -- %71
      .pure .sub64 [1, 0],  -- %72
      .pure .sub64 [12, 0],  -- %73
      .pure .subFlags64 [13, 1],  -- %74
      .pure .zext32to64 [10],  -- %75
      .pure .zext32to64 [11]  -- %76
    ],
    term := .condBr (.flags .CS 2) 6 [9, 7, 1, 4, 3, 75, 74, 73, 72] 3 [0, 7, 9, 75,
      74, 73, 72] }

def bug25ComputeMac_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure .add64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .call 3 [4, 2, 0] 1,  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .pure .add32 [1, 0],  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x3f#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .B8 0 3  -- effect
    ],
    term := .condBr (.neZero64 17) 11 [18, 17, 16, 15, 14, 13] 4 [16, 15, 14, 13] }

def bug25ComputeMac_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 12 [9, 8, 7, 6] }

def bug25ComputeMac_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .call 1 [0] 2,  -- %6..%7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure (.const64 0x3f#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .B8 false false 0,  -- %11
      .pure (.const32 0x40#32) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 6],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 9],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .zext32to64 [6],  -- %18
      .pure .sub64 [1, 0],  -- %19
      .pure .sub64 [12, 0],  -- %20
      .pure .subFlags64 [13, 1],  -- %21
      .pure .zext32to64 [10],  -- %22
      .pure .zext32to64 [11]  -- %23
    ],
    term := .condBr (.flags .CS 2) 15 [9, 7, 1, 4, 3, 22, 21, 20] 13 [7, 9, 0, 22,
      21, 20] }

def bug25ComputeMac_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure .trunc64to32 [9]  -- %12
    ],
    term := .condBr (.eqZero32 0) 17 [3, 1, 11, 12, 7, 6, 5] 16 [11, 9, 10, 8, 12,
      7, 6, 5] }

def bug25ComputeMac_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure .add64 [9, 8],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure .add64 [0, 9],  -- %12
      .call 3 [0, 3, 11] 1,  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x60#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .add64 [2, 0],  -- %20
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x60#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %24
      .pure (.allocaAddr 0 0) [],  -- %25
      .pure .zext32to64 [7],  -- %26
      .call 2 [2, 1, 0] 1,  -- %27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0x3f#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 29]  -- %33
    ],
    term := .jump 17 [0, 23, 33, 29, 28, 27, 26] }

def bug25ComputeMac_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 6) [6],  -- %7
      .pure (.const64 0x7fffffffffffffc0#64) [],  -- %8
      .pure .and64 [8, 0],  -- %9
      .pure (.const64 0x3f#64) [],  -- %10
      .pure .and64 [10, 0]  -- %11
    ],
    term := .condBr (.eqZero64 4) 19 [10, 2, 0, 9, 8, 7, 6, 5] 18 [10, 4, 2, 0, 9,
      8, 7, 6, 5] }

def bug25ComputeMac_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [7, 6],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 7],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x3f#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %15
      .call 3 [0, 7, 5] 1  -- %16
    ],
    term := .jump 20 [13, 12, 11, 10, 9] }

def bug25ComputeMac_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 21 [8, 7, 6] }

def bug25ComputeMac_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 34 [] 22 [2, 1, 0] }

def bug25ComputeMac_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %3
      .pure (.const64 0x3f#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .B8 false false 0,  -- %6
      .pure (.const32 0x40#32) [],  -- %7
      .pure (.const64 0x1#64) [],  -- %8
      .pure .sub64 [8, 0],  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure .zext32to64 [4],  -- %12
      .pure .zext32to64 [6],  -- %13
      .pure .sub64 [1, 0],  -- %14
      .pure .sub64 [5, 0],  -- %15
      .pure .subFlags64 [6, 1],  -- %16
      .pure .zext32to64 [10],  -- %17
      .pure .zext32to64 [11]  -- %18
    ],
    term := .condBr (.flags .CS 2) 24 [1, 9, 7, 4, 3, 16] 23 [7, 9, 0, 16] }

def bug25ComputeMac_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure .add64 [0, 6],  -- %9
      .call 3 [0, 4, 2] 1,  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x3f#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .store .B8 0 3  -- effect
    ],
    term := .jump 29 [13] }

def bug25ComputeMac_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5]  -- %6
    ],
    term := .condBr (.eqZero32 0) 26 [5, 4, 1] 25 [4, 3, 6, 2, 1] }

def bug25ComputeMac_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure .add64 [6, 5],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure .add64 [0, 6],  -- %9
      .call 3 [0, 3, 8] 1,  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x60#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [2, 0],  -- %17
      .pure (.allocaAddr 0 0) [],  -- %18
      .pure (.const64 0x60#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure .zext32to64 [7],  -- %23
      .call 2 [2, 1, 0] 1,  -- %24
      .pure (.allocaAddr 0 0) [],  -- %25
      .pure (.const64 0x3f#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 26],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 24]  -- %32
    ],
    term := .jump 26 [2, 0, 28] }

def bug25ComputeMac_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 6) [2],  -- %3
      .pure (.const64 0x7fffffffffffffc0#64) [],  -- %4
      .pure .and64 [4, 0],  -- %5
      .pure (.const64 0x3f#64) [],  -- %6
      .pure .and64 [6, 0]  -- %7
    ],
    term := .condBr (.eqZero64 4) 28 [6, 2, 0, 5] 27 [6, 4, 2, 0, 5] }

def bug25ComputeMac_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %5
      .pure (.const64 0x60#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure .add64 [2, 9],  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x60#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %15
      .call 2 [0, 5, 14] 1  -- %16
    ],
    term := .jump 28 [16, 14, 13, 12] }

def bug25ComputeMac_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [3, 2],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 3],  -- %6
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure (.const64 0x3f#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %11
      .call 3 [0, 7, 5] 1  -- %12
    ],
    term := .jump 29 [9] }

def bug25ComputeMac_ir_29 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %1
      .pure (.const64 0x60#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .loadPairQ 0,  -- %4..%5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x80#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.const32 0x80#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0xf0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storePairQ 0 12 11,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x20#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .loadPairQ 0,  -- %20..%21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure (.const64 0x110#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %25
      .loadPairQ 0,  -- %26..%27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0xf0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .X64 false true 0,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0xc0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %35
      .pure (.const64 0xa0#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .storePairQ 0 10 17,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %38
      .pure (.const64 0x40#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .loadPairQ 0,  -- %41..%42
      .pure (.allocaAddr 0 0) [],  -- %43
      .pure (.const64 0xcf#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .load .B8 false false 0,  -- %46
      .pure (.allocaAddr 0 0) [],  -- %47
      .pure (.const64 0x90#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %50
      .pure .zext32to64 [4],  -- %51
      .pure .add64 [1, 0],  -- %52
      .pure .zext32to64 [6],  -- %53
      .pure (.const64 0x3f#64) [],  -- %54
      .pure .xor64 [1, 0],  -- %55
      .pure (.allocaAddr 0 0) [],  -- %56
      .pure (.const64 0xd0#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .storePairQ 0 17 16,  -- effect
      .pure .zext32to64 [12],  -- %59
      .pure (.const64 0x3f#64) [],  -- %60
      .pure .xor64 [1, 0],  -- %61
      .pure (.const64 0x1#64) [],  -- %62
      .pure .add64 [10, 0],  -- %63
      .store .B8 11 53,  -- effect
      .pure .zext32to64 [50],  -- %64
      .call 4 [1, 0, 9] 1,  -- %65
      .pure (.const64 0x7#64) [],  -- %66
      .pure .sub64 [5, 0],  -- %67
      .pure .subFlags64 [6, 1],  -- %68
      .pure .zext32to64 [22],  -- %69
      .pure .zext32to64 [59],  -- %70
      .pure .zext32to64 [24],  -- %71
      .pure .zext32to64 [61]  -- %72
    ],
    term := .condBr (.flags .HI 4) 31 [41, 3, 2, 72] 30 [41, 1, 0, 72] }

def bug25ComputeMac_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %4
      .pure (.const64 0x90#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadPairQ 0,  -- %7..%8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.allocaAddr 0 400) [],  -- %10
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .storePairQ 0 5 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.const64 0xb0#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .loadPairQ 0,  -- %16..%17
      .pure (.allocaAddr 0 400) [],  -- %18
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 208) [],  -- %21
      .pure (.allocaAddr 0 304) [],  -- %22
      .pure .zext32to64 [13],  -- %23
      .call 2 [2, 1, 0] 1,  -- %24
      .pure (.const128 0x0#128) [],  -- %25
      .pure (.allocaAddr 0 0) [],  -- %26
      .pure (.const64 0xc0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %30
      .pure (.const64 0x90#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 7 7,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %33
      .pure (.const64 0xb0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 10  -- effect
    ],
    term := .jump 31 [35, 34, 33, 32] }

def bug25ComputeMac_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 9) [3],  -- %4
      .pure (.allocaAddr 0 0) [],  -- %5
      .pure (.const64 0x90#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .loadPairQ 0,  -- %8..%9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.shl64Imm 3) [9],  -- %11
      .pure .or64 [7, 0],  -- %12
      .pure (.allocaAddr 0 400) [],  -- %13
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .storePairQ 0 7 6,  -- effect
      .pure .rev64 [3],  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0xc8#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure (.const64 0xb0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadPairQ 0,  -- %23..%24
      .pure (.allocaAddr 0 400) [],  -- %25
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 208) [],  -- %28
      .pure (.allocaAddr 0 304) [],  -- %29
      .pure .zext32to64 [19],  -- %30
      .call 2 [2, 1, 0] 1,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0xd0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadPairQ 0,  -- %35..%36
      .pure (.const32 0x100#32) [],  -- %37
      .pure (.allocaAddr 0 0) [],  -- %38
      .pure (.const64 0x118#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .load .X64 false true 0,  -- %41
      .pure (.allocaAddr 0 0) [],  -- %42
      .pure (.const64 0xb0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .pure .trunc64to32 [42],  -- %45
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %46
      .pure (.const64 0x29#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .store .X64 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %50
      .pure (.simdTwoRegMisc true true 0#2 0#5) [15],  -- %51
      .pure (.simdTwoRegMisc true true 0#2 0#5) [15],  -- %52
      .pure .zext32to64 [15],  -- %53
      .pure (.shl64Imm 9) [12],  -- %54
      .pure .or64 [1, 0],  -- %55
      .pure (.allocaAddr 0 144) [],  -- %56
      .pure (.const64 0x21#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .pure (.const64 0x0#64) [],  -- %59
      .store .X64 1 0,  -- effect
      .pure .rev64 [4],  -- %60
      .pure (.allocaAddr 0 0) [],  -- %61
      .pure (.const64 0xc0#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .pure (.const64 0x0#64) [],  -- %64
      .storePair64 1 0 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %65
      .pure (.const64 0x90#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .storePairQ 0 16 15,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %68
      .pure (.const64 0x90#64) [],  -- %69
      .pure .add64 [1, 0],  -- %70
      .loadPairQ 0,  -- %71..%72
      .pure (.allocaAddr 0 400) [],  -- %73
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %76
      .pure (.const64 0xb0#64) [],  -- %77
      .pure .add64 [1, 0],  -- %78
      .loadPairQ 0,  -- %79..%80
      .pure (.allocaAddr 0 400) [],  -- %81
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %82
      .pure .add64 [1, 0],  -- %83
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 248) [],  -- %84
      .pure (.allocaAddr 0 304) [],  -- %85
      .pure .zext32to64 [35],  -- %86
      .call 2 [2, 1, 0] 1,  -- %87
      .pure (.const128 0x0#128) [],  -- %88
      .pure (.allocaAddr 0 0) [],  -- %89
      .pure (.const64 0xcf#64) [],  -- %90
      .pure .add64 [1, 0],  -- %91
      .pure (.const32 0x0#32) [],  -- %92
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %93
      .pure (.const64 0xf8#64) [],  -- %94
      .pure .add64 [1, 0],  -- %95
      .load .X64 false true 0,  -- %96
      .pure .trunc64to32 [0],  -- %97
      .pure (.lsr64Imm 32) [1],  -- %98
      .pure .trunc64to32 [0],  -- %99
      .pure (.allocaAddr 0 400) [],  -- %100
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %101
      .pure .add64 [1, 0],  -- %102
      .storePairQ 0 14 14,  -- effect
      .pure .zext32to64 [3],  -- %103
      .pure .zext32to64 [6],  -- %104
      .pure (.shl64Imm 32) [0],  -- %105
      .pure .or64 [2, 0],  -- %106
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %107
      .pure (.allocaAddr 0 400) [],  -- %108
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %109
      .pure .add64 [1, 0],  -- %110
      .storePairQ 0 22 22,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %111
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %112
      .pure .add64 [1, 0],  -- %113
      .loadQ 0,  -- %114
      .pure (.allocaAddr 0 400) [],  -- %115
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %116
      .pure .add64 [1, 0],  -- %117
      .loadQ 0,  -- %118
      .pure (.allocaAddr 0 400) [],  -- %119
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %120
      .pure .add64 [1, 0],  -- %121
      .loadQ 0,  -- %122
      .pure (.allocaAddr 0 400) [],  -- %123
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %124
      .pure .add64 [1, 0],  -- %125
      .loadQ 0,  -- %126
      .pure .rev64 [20],  -- %127
      .pure (.allocaAddr 0 0) [],  -- %128
      .pure (.const64 0xc0#64) [],  -- %129
      .pure .add64 [1, 0],  -- %130
      .storeQ 0 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %131
      .pure (.const64 0xb0#64) [],  -- %132
      .pure .add64 [1, 0],  -- %133
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %134
      .pure (.const64 0xa0#64) [],  -- %135
      .pure .add64 [1, 0],  -- %136
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %137
      .pure (.const64 0x90#64) [],  -- %138
      .pure .add64 [1, 0],  -- %139
      .storeQ 0 25,  -- effect
      .storePair64 136 32 12  -- effect
    ],
    term := .jump 32 [52] }

def bug25ComputeMac_ir_32 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

def bug25ComputeMacIrOverrides : List (Nat × BasicBlock) :=
  [(0, bug25ComputeMac_ir_0), (1, bug25ComputeMac_ir_1), (2, bug25ComputeMac_ir_2), (3, bug25ComputeMac_ir_3), (11, bug25ComputeMac_ir_11), (12, bug25ComputeMac_ir_12), (15, bug25ComputeMac_ir_15), (16, bug25ComputeMac_ir_16), (17, bug25ComputeMac_ir_17), (19, bug25ComputeMac_ir_19), (20, bug25ComputeMac_ir_20), (21, bug25ComputeMac_ir_21), (22, bug25ComputeMac_ir_22), (23, bug25ComputeMac_ir_23), (24, bug25ComputeMac_ir_24), (25, bug25ComputeMac_ir_25), (26, bug25ComputeMac_ir_26), (27, bug25ComputeMac_ir_27), (28, bug25ComputeMac_ir_28), (29, bug25ComputeMac_ir_29), (30, bug25ComputeMac_ir_30), (31, bug25ComputeMac_ir_31), (32, bug25ComputeMac_ir_32)]

def bug25ComputeMacAtom : CodeAtom := bug25ComputeMacCompact.atom
def bug25ComputeMacMachCFG : FnMachCFG := bug25ComputeMacCompact.machCFG
def bug25ComputeMacIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [.i64], allocas := [400]
    blocks := bug25ComputeMacCompact.irBlocks bug25ComputeMacIrOverrides }

private theorem bug25ComputeMac_meta_ok :
    checkFnCertMeta bug25ComputeMacAtom bug25ComputeMacMachCFG bug25ComputeMacHints bug25ComputeMacIR
      bug25ComputeMacCompact.chunks bug25ComputeMacCompact.tailBytes bug25ComputeMacCompact.blockOffs = true := by
  decide +kernel

private theorem bug25ComputeMac_mach_c0 :
    (((bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).drop 0).take 12).all
      bug25ComputeMacCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug25ComputeMac_lift_c0 :
    ((((bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).zipIdx 0).drop 0).take 12).all
      (bug25ComputeMacCompact.checkLiftEntryDirect bug25ComputeMacCompact.blockOffs bug25ComputeMacIrOverrides) = true := by
  decide +kernel
private theorem bug25ComputeMac_mach_c1 :
    (((bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).drop 12).take 12).all
      bug25ComputeMacCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug25ComputeMac_lift_c1 :
    ((((bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).zipIdx 0).drop 12).take 12).all
      (bug25ComputeMacCompact.checkLiftEntryDirect bug25ComputeMacCompact.blockOffs bug25ComputeMacIrOverrides) = true := by
  decide +kernel
private theorem bug25ComputeMac_mach_c2 :
    (((bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).drop 24).take 12).all
      bug25ComputeMacCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug25ComputeMac_lift_c2 :
    ((((bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).zipIdx 0).drop 24).take 12).all
      (bug25ComputeMacCompact.checkLiftEntryDirect bug25ComputeMacCompact.blockOffs bug25ComputeMacIrOverrides) = true := by
  decide +kernel

theorem bug25ComputeMac_decompiled :
    checkFnDecompiled bug25ComputeMacAtom bug25ComputeMacMachCFG bug25ComputeMacHints bug25ComputeMacIR = true := by
  refine bug25ComputeMacCompact.checkFnDecompiled_ok_direct bug25ComputeMacIR bug25ComputeMacIrOverrides rfl bug25ComputeMac_meta_ok (by decide) ?_ ?_ (by decide)
  · refine list_all_of_chunks _ _ 12 (by decide) fun k => ?_
    match k with
    | 0 => exact bug25ComputeMac_mach_c0
    | 1 => exact bug25ComputeMac_mach_c1
    | 2 => exact bug25ComputeMac_mach_c2
    | _ + 3 =>
      have hlen : (bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).length ≤ 36 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 12 (by decide) fun k => ?_
    match k with
    | 0 => exact bug25ComputeMac_lift_c0
    | 1 => exact bug25ComputeMac_lift_c1
    | 2 => exact bug25ComputeMac_lift_c2
    | _ + 3 =>
      have hlen : ((bug25ComputeMacCompact.blockOffs.zip bug25ComputeMacCompact.blocks).zipIdx 0).length ≤ 36 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug25ComputeMac_all64 : bug25ComputeMacHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp
