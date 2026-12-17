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
# Canonical VDec Decompilation for `bug02Accept` (`Bug02AcceptDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug02Accept`, using canonical `AtomId`
`⟨"tier1a_canon", 2⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

def savedSlots_0 := savedCalleeSlots 0 [.x29, .x30, .x28, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27)] ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80))] ++ savedSlots_0)
def symLocs_2 : List (Loc × SymVal) :=
  ([(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80))] ++ savedSlots_0)

def bug02AcceptHints : FnHints :=
  { layout := {
      frameSize := 4944,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .alloca 0 8 4856, .slot 0 4864 8, .slot 1 4872 8, .slot
        2 4880 8, .pad 4888 8, .slot 3 4896 8, .slot 4 4904 8, .slot 5 4912 8, .slot
        6 4920 8, .slot 7 4928 8, .slot 8 4936 8] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [8, 0]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [0, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [21, 22, 24, 23, 20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [19]),
      mkBIn (-4944) symLocs_0 (g64 [19, 20, 0]),
      mkBIn (-4944) symLocs_1 (g64 [20, 22, 19, 21]),
      mkBIn (-4944) symLocs_1 (g64 [20, 22, 19, 21]),
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 22, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [21, 22, 24, 23, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 20, 21, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 22, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [24, 19, 23]),
      mkBIn (-4944) symLocs_0 (g64 [8, 24, 19]),
      mkBIn (-4944) symLocs_0 (g64 [24, 19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [8, 19, 23]),
      mkBIn (-4944) symLocs_0 (g64 [23, 19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [24, 19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 22, 20, 21, 24, 19]),
      mkBIn (-4944) symLocs_1 (g64 [21, 22, 24, 23, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [8, 22, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 21, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 21, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [8, 10, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [10, 20, 19, 21]),
      mkBIn (-4944) symLocs_1 (g64 [20, 9, 21, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 21, 19]),
      mkBIn (-4944) symLocs_1 (g64 [0, 19]),
      mkBIn (-4944) symLocs_2 (g64 [0, 22, 19, 20]),
      mkBIn (-4944) ([(.gpr 0#5, .entrySp (-1744)), (.gpr 1#5, .entrySp (-4912)), (.gpr 2#5, .entrySp (-176)), (.gpr 23#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27)] ++ savedSlots_0) [(.vreg 1#5, .v128), (.vreg 2#5, .v128), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-4944) ([(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27)] ++ savedSlots_0) [(.vreg 2#5, .v128), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-4944) symLocs_0 (g64 [21, 20]),
      mkBIn (-4944) symLocs_0 (g64 [19, 8]),
      mkBIn (-4944) symLocs_0 (g64 [19, 8]),
      mkBIn (-4944) symLocs_0 (g64 [8, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [9, 10, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 19]),
      mkBIn (-4944) symLocs_0 (g64 [19]),
      mkBIn (-4944) symLocs_0 (g64 [21, 9, 19, 8]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [9, 19, 8]),
      mkBIn (-4944) symLocs_0 (g64 [19, 9, 8]),
      mkBIn (-4944) symLocs_0 (g64 [1]),
      mkBIn (-4944) symLocs_0 (g64 [0, 1]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_1 (g64 [23, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 24, 20, 19]),
      mkBIn (-4944) symLocs_2 (g64 [0, 22, 19]),
      mkBIn (-4944) [] [],
      mkBIn (-4944) [] [],
      mkBIn (-4944) [] []
    ],
    retRegs := [] }

def bug02AcceptAtomId : AtomId := ⟨"tier1a_canon", 2⟩

def bug02AcceptBlocks : List CompactBlock := [
  { words := [
        0xa9bb7bfd#32, 0xf9000bfc#32, 0xa9025ff8#32, 0xa90357f6#32,
        0xa9044ff4#32, 0x910003fd#32, 0xd14007ff#32, 0xf90003ff#32,
        0xd10c03ff#32, 0xaa0003f4#32, 0x91028000#32, 0xaa0803f3#32,
        0x94000000#32, 0x36000420#32
      ] },
  { words := [
        0x94000000#32, 0x52801400#32, 0x52800021#32, 0x94000000#32,
        0xb4003220#32
      ] },
  { words := [
        0x52801408#32, 0xaa0003f5#32, 0x91020281#32, 0xa90083e8#32,
        0x910083e8#32, 0x91018280#32, 0xf9000fff#32, 0x94000000#32,
        0xa94263e8#32, 0xf9401bf7#32, 0xf100051f#32, 0x540008e0#32
      ] },
  { words := [
        0xf10286ff#32, 0x54002c02#32
      ] },
  { words := [
        0xaa1f03f6#32, 0xb4000437#32
      ] },
  { words := [
        0x8b1602a0#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32,
        0xf9000ff6#32, 0x94000000#32, 0x14000017#32
      ] },
  { words := [
        0x94000000#32, 0x52800380#32, 0x52800021#32, 0x52800034#32,
        0x94000000#32, 0xb4002e60#32
      ] },
  { words := [
        0x90000008#32, 0x91000108#32, 0xb9000274#32, 0x3dc00100#32,
        0x3cc0c101#32, 0x90000008#32, 0x3dc00102#32, 0x52800388#32,
        0xa901a260#32, 0x52800068#32, 0x3d800000#32, 0x3c80c001#32,
        0x3c808262#32, 0x3900a268#32, 0x14000136#32
      ] },
  { words := [
        0xf9000fff#32
      ], hasTerm := false },
  { words := [
        0x910083e8#32, 0x91008280#32, 0x91028281#32, 0x94000000#32,
        0xa94263e8#32, 0xf9401bf7#32, 0xf100051f#32, 0x54000340#32
      ] },
  { words := [
        0xf94007e8#32, 0xcb160108#32, 0xeb0802ff#32, 0x54002728#32
      ] },
  { words := [
        0xb4000197#32
      ] },
  { words := [
        0x8b1602a0#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32,
        0xf9000ff6#32, 0x94000000#32, 0x14000002#32
      ] },
  { words := [
        0xf9000ff6#32
      ], hasTerm := false },
  { words := [
        0x910083e8#32, 0x91018280#32, 0x91028281#32, 0x94000000#32,
        0xa94263e8#32, 0xf9401bf7#32, 0xf100051f#32, 0x54000621#32
      ] },
  { words := [
        0x12001f08#32, 0x7100051f#32, 0x5400018c#32
      ] },
  { words := [
        0x35000328#32
      ] },
  { words := [
        0x92401f17#32, 0xb2410fe8#32, 0x92401eea#32, 0xaa0a02e9#32,
        0xa900a668#32, 0xf94007e1#32, 0x52800028#32, 0xb9000268#32,
        0xb5002081#32
      ] },
  { words := [
        0x14000106#32
      ] },
  { words := [
        0x7100091f#32, 0x540002e1#32
      ] },
  { words := [
        0xd2800108#32, 0x9278dee9#32, 0x92401eea#32, 0xf2f00008#32,
        0xb2400108#32, 0xaa0a0129#32, 0xa900a668#32, 0xf94007e1#32,
        0x52800028#32, 0xb9000268#32, 0xb5001ec1#32
      ] },
  { words := [
        0x140000f8#32
      ] },
  { words := [
        0xd348ff17#32, 0xd2800108#32, 0xf2f00008#32, 0x92401eea#32,
        0xa900aa68#32, 0xf94007e1#32, 0x52800028#32, 0xb9000268#32,
        0xb5001d81#32
      ] },
  { words := [
        0x140000ee#32
      ] },
  { words := [
        0xd2800108#32, 0x92401fea#32, 0xf2f00008#32, 0xb27f0108#32,
        0xa900aa68#32, 0xf94007e1#32, 0x52800028#32, 0xb9000268#32,
        0xb5001c41#32
      ] },
  { words := [
        0x140000e4#32
      ] },
  { words := [
        0xf94007e8#32, 0xcb160108#32, 0xeb0802ff#32, 0x54001f08#32
      ] },
  { words := [
        0xb40001f7#32
      ] },
  { words := [
        0x8b1602a0#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x8b1702c8#32, 0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32,
        0xf9000fe8#32, 0x94000000#32, 0x3943a288#32, 0x7100051f#32,
        0x540000c0#32
      ] },
  { words := [
        0x1400001d#32
      ] },
  { words := [
        0xf9000ff6#32, 0x3943a288#32, 0x7100051f#32, 0x54000321#32
      ] },
  { words := [
        0x910083e8#32, 0x91042680#32, 0x91028281#32, 0x94000000#32,
        0xa942d7f6#32, 0xb94023e8#32, 0x36000128#32
      ] },
  { words := [
        0x12001ec8#32, 0x7100051f#32, 0x5400138c#32
      ] },
  { words := [
        0x350014a8#32
      ] },
  { words := [
        0x92401ed5#32, 0xb2410fe8#32, 0xaa1503e9#32, 0x140000ab#32
      ] },
  { words := [
        0x910023e0#32, 0xaa1603e1#32, 0xaa1503e2#32, 0x94000000#32,
        0xb40000b5#32
      ] },
  { words := [
        0xaa1603e0#32, 0xaa1503e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf9407288#32, 0xf940050a#32, 0xb40010ea#32
      ] },
  { words := [
        0xf9400115#32, 0x394002a8#32, 0xf100211f#32, 0x540010a1#32
      ] },
  { words := [
        0xd2800109#32, 0xf118855f#32, 0xf2f00009#32, 0x54001141#32
      ] },
  { words := [
        0xf9406e88#32, 0xf131811f#32, 0x54001381#32
      ] },
  { words := [
        0xf9406a81#32, 0x52818be2#32, 0x38401428#32, 0x390083e8#32,
        0x910083e8#32, 0xb2400100#32, 0x94000000#32, 0x394006a8#32,
        0x91000aa1#32, 0x5280c3e2#32, 0x393203e8#32, 0x913203e8#32,
        0xb2400100#32, 0x94000000#32, 0xd10183a8#32, 0x910083e0#32,
        0x913203e1#32, 0x94000000#32, 0x94000000#32, 0x52800400#32,
        0x52800021#32, 0x94000000#32, 0xb4001820#32
      ] },
  { words := [
        0xf9400ff6#32, 0xf94007f4#32, 0x910083f7#32, 0x3dc4a2e0#32,
        0x3dc4a6e1#32, 0xcb160288#32, 0xf1007d1f#32, 0xad000400#32,
        0x540014e9#32
      ] },
  { words := [
        0xf9400bf5#32, 0xad400400#32, 0x52800401#32, 0x52800022#32,
        0x8b1602a8#32, 0xad000500#32, 0x94000000#32, 0x6f00e400#32,
        0x910083e0#32, 0x910082c4#32, 0xaa1f03e1#32, 0xaa1503e3#32,
        0x3d84b6e0#32, 0x3d84b2e0#32, 0x3d84aee0#32, 0x3d84aae0#32,
        0x3d84a6e0#32, 0x3d84a2e0#32, 0x94000000#32, 0xad4386e0#32,
        0x90000008#32, 0x91000108#32, 0x913203f6#32, 0x528005c9#32,
        0x913203e0#32, 0x910083e1#32, 0xd10183a2#32, 0x3d832ee0#32,
        0xad448ae0#32, 0x3d8332e1#32, 0x52800c03#32, 0x910102d8#32,
        0xa90227e8#32, 0x3d8336e0#32, 0xad4287e0#32, 0x3d833ae2#32,
        0x3dc013e2#32, 0x3d831ee0#32
      ], hasTerm := false },
  { words := [
        0x3d8322e1#32, 0xad4387e0#32, 0x3d831ae2#32, 0x3d8326e0#32,
        0x3d832ae1#32, 0x94000000#32, 0x6f00e400#32, 0xad0103e0#32,
        0xad0203e0#32, 0x3dc00be0#32, 0x3dc00fe1#32, 0x3dc013e2#32,
        0x3dc017e3#32, 0x3d8326e3#32, 0x3d8322e2#32, 0x3d831ee1#32,
        0x3d831ae0#32, 0xb900667f#32, 0x3dc4aae2#32, 0x3dc4aee3#32,
        0x3dc4b2e4#32, 0x3dc4a6e0#32, 0x3dc4a2e1#32, 0xb900027f#32,
        0xad020fe2#32, 0x3dc4b6e2#32, 0xad0103e1#32, 0xad030be4#32,
        0x3dc013e2#32, 0x3d831ee0#32, 0x3d831ae1#32
      ], hasTerm := false },
  { words := [
        0xad4287e0#32, 0x3d832ae2#32, 0x3d832ee0#32, 0x3dc01fe0#32,
        0x3d8322e1#32, 0x3d8326e0#32, 0x3dc322e0#32, 0x3dc326e1#32,
        0x3c824260#32, 0x3dc32ae0#32, 0x3c834261#32, 0x3dc32ee1#32,
        0x3c844260#32, 0x3dc31ae0#32, 0x3c854261#32, 0x3dc31ee1#32,
        0x3c804260#32, 0x3c814261#32, 0xb40005f4#32
      ] },
  { words := [
        0xaa1503e0#32, 0xaa1403e1#32, 0x1400002a#32
      ] },
  { words := [
        0xb2410fe9#32, 0x14000020#32
      ] },
  { words := [
        0xb24117e9#32, 0x1400001e#32
      ] },
  { words := [
        0x7100091f#32, 0x540001c1#32
      ] },
  { words := [
        0xd2800108#32, 0x9278dea9#32, 0xf2f00008#32, 0xb2400108#32,
        0x1400000e#32
      ] },
  { words := [
        0x91006929#32, 0xaa0a03e8#32, 0x14000014#32
      ] },
  { words := [
        0xd2800108#32, 0xaa1f03e9#32, 0xd348fed5#32, 0xf2f00008#32,
        0x14000006#32
      ] },
  { words := [
        0xd2800108#32, 0xaa1f03f5#32, 0xaa1f03e9#32, 0xf2f00008#32,
        0xb27f0108#32
      ], hasTerm := false },
  { words := [
        0x92401eaa#32, 0xaa0a0129#32, 0xa900a668#32, 0xf94007e1#32,
        0x52800028#32, 0xb9000268#32, 0xb5000141#32
      ] },
  { words := [
        0x1400000c#32
      ] },
  { words := [
        0x91006529#32
      ], hasTerm := false },
  { words := [
        0xa900a269#32, 0x5280c408#32, 0xf9000e68#32, 0xf94007e1#32,
        0x52800028#32, 0xb9000268#32, 0xb4000081#32
      ] },
  { words := [
        0xf9400be0#32
      ], hasTerm := false },
  { words := [
        0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x914007ff#32, 0x910c03ff#32, 0xa9444ff4#32, 0xf9400bfc#32,
        0xa94357f6#32, 0xa9425ff8#32, 0xa8c57bfd#32, 0xd65f03c0#32
      ] },
  { words := [
        0x910023e0#32, 0xaa1f03e1#32, 0xaa1703e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa9415bf5#32, 0x17fffe9c#32
      ] },
  { words := [
        0x910023e0#32, 0xaa1603e1#32, 0xaa1703e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa9415bf5#32, 0x17fffec2#32
      ] },
  { words := [
        0x910023e0#32, 0xaa1603e1#32, 0xaa1703e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa9415bf5#32, 0x17ffff03#32
      ] },
  { words := [
        0xaa0003f4#32, 0x910023e0#32, 0xaa1603e1#32, 0x52800402#32,
        0x52800023#32, 0x52800024#32, 0x94000000#32, 0xaa1403e0#32,
        0xf9400ff6#32, 0xf94007f4#32, 0x17ffff50#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52801401#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52800381#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true }
]

def bug02AcceptCompact : CompactFn :=
  { atomId := bug02AcceptAtomId
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
      (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
      0), (.sym
      "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"
      false, 1, 1), (.sym
      "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
      false, 2, 0), (.sym
      "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false,
      2, 0), (.sym "memcpy" false, 3, 1), (.atom
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 0), (.atom
      rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
      0, 4, 1), (.atom
      rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 1), (.atom
      rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId
      0, 3, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, 0, 0),
      (.atom cst16_off4d0AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, 0, 0)]
    sretSyms := [4, 5]
    relocs := [
      { offset := 0x30, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"
          false, addend := 0 },
      { offset := 0x38, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x68, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0xb0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xb8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xd0, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, addend := 0 },
      { offset := 0xd4, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, addend := 0 },
      { offset := 0xe4, kind := .adrpHi21, target := .atom cst16_off4d0AtomId 0,
          addend := 0 },
      { offset := 0xe8, kind := .ldst128Lo12, target := .atom cst16_off4d0AtomId 0,
          addend := 0 },
      { offset := 0x11c, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x150, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x168, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x180, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x274, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x28c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x2bc, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x2f8, kind := .call26, target := .atom
          rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x30c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x360, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x37c, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x38c, kind := .call26, target := .sym
          "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate"
          false, addend := 0 },
      { offset := 0x390, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x39c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x3e0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x410, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x418, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x41c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x474, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5dc, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x614, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x634, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x654, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x678, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x694, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x6a0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x6ac, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" false, addend := 0
          }
    ]
    blocks := bug02AcceptBlocks
    tail := [
      0x52800020#32, 0x52800401#32, 0x94000000#32
    ]
    hints := bug02AcceptHints }

def bug02Accept_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 760) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .store .X64 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .call 3 [2] 1  -- %10
    ],
    term := .condBr (.bitZero64 0 0) 6 [1] 1 [5, 1] }

def bug02Accept_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0xa0#32) [],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [1],  -- %4
      .pure .zext32to64 [1],  -- %5
      .call 0 [1, 0] 1  -- %6
    ],
    term := .condBr (.eqZero64 0) 65 [] 2 [0, 6, 5] }

def bug02Accept_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0xa0#32) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const64 0x80#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure .zext32to64 [5],  -- %9
      .storePair64 1 0 9,  -- effect
      .pure (.const64 0x60#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure (.allocaAddr 0 16) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %14
      .call 4 [0, 3, 7] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %15
      .loadPair64 0,  -- %16..%17
      .pure (.allocaAddr 0 40) [],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .sub64 [4, 0],  -- %21
      .pure .subFlags64 [5, 1]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 15 [5, 20, 3] 3 [3, 17, 5, 21, 20] }

def bug02Accept_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xa1#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 61 [7, 5, 4, 3] 4 [7, 6, 5, 4, 3] }

def bug02Accept_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [1, 0]  -- %7
    ],
    term := .condBr (.eqZero64 7) 8 [4, 0, 3, 6] 5 [6, 0, 5, 7, 4, 3] }

def bug02Accept_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 9 [15, 7, 14, 19] }

def bug02Accept_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 4 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 15 [5, 14, 3] 10 [15, 3, 13, 5, 16, 14] }

def bug02Accept_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 62 [10, 9, 7, 6, 5] 11 [9, 10, 8, 7, 6, 5] }

def bug02Accept_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 13 [4, 1, 3, 0] 12 [3, 4, 2, 5, 1, 0] }

def bug02Accept_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 14 [15, 7, 19, 14] }

def bug02Accept_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 4 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 26 [15, 3, 14, 5, 16, 13] 15 [5, 13, 3] }

def bug02Accept_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 63 [10, 9, 7, 6, 5] 27 [9, 10, 6, 8, 7, 5] }

def bug02Accept_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 30 [4, 3, 0] 28 [2, 4, 1, 5, 3, 0] }

def bug02Accept_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0,  -- call (void)
      .pure (.const64 0xe8#64) [],  -- %20
      .pure .add64 [16, 0],  -- %21
      .load .B8 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 31 [21, 20] 29 [21, 20] }

def bug02Accept_ir_29 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .jump 37 [1, 0] }

def bug02AcceptIrOverrides : List (Nat × BasicBlock) :=
  [(0, bug02Accept_ir_0), (1, bug02Accept_ir_1), (2, bug02Accept_ir_2), (3, bug02Accept_ir_3), (4, bug02Accept_ir_4), (5, bug02Accept_ir_5), (9, bug02Accept_ir_9), (10, bug02Accept_ir_10), (11, bug02Accept_ir_11), (12, bug02Accept_ir_12), (14, bug02Accept_ir_14), (26, bug02Accept_ir_26), (27, bug02Accept_ir_27), (28, bug02Accept_ir_28), (29, bug02Accept_ir_29)]

def bug02AcceptAtom : CodeAtom := bug02AcceptCompact.atom
def bug02AcceptMachCFG : FnMachCFG := bug02AcceptCompact.machCFG
def bug02AcceptIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64]
    retTys := [], allocas := [4856]
    blocks := bug02AcceptCompact.irBlocks bug02AcceptIrOverrides }

private theorem bug02Accept_meta_ok :
    checkFnCertMeta bug02AcceptAtom bug02AcceptMachCFG bug02AcceptHints bug02AcceptIR
      bug02AcceptCompact.chunks bug02AcceptCompact.tailBytes bug02AcceptCompact.blockOffs = true := by
  decide +kernel

private theorem bug02Accept_mach_c0 :
    (((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).drop 0).take 16).all
      bug02AcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug02Accept_lift_c0 :
    ((((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug02AcceptCompact.checkLiftEntryDirect bug02AcceptCompact.blockOffs bug02AcceptIrOverrides) = true := by
  decide +kernel
private theorem bug02Accept_mach_c1 :
    (((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).drop 16).take 16).all
      bug02AcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug02Accept_lift_c1 :
    ((((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug02AcceptCompact.checkLiftEntryDirect bug02AcceptCompact.blockOffs bug02AcceptIrOverrides) = true := by
  decide +kernel
private theorem bug02Accept_mach_c2 :
    (((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).drop 32).take 16).all
      bug02AcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug02Accept_lift_c2 :
    ((((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).zipIdx 0).drop 32).take 16).all
      (bug02AcceptCompact.checkLiftEntryDirect bug02AcceptCompact.blockOffs bug02AcceptIrOverrides) = true := by
  decide +kernel
private theorem bug02Accept_mach_c3 :
    (((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).drop 48).take 16).all
      bug02AcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug02Accept_lift_c3 :
    ((((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).zipIdx 0).drop 48).take 16).all
      (bug02AcceptCompact.checkLiftEntryDirect bug02AcceptCompact.blockOffs bug02AcceptIrOverrides) = true := by
  decide +kernel
private theorem bug02Accept_mach_c4 :
    (((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).drop 64).take 16).all
      bug02AcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug02Accept_lift_c4 :
    ((((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).zipIdx 0).drop 64).take 16).all
      (bug02AcceptCompact.checkLiftEntryDirect bug02AcceptCompact.blockOffs bug02AcceptIrOverrides) = true := by
  decide +kernel

theorem bug02Accept_decompiled :
    checkFnDecompiled bug02AcceptAtom bug02AcceptMachCFG bug02AcceptHints bug02AcceptIR = true := by
  refine bug02AcceptCompact.checkFnDecompiled_ok_direct bug02AcceptIR bug02AcceptIrOverrides rfl bug02Accept_meta_ok (by decide) ?_ ?_ (by decide)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug02Accept_mach_c0
    | 1 => exact bug02Accept_mach_c1
    | 2 => exact bug02Accept_mach_c2
    | 3 => exact bug02Accept_mach_c3
    | 4 => exact bug02Accept_mach_c4
    | _ + 5 =>
      have hlen : (bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).length ≤ 80 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug02Accept_lift_c0
    | 1 => exact bug02Accept_lift_c1
    | 2 => exact bug02Accept_lift_c2
    | 3 => exact bug02Accept_lift_c3
    | 4 => exact bug02Accept_lift_c4
    | _ + 5 =>
      have hlen : ((bug02AcceptCompact.blockOffs.zip bug02AcceptCompact.blocks).zipIdx 0).length ≤ 80 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug02Accept_all64 : bug02AcceptHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp
