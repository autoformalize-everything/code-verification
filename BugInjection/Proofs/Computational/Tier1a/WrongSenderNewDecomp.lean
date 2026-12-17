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
# Canonical VDec Decompilation for `wrongSenderNew` (`WrongSenderNewDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `wrongSenderNew`, using canonical `AtomId`
`⟨"tier1a_canon", 102⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

def savedSlots_0 := savedCalleeSlots 0 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_2 : List (Loc × SymVal) :=
  ([(.gpr 26#5, .entrySp (-160)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)

def wrongSenderNewHints : FnHints :=
  { layout := {
      frameSize := 400,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 300, .slot 0 304 8, .slot 1 312 8, .slot 2
        320 8, .slot 3 328 8, .slot 4 336 8, .slot 5 344 8, .slot 6 352 8, .slot 7
        360 8, .slot 8 368 8, .slot 9 376 8, .slot 10 384 8, .slot 11 392 8],
      stackArgsBytes := 48 },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 7#5, .i64), (.stackArg 0, .i64), (.stackArg 1, .i64), (.stackArg 2, .i64), (.stackArg 3, .i64), (.stackArg 4, .i64), (.stackArg 5, .i64)],
      mkBIn (-400) symLocs_2 (g64 [4, 24, 28, 19, 27, 23, 25, 20]),
      mkBIn (-400) symLocs_2 (g64 [24, 28, 19, 27, 23, 25, 22, 20]),
      mkBIn (-400) symLocs_2 (g64 [22, 21, 24, 28, 19, 27, 23, 25, 20]),
      mkBIn (-400) ([(.gpr 8#5, .entrySp (-160)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0) (g64 [22, 0, 21, 24, 28, 19, 27, 23, 25, 20]),
      mkBIn (-400) symLocs_0 (g64 [24, 28, 19, 27, 23, 25, 22, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [19, 27, 23, 24, 25, 22, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [19, 0, 27, 23, 24, 25, 22, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [27, 23, 24, 19, 25, 28, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [27, 0, 23, 24, 19, 25, 28, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [27, 23, 24, 19, 25, 22, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [23, 24, 19, 25, 28, 22, 27, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [23, 24, 19, 25, 28, 9, 22, 27, 21, 26, 20]),
      mkBIn (-400) symLocs_0 (g64 [0, 8, 21, 25, 24, 26, 19, 28, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [23, 21, 25, 24, 26, 19, 28, 27, 20, 22]),
      mkBIn (-400) [] [],
      mkBIn (-400) [] [],
      mkBIn (-400) symLocs_0 (g64 [21, 25, 23, 24, 26, 19, 28, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [0, 23, 24, 26, 19, 28, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [23, 25, 24, 26, 19, 28, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [25, 24, 26, 19, 28, 21, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [25, 8, 24, 26, 19, 28, 21, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [24, 23, 25, 26, 19, 28, 21, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [24, 25, 23, 26, 19, 28, 21, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [23, 25, 26, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [25, 26, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [1, 26, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [1, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [19, 28, 26, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [28, 19, 26, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [21, 26, 27, 20, 22, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [26, 27, 22, 21, 20, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [26, 27, 22, 21, 20, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [27, 21, 22, 26, 20, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [22, 27, 26, 21, 20, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [21, 26, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [26, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [26, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [1, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [21, 1, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [26, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [25, 26, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [26, 21, 25, 19, 27, 20, 24, 28, 22]),
      mkBIn (-400) symLocs_0 (g64 [25, 26, 21, 19, 27, 20, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [25, 26, 1, 19, 27, 20, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [19, 27, 20, 25, 26, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [19, 27, 20, 25, 26, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [19, 0, 27, 20, 25, 26, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [27, 20, 23, 19, 25, 26, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [27, 0, 20, 23, 19, 25, 26, 24, 28, 22]),
      mkBIn (-400) symLocs_0 (g64 [20, 8, 21, 24, 25, 19, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [25, 1, 24, 19, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [24, 19, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [24, 19, 28, 21, 22, 20]),
      mkBIn (-400) savedSlots_0 (g64 [19, 28, 21, 22, 20]),
      mkBIn (-400) savedSlots_0 (g64 [28, 19, 21, 22, 20]),
      mkBIn (-400) savedSlots_0 (g64 [21, 22, 20]),
      mkBIn (-400) savedSlots_0 (g64 [22, 1, 21, 20]),
      mkBIn (-400) savedSlots_0 (g64 [21, 20]),
      mkBIn (-400) savedSlots_0 (g64 [20, 21]),
      mkBIn (-400) savedSlots_0 (g64 [27, 20, 19, 25, 26, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [20, 27, 23, 19, 25, 26, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [20, 27, 21, 23, 19, 25, 26, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [24, 19, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [19, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [28, 19, 22]),
      mkBIn (-400) savedSlots_0 (g64 [22]),
      mkBIn (-400) savedSlots_0 (g64 [22, 1]),
      mkBIn (-400) savedSlots_0 (g64 [0, 1]),
      mkBIn (-400) savedSlots_0 [],
      mkBIn (-400) symLocs_0 (g64 [24, 26, 19, 28, 21, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [25, 24, 26, 19, 28, 21, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [25, 24, 26, 19, 28, 21, 27, 20, 22]),
      mkBIn (-400) symLocs_0 (g64 [23, 26, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [1, 26, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [1, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [26, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [26, 19, 28, 21, 27, 20, 22, 24]),
      mkBIn (-400) symLocs_0 (g64 [26, 27, 22, 21, 20, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [26, 27, 22, 21, 20, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [26, 27, 22, 21, 20, 24, 19, 28]),
      mkBIn (-400) symLocs_0 (g64 [26, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [1, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [1, 21, 20, 24, 19, 28, 27, 22]),
      mkBIn (-400) symLocs_0 (g64 [26, 21, 19, 27, 20, 24, 28, 22]),
      mkBIn (-400) savedSlots_0 (g64 [19, 27, 20, 25, 26, 24, 28, 22]),
      mkBIn (-400) [] [],
      mkBIn (-400) [] [],
      mkBIn (-400) [] [],
      mkBIn (-400) [] [],
      mkBIn (-400) [] [],
      mkBIn (-400) [] [],
      mkBIn (-400) [] []
    ],
    retRegs := [] }

def wrongSenderNewAtomId : AtomId := ⟨"tier1a_canon", 102⟩

def wrongSenderNewBlocks : List CompactBlock := [
  { words := [
        0xd10643ff#32, 0xa9137bfd#32, 0xa9146ffc#32, 0xa91567fa#32,
        0xa9165ff8#32, 0xa91757f6#32, 0xa9184ff4#32, 0x9104c3fd#32,
        0xf9001fe1#32, 0xaa0803f4#32, 0x2a0703f9#32, 0xb90047e0#32,
        0x2a0603f7#32, 0xaa0503f8#32, 0xa9486fa8#32, 0xaa0203fc#32,
        0xd10103ba#32, 0xf90027e8#32, 0xa94727aa#32, 0xa9464fa8#32,
        0xa902a7ea#32, 0xf9002be8#32, 0xb4000103#32
      ] },
  { words := [
        0xa9408480#32, 0x9101a3e8#32, 0xaa0403f6#32, 0x94000000#32,
        0x3941a3f5#32, 0x71000abf#32, 0x54000061#32
      ] },
  { words := [
        0x92800015#32, 0x14000010#32
      ] },
  { words := [
        0x3cc693e0#32, 0x3d800340#32, 0x94000000#32, 0x52800240#32,
        0x52800021#32, 0x94000000#32, 0xd10103a8#32, 0xb4003ec0#32
      ] },
  { words := [
        0x3dc00100#32, 0x394062c8#32, 0xaa0003fa#32, 0x39000015#32,
        0x52800255#32, 0x3c801000#32, 0x39004408#32
      ], hasTerm := false },
  { words := [
        0xaa1803e0#32, 0xf90013fc#32, 0xf90007f8#32, 0x94000000#32,
        0xaa0103f8#32, 0xf90033e0#32, 0xb40002d3#32
      ] },
  { words := [
        0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x94000000#32,
        0xb4003ac0#32
      ] },
  { words := [
        0xf9402be1#32, 0xaa1303e2#32, 0xaa0003fc#32, 0x94000000#32,
        0xb40001db#32
      ] },
  { words := [
        0x94000000#32, 0xaa1b03e0#32, 0x52800021#32, 0x94000000#32,
        0xb4003920#32
      ] },
  { words := [
        0xf94027e1#32, 0xaa1b03e2#32, 0xaa0003f6#32, 0x94000000#32,
        0xaa1b03e9#32, 0x14000004#32
      ] },
  { words := [
        0x5280003c#32, 0xb5fffe9b#32
      ] },
  { words := [
        0x92800009#32
      ], hasTerm := false },
  { words := [
        0xf94033e8#32, 0x9101a3e0#32, 0xb90043f7#32, 0xa907cff8#32,
        0xa906a3f8#32, 0x52800028#32, 0x29195fe8#32, 0x291a67e8#32,
        0x52800248#32, 0xa908cffc#32, 0xf9002fe9#32, 0xa909dbe9#32,
        0xa90ad7fb#32, 0xa90ba3fa#32, 0x94000000#32, 0xb1000408#32,
        0x54003582#32
      ] },
  { words := [
        0x91002417#32, 0xeb0802ff#32, 0x54003523#32
      ] },
  { words := [
        0xb6f800b7#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0xaa1f03f5#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0xaa1503e0#32, 0xaa1703e1#32, 0x94000000#32
      ], words := [
        0xf9000ff5#32, 0xb90007f9#32, 0x94000000#32, 0xaa1703e0#32,
        0x52800021#32, 0x52800035#32, 0x94000000#32, 0xb4fffec0#32
      ] },
  { words := [
        0xb94047e9#32, 0x52800088#32, 0xaa0003f9#32, 0xa93a83b7#32,
        0x2a091108#32, 0x52800029#32, 0xf81b83a9#32, 0x39000008#32,
        0x9101a3e0#32, 0x94000000#32, 0xb27ff7e8#32, 0xeb08001f#32,
        0x54003308#32
      ] },
  { words := [
        0xf9400ff5#32, 0xf10006ff#32, 0x54002080#32
      ] },
  { words := [
        0x52800028#32
      ], hasTerm := false },
  { words := [
        0x52800149#32, 0x38286b29#32, 0x91000508#32, 0xd10163a1#32,
        0xaa1803e0#32, 0xf81b83a8#32, 0x94000000#32, 0xf85b83b9#32,
        0xf85a83b7#32, 0xcb1902e8#32, 0xeb08031f#32, 0x54001fe8#32
      ] },
  { words := [
        0xb4000118#32
      ] },
  { words := [
        0xf85b03a8#32, 0xf94033e1#32, 0xaa1803e2#32, 0x8b190100#32,
        0x94000000#32, 0x8b180339#32, 0xf81b83b9#32
      ], hasTerm := false },
  { words := [
        0xeb1902ff#32, 0x54002120#32
      ] },
  { words := [
        0xf85b03a8#32, 0x52800209#32, 0x9100072a#32, 0xd10163a1#32,
        0x38396909#32, 0xb94043e8#32, 0xf81b83aa#32, 0x2a0803e0#32,
        0x94000000#32, 0xf85b83a1#32, 0xf85a83a8#32, 0xeb01011f#32,
        0x54002080#32
      ] },
  { words := [
        0xb94007eb#32, 0xf85b03a8#32, 0x52800309#32, 0x9100042a#32,
        0x38216909#32, 0x2a0b03e0#32, 0xd10163a1#32, 0xf81b83aa#32,
        0x94000000#32, 0xf85b83a1#32, 0xf85a83a8#32, 0xf9000bfa#32,
        0xeb01011f#32, 0x54001fa0#32
      ] },
  { words := [
        0xf85b03a8#32, 0x52800449#32, 0x9100042a#32, 0xaa1303e0#32,
        0x38216909#32, 0xd10163a1#32, 0xf81b83aa#32, 0x94000000#32,
        0xf85b83ba#32, 0xf85a83a8#32, 0xcb1a0108#32, 0xeb08027f#32,
        0x54001ee8#32
      ] },
  { words := [
        0xb4000113#32
      ] },
  { words := [
        0xf85b03a8#32, 0xaa1c03e1#32, 0xaa1303e2#32, 0x8b1a0100#32,
        0x94000000#32, 0x8b13035a#32, 0xf81b83ba#32
      ], hasTerm := false },
  { words := [
        0xf9402fe8#32, 0xb100051f#32, 0x54000320#32
      ] },
  { words := [
        0xf85a83a8#32, 0xeb1a011f#32, 0x54001f80#32
      ] },
  { words := [
        0xf85b03a8#32, 0x9100074a#32, 0xd10163a1#32, 0xaa1b03e0#32,
        0x52800549#32, 0x383a6909#32, 0xf81b83aa#32, 0x94000000#32,
        0xf85b83ba#32, 0xf85a83a8#32, 0xcb1a0108#32, 0xeb08037f#32,
        0x54001ee8#32
      ] },
  { words := [
        0xb400011b#32
      ] },
  { words := [
        0xf85b03a8#32, 0xaa1603e1#32, 0xaa1b03e2#32, 0x8b1a0100#32,
        0x94000000#32, 0x8b1b035a#32, 0xf81b83ba#32
      ], hasTerm := false },
  { words := [
        0xb10006bf#32, 0x54000360#32
      ] },
  { words := [
        0xf85a83a8#32, 0xeb1a011f#32, 0x54001fa0#32
      ] },
  { words := [
        0xf85b03a8#32, 0x9100074a#32, 0xd10163a1#32, 0x52800240#32,
        0x52800649#32, 0x383a6909#32, 0xf81b83aa#32, 0x94000000#32,
        0xf85b83a1#32, 0xf85a83a8#32, 0xcb010108#32, 0xf100451f#32,
        0x54001f09#32
      ] },
  { words := [
        0xf9400bf5#32
      ], hasTerm := false },
  { words := [
        0xf85b03b9#32, 0x3dc002a0#32, 0x9100483a#32, 0x794022a8#32,
        0x8b010329#32, 0x3d800120#32, 0x79002128#32, 0xf81b83ba#32,
        0x14000002#32
      ] },
  { words := [
        0xf85b03b9#32
      ], hasTerm := false },
  { words := [
        0xa9430fe2#32, 0xd10103a0#32, 0xa94207e4#32, 0xaa1903e5#32,
        0xaa1a03e6#32, 0x94000000#32, 0xa97c57a8#32, 0xb100091f#32,
        0x540004c1#32
      ] },
  { words := [
        0xf85a83a8#32, 0xcb1a0108#32, 0xf1001d1f#32, 0x54001e49#32
      ] },
  { words := [
        0xf83a6b35#32, 0x9100235a#32, 0xf85a83a1#32, 0xf81b83ba#32,
        0xeb1a003f#32, 0x540000e9#32
      ] },
  { words := [
        0xaa1903e0#32, 0x52800022#32, 0xaa1a03e3#32, 0x94000000#32,
        0xaa0003f9#32, 0xb40021a0#32
      ] },
  { words := [
        0xb40006f3#32
      ] },
  { words := [
        0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x94000000#32,
        0xb4002080#32
      ] },
  { words := [
        0xf9402be1#32, 0xaa1303e2#32, 0xaa0003f7#32, 0x94000000#32,
        0xb40005fb#32
      ] },
  { words := [
        0x94000000#32, 0xaa1b03e0#32, 0x52800021#32, 0x94000000#32,
        0xb4001ce0#32
      ] },
  { words := [
        0xf94027e1#32, 0xaa1b03e2#32, 0xaa0003f5#32, 0x94000000#32,
        0x14000026#32
      ] },
  { words := [
        0xd10103a9#32, 0xf85a83a1#32, 0xa900d688#32, 0xad408520#32,
        0x92800009#32, 0xf9000289#32, 0x3c818280#32, 0x3c828281#32,
        0xb4000081#32
      ] },
  { words := [
        0xaa1903e0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xa94157f4#32, 0xb40000b8#32
      ] },
  { words := [
        0xf94033e0#32, 0xaa1803e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b3#32
      ] },
  { words := [
        0xaa1c03e0#32, 0xaa1303e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf9402fe1#32, 0xf100043f#32, 0x5400008b#32
      ] },
  { words := [
        0xaa1603e0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf10006bf#32, 0x5400060b#32
      ] },
  { words := [
        0xaa1403e0#32, 0xaa1503e1#32, 0x14000024#32
      ] },
  { words := [
        0x52800037#32, 0xb5fffa7b#32
      ] },
  { words := [
        0x52800035#32
      ], hasTerm := false },
  { words := [
        0xf94007e8#32, 0xa900569b#32, 0xa9015e9b#32, 0xad400500#32,
        0xa9026693#32, 0xa94127e8#32, 0xf9001a9a#32, 0x3c838280#32,
        0xb100053f#32, 0x52800249#32, 0x3c848281#32, 0x9a8803e8#32,
        0xa905a688#32, 0xb94043e9#32, 0xb94007e8#32, 0x290d2289#32,
        0xb94047e8#32, 0x3901c288#32, 0xb40000b8#32
      ] },
  { words := [
        0xf94033e0#32, 0xaa1803e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b3#32
      ] },
  { words := [
        0xaa1c03e0#32, 0xaa1303e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf9402fe1#32, 0xb100043f#32, 0x54000160#32
      ] },
  { words := [
        0xaa1603e0#32
      ], hasTerm := false },
  { words := [
        0x52800022#32, 0xa9584ff4#32, 0xa95757f6#32, 0xa9565ff8#32,
        0xa95567fa#32, 0xa9546ffc#32, 0xa9537bfd#32, 0x910643ff#32,
        0x14000000#32
      ] },
  { words := [
        0xa9584ff4#32, 0xa95757f6#32, 0xa9565ff8#32, 0xa95567fa#32,
        0xa9546ffc#32, 0xa9537bfd#32, 0x910643ff#32, 0xd65f03c0#32
      ] },
  { words := [
        0xd10163a0#32, 0x52800021#32, 0x52800022#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa97b23b9#32, 0x17fffef7#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1903e1#32, 0xaa1803e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83b9#32, 0xf85a83b7#32,
        0xcb1902e8#32, 0xeb08031f#32, 0x54ffdf29#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1903e1#32, 0xaa1803e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83b9#32, 0xf85a83b7#32,
        0x17fffef0#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1703e1#32, 0x52800022#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83b9#32, 0x17fffef1#32
      ] },
  { words := [
        0xd10163a0#32, 0x52800022#32, 0x52800023#32, 0x52800024#32,
        0x94000000#32, 0xf85b83a1#32, 0x17fffef7#32
      ] },
  { words := [
        0xd10163a0#32, 0x52800022#32, 0x52800023#32, 0x52800024#32,
        0x94000000#32, 0xf85b83a1#32, 0x17fffefe#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1a03e1#32, 0xaa1303e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83ba#32, 0xf85a83a8#32,
        0xcb1a0108#32, 0xeb08027f#32, 0x54ffe029#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1a03e1#32, 0xaa1303e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83ba#32, 0x17fffef9#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1a03e1#32, 0x52800022#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83ba#32, 0x17fffefe#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1a03e1#32, 0xaa1b03e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83ba#32, 0xf85a83a8#32,
        0xcb1a0108#32, 0xeb08037f#32, 0x54ffe029#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1a03e1#32, 0xaa1b03e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83ba#32, 0x17fffef9#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1a03e1#32, 0x52800022#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85b83ba#32, 0x17fffefd#32
      ] },
  { words := [
        0xd10163a0#32, 0x52800242#32, 0x52800023#32, 0x52800024#32,
        0x94000000#32, 0xf85b83a1#32, 0xf85a83a8#32, 0xf9400bf5#32,
        0xcb010108#32, 0xf100451f#32, 0x54ffe008#32
      ] },
  { words := [
        0xd10163a0#32, 0x52800242#32, 0x52800023#32, 0x52800024#32,
        0x94000000#32, 0xf85b83a1#32, 0x17fffef9#32
      ] },
  { words := [
        0xd10163a0#32, 0xaa1a03e1#32, 0x52800102#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa97b6bb9#32, 0xf83a6b35#32,
        0x9100235a#32, 0xf85a83a1#32, 0xf81b83ba#32, 0xeb1a003f#32,
        0x54ffe128#32
      ] },
  { words := [
        0x17ffff0e#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0xaa1b03e1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0xaa1303e1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0xa93c23a0#32, 0x90000000#32, 0x91000000#32, 0x90000003#32,
        0x91000063#32, 0x90000004#32, 0x91000084#32, 0xd10103a2#32,
        0x528003a1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52800241#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0xaa1303e1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true }
]

def wrongSenderNewCompact : CompactFn :=
  { atomId := wrongSenderNewAtomId
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
      (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, 4, 1), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
      0), (.sym
      "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
      false, 1, 2), (.sym
      "_RNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_string"
      false, 2, 0), (.sym "memcpy" false, 3, 1), (.atom
      rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
      0, 2, 1), (.atom
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 0), (.atom
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
      0, 7, 1), (.atom
      rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
      0, 1, 1)]
    sretSyms := [5]
    relocs := [
      { offset := 0x68, kind := .call26, target := .sym
          "_RNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_string"
          false, addend := 0 },
      { offset := 0x88, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false, addend := 0 },
      { offset := 0xd8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0xe4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xf8, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x100, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x10c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x120, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x170, kind := .call26, target := .atom
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
          0, addend := 0 },
      { offset := 0x198, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x1a4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x1b4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x1e0, kind := .call26, target := .atom
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
          0, addend := 0 },
      { offset := 0x218, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x244, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x278, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x2ac, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x2e0, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x30c, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x34c, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x378, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x3b4, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x40c, kind := .call26, target := .atom
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
          0, addend := 0 },
      { offset := 0x450, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
      { offset := 0x460, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x46c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x480, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x488, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x494, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x4a8, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x4dc, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4f4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x508, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x520, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x59c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5b0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5e4, kind := .jump26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x61c, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x63c, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x668, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x68c, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x6a8, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x6c4, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x6e4, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x710, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x730, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x750, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x77c, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x79c, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x7b8, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x7e4, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x804, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x828, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_371AtomId 0, addend := 0 },
      { offset := 0x82c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_371AtomId 0, addend := 0 },
      { offset := 0x830, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
          false, addend := 0 },
      { offset := 0x83c, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x848, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x850, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId 0, addend := 0 },
      { offset := 0x854, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId 0, addend := 0 },
      { offset := 0x858, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_250AtomId 0, addend := 0 },
      { offset := 0x85c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_250AtomId 0, addend := 0 },
      { offset := 0x860, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId 0, addend := 0 },
      { offset := 0x864, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId 0, addend := 0 },
      { offset := 0x870, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false, addend := 0 },
      { offset := 0x87c, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x888, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" false, addend := 0
          },
      { offset := 0x894, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }
    ]
    blocks := wrongSenderNewBlocks
    tail := [
      0x52800020#32, 0xaa1a03e1#32, 0x94000000#32
    ]
    hints := wrongSenderNewHints }

def wrongSenderNew_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %15
      .store .X64 0 13,  -- effect
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 16],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [10],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.allocaAddr 0 64) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [16],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 20],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 25],  -- %29
      .pure (.allocaAddr 0 68) [],  -- %30
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 36) [],  -- %31
      .storePair64 0 20 19,  -- effect
      .pure (.allocaAddr 0 76) [],  -- %32
      .store .X64 0 23,  -- effect
      .pure .zext32to64 [7],  -- %33
      .pure .zext32to64 [13],  -- %34
      .undef64,  -- %35
      .pure .zext32to64 [10],  -- %36
      .pure .zext32to64 [16]  -- %37
    ],
    term := .condBr (.eqZero64 33) 2 [10, 8, 27, 23, 4, 3, 2, 20] 1 [32, 10, 8, 27,
      23, 1, 0, 20] }

def wrongSenderNew_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.allocaAddr 0 100) [],  -- %14
      .call 5 [0, 4, 3] 0,  -- call (void)
      .pure (.allocaAddr 0 100) [],  -- %15
      .load .B8 false false 0,  -- %16
      .pure (.const32 0x2#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure .zext32to64 [3]  -- %20
    ],
    term := .condBr (.flags .NE 1) 3 [7, 0, 19, 18, 17, 16, 15, 14, 13] 2 [19, 18,
      17, 16, 15, 14, 7, 13] }

def wrongSenderNew_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 101) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 236) [],  -- %11
      .storeQ 0 1,  -- effect
      .call 3 [] 0,  -- call (void)
      .pure (.const32 0x12#32) [],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [1],  -- %14
      .pure .zext32to64 [1],  -- %15
      .call 0 [1, 0] 1  -- %16
    ],
    term := .condBr (.eqZero64 0) 90 [] 4 [16, 0, 15, 14, 13, 12, 11, 10, 9, 8] }

def wrongSenderNew_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 236) [],  -- %10
      .loadQ 0,  -- %11
      .pure (.const64 0x18#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 14],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .store .B8 16 0,  -- effect
      .pure (.const32 0x12#32) [],  -- %18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .add64 [18, 0],  -- %20
      .storeQ 0 9,  -- effect
      .pure (.const64 0x11#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .store .B8 0 8,  -- effect
      .pure .zext32to64 [4]  -- %23
    ],
    term := .jump 5 [20, 19, 18, 17, 16, 15, 23, 0, 7, 14] }

def wrongSenderNew_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.allocaAddr 0 28) [],  -- %12
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 4) [],  -- %13
      .store .X64 0 13,  -- effect
      .call 4 [2] 2,  -- %14..%15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 1],  -- %17
      .pure (.allocaAddr 0 92) [],  -- %18
      .store .X64 0 4  -- effect
    ],
    term := .condBr (.eqZero64 16) 10 [15, 14, 1, 16, 13, 12, 11, 10, 9] 6 [16, 15,
      14, 1, 13, 12, 11, 10, 9] }

def wrongSenderNew_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [2, 0] 1  -- %13
    ],
    term := .condBr (.eqZero64 0) 88 [] 7 [13, 0, 12, 11, 10, 9, 8, 7, 6, 5] }

def wrongSenderNew_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 76) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .call 6 [14, 4, 2] 1  -- %16
    ],
    term := .condBr (.eqZero64 14) 11 [13, 12, 16, 11, 1, 10, 14, 9, 8, 7] 8 [14,
      13, 12, 16, 11, 1, 9, 8, 7] }

def wrongSenderNew_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [2, 0] 1  -- %13
    ],
    term := .condBr (.eqZero64 0) 87 [] 9 [13, 0, 12, 11, 10, 9, 8, 7, 6, 5] }

def wrongSenderNew_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 68) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .call 6 [14, 4, 2] 1,  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 17]  -- %18
    ],
    term := .jump 12 [16, 15, 14, 13, 12, 0, 3, 18, 11, 10, 9] }

def wrongSenderNew_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 92) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 60) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 116) [],  -- %15
      .storePair64 0 14 13,  -- effect
      .pure (.allocaAddr 0 100) [],  -- %16
      .storePair64 0 15 4,  -- effect
      .pure (.const32 0x1#32) [],  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure (.shl64Imm 32) [0],  -- %21
      .pure .or64 [3, 0],  -- %22
      .pure (.allocaAddr 0 196) [],  -- %23
      .store .X64 0 1,  -- effect
      .pure .zext32to64 [6],  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure (.shl64Imm 32) [0],  -- %27
      .pure .or64 [3, 0],  -- %28
      .pure (.allocaAddr 0 204) [],  -- %29
      .store .X64 0 1,  -- effect
      .pure (.const32 0x12#32) [],  -- %30
      .pure (.allocaAddr 0 132) [],  -- %31
      .storePair64 0 27 29,  -- effect
      .pure (.allocaAddr 0 84) [],  -- %32
      .store .X64 0 27,  -- effect
      .pure (.allocaAddr 0 148) [],  -- %33
      .storePair64 0 28 27,  -- effect
      .pure (.allocaAddr 0 164) [],  -- %34
      .storePair64 0 27 26,  -- effect
      .pure (.allocaAddr 0 180) [],  -- %35
      .pure .zext32to64 [5],  -- %36
      .storePair64 1 27 0,  -- effect
      .pure (.allocaAddr 0 100) [],  -- %37
      .call 10 [0] 1,  -- %38
      .pure (.const64 0x1#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .pure .addFlags64 [2, 1]  -- %41
    ],
    term := .condBr (.flags .CS 0) 86 [] 13 [3, 1, 33, 38, 40, 32, 39, 37, 34, 31,
      35] }

def wrongSenderNew_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x9#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .sub64 [0, 11],  -- %13
      .pure .subFlags64 [1, 12]  -- %14
    ],
    term := .condBr (.flags .CC 0) 86 [] 14 [2, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

def wrongSenderNew_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 9 63) 17 [8, 7, 9, 6, 5, 4, 3, 2, 1, 0] 15 [] }

def wrongSenderNew_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 20) [],  -- %10
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .store .W32 1 0,  -- effect
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .zext32to64 [1],  -- %17
      .call 0 [3, 0] 1  -- %18
    ],
    term := .condBr (.eqZero64 0) 16 [] 18 [0, 16, 15, 14, 13, 12, 11, 10, 9] }

def wrongSenderNew_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 64) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const32 0x4#32) [],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.allocaAddr 0 300) [],  -- %14
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storePair64 0 15 16,  -- effect
      .pure (.shl32Imm 4) [6],  -- %17
      .pure .or32 [6, 0],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure (.allocaAddr 0 300) [],  -- %20
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .pure .zext32to64 [3],  -- %23
      .store .X64 1 0,  -- effect
      .store .B8 23 5,  -- effect
      .pure (.allocaAddr 0 100) [],  -- %24
      .call 10 [0] 1,  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure (.const64 0x7ffffffffffffffe#64) [],  -- %27
      .pure .or64 [1, 0],  -- %28
      .pure .sub64 [3, 0],  -- %29
      .pure .subFlags64 [4, 1]  -- %30
    ],
    term := .condBr (.flags .HI 0) 89 [] 19 [29, 17, 28, 27, 26, 25, 24, 23, 22] }

def wrongSenderNew_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 20) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const64 0x1#64) [],  -- %11
      .pure .sub64 [11, 0],  -- %12
      .pure .subFlags64 [12, 1]  -- %13
    ],
    term := .condBr (.flags .EQ 0) 70 [11, 10, 9, 8, 3, 7, 6, 5] 20 [12, 11, 10, 9,
      8, 3, 7, 6, 5] }

def wrongSenderNew_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 21 [10, 0, 9, 8, 7, 6, 5, 4, 3, 2] }

def wrongSenderNew_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xa#32) [],  -- %10
      .pure .add64 [10, 9],  -- %11
      .store .B8 0 1,  -- effect
      .pure (.const64 0x1#64) [],  -- %12
      .pure .add64 [11, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .pure (.allocaAddr 0 300) [],  -- %16
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .store .X64 0 5,  -- effect
      .pure (.allocaAddr 0 212) [],  -- %19
      .call 7 [4, 0] 1,  -- %20
      .pure (.allocaAddr 0 300) [],  -- %21
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.allocaAddr 0 300) [],  -- %25
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure .sub64 [0, 4],  -- %29
      .pure .sub64 [27, 0],  -- %30
      .pure .subFlags64 [28, 1]  -- %31
    ],
    term := .condBr (.flags .HI 0) 71 [7, 29, 28, 27, 26, 25, 24, 23, 22] 22 [29, 3,
      7, 28, 27, 26, 25, 24, 23, 22] }

def wrongSenderNew_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 9) 24 [8, 7, 6, 5, 4, 3, 2, 1, 0, 9] 23 [9, 7, 8, 6,
      5, 4, 3, 2, 1, 0] }

def wrongSenderNew_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %10
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 92) [],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 16],  -- %17
      .pure .add64 [4, 16],  -- %18
      .call 6 [0, 3, 1] 1,  -- %19
      .pure .add64 [18, 19],  -- %20
      .pure (.allocaAddr 0 300) [],  -- %21
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 3  -- effect
    ],
    term := .jump 24 [21, 3, 20, 19, 18, 17, 16, 15, 14, 23] }

def wrongSenderNew_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [9, 8],  -- %10
      .pure .subFlags64 [10, 9]  -- %11
    ],
    term := .condBr (.flags .EQ 0) 73 [11, 9, 8, 7, 6, 5, 4, 3, 2] 25 [10, 9, 8, 7,
      6, 5, 4, 3, 2] }

def wrongSenderNew_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %9
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const32 0x10#32) [],  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .add64 [3, 15],  -- %16
      .store .B8 0 3,  -- effect
      .pure (.allocaAddr 0 60) [],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.allocaAddr 0 300) [],  -- %19
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .store .X64 0 6,  -- effect
      .pure (.const32 0x0#32) [],  -- %22
      .pure .or32 [0, 4],  -- %23
      .pure .zext32to64 [0],  -- %24
      .pure (.allocaAddr 0 212) [],  -- %25
      .call 7 [1, 0] 1,  -- %26
      .pure (.allocaAddr 0 300) [],  -- %27
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure (.allocaAddr 0 300) [],  -- %31
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .load .X64 false true 0,  -- %34
      .pure .sub64 [0, 4],  -- %35
      .pure .subFlags64 [1, 5]  -- %36
    ],
    term := .condBr (.flags .EQ 0) 74 [6, 35, 34, 33, 32, 31, 30, 29, 28] 26 [6, 35,
      34, 33, 32, 31, 30, 29, 28] }

def wrongSenderNew_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 300) [],  -- %11
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x18#32) [],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure .add64 [3, 17],  -- %18
      .store .B8 0 3,  -- effect
      .pure (.const32 0x0#32) [],  -- %19
      .pure .or32 [0, 9],  -- %20
      .pure (.allocaAddr 0 300) [],  -- %21
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [3],  -- %24
      .pure (.allocaAddr 0 212) [],  -- %25
      .call 7 [1, 0] 1,  -- %26
      .pure (.allocaAddr 0 300) [],  -- %27
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure (.allocaAddr 0 300) [],  -- %31
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .load .X64 false true 0,  -- %34
      .pure (.allocaAddr 0 12) [],  -- %35
      .store .X64 0 34,  -- effect
      .pure .sub64 [1, 5],  -- %36
      .pure .subFlags64 [2, 6]  -- %37
    ],
    term := .condBr (.flags .EQ 0) 75 [7, 35, 34, 33, 32, 31, 30, 29] 27 [7, 35, 34,
      33, 32, 31, 30, 29] }

def wrongSenderNew_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %8
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const32 0x22#32) [],  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 14],  -- %16
      .pure .add64 [5, 16],  -- %17
      .store .B8 0 5,  -- effect
      .pure (.allocaAddr 0 300) [],  -- %18
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 212) [],  -- %21
      .call 7 [5, 0] 1,  -- %22
      .pure (.allocaAddr 0 300) [],  -- %23
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .X64 false true 0,  -- %26
      .pure (.allocaAddr 0 300) [],  -- %27
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure .sub64 [0, 4],  -- %31
      .pure .sub64 [30, 0],  -- %32
      .pure .subFlags64 [31, 1]  -- %33
    ],
    term := .condBr (.flags .HI 0) 76 [7, 32, 31, 30, 29, 28, 27, 26] 28 [32, 31, 7,
      30, 29, 28, 27, 26] }

def wrongSenderNew_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 7) 30 [4, 5, 3, 2, 1, 0, 7, 6] 29 [6, 7, 5, 4, 3, 2,
      1, 0] }

def wrongSenderNew_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %8
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure .add64 [4, 13],  -- %16
      .call 6 [0, 3, 1] 1,  -- %17
      .pure .add64 [15, 16],  -- %18
      .pure (.allocaAddr 0 300) [],  -- %19
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .store .X64 0 3  -- effect
    ],
    term := .jump 30 [18, 3, 17, 16, 15, 14, 20, 21] }

def wrongSenderNew_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 84) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .pure .addFlags64 [2, 1]  -- %12
    ],
    term := .condBr (.flags .EQ 0) 35 [12, 11, 9, 7, 6, 5, 10, 8] 31 [11, 10, 8, 12,
      9, 7, 6, 5] }

def wrongSenderNew_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %8
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .sub64 [0, 11],  -- %12
      .pure .subFlags64 [1, 12]  -- %13
    ],
    term := .condBr (.flags .EQ 0) 78 [13, 12, 11, 10, 9, 8, 7, 6] 32 [13, 12, 11,
      10, 9, 8, 7, 6] }

def wrongSenderNew_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %8
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure (.const32 0x2a#32) [],  -- %16
      .pure .add64 [5, 16],  -- %17
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 300) [],  -- %18
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 212) [],  -- %21
      .call 7 [6, 0] 1,  -- %22
      .pure (.allocaAddr 0 300) [],  -- %23
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .X64 false true 0,  -- %26
      .pure (.allocaAddr 0 300) [],  -- %27
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure .sub64 [0, 4],  -- %31
      .pure .sub64 [30, 0],  -- %32
      .pure .subFlags64 [31, 1]  -- %33
    ],
    term := .condBr (.flags .HI 0) 79 [7, 32, 31, 30, 29, 28, 27, 26] 33 [32, 30,
      31, 7, 29, 28, 27, 26] }

def wrongSenderNew_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 7) 35 [6, 4, 3, 2, 1, 0, 7, 5] 34 [5, 7, 4, 6, 3, 2,
      1, 0] }

def wrongSenderNew_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %8
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure .add64 [4, 13],  -- %16
      .call 6 [0, 3, 1] 1,  -- %17
      .pure .add64 [15, 16],  -- %18
      .pure (.allocaAddr 0 300) [],  -- %19
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .store .X64 0 3  -- effect
    ],
    term := .jump 35 [18, 3, 17, 16, 15, 14, 20, 21] }

def wrongSenderNew_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure .addFlags64 [9, 1]  -- %10
    ],
    term := .condBr (.flags .EQ 0) 40 [9, 8, 7, 6, 5, 4, 3] 36 [9, 8, 7, 6, 5, 4, 3]
      }

def wrongSenderNew_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %7
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure .sub64 [0, 10],  -- %11
      .pure .subFlags64 [1, 11]  -- %12
    ],
    term := .condBr (.flags .EQ 0) 81 [12, 11, 10, 9, 8, 7, 6] 37 [12, 11, 10, 9, 8,
      7, 6] }

def wrongSenderNew_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %7
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.const32 0x12#32) [],  -- %13
      .pure (.const32 0x32#32) [],  -- %14
      .pure .add64 [4, 14],  -- %15
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 300) [],  -- %16
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [5],  -- %19
      .pure (.allocaAddr 0 212) [],  -- %20
      .call 7 [1, 0] 1,  -- %21
      .pure (.allocaAddr 0 300) [],  -- %22
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .X64 false true 0,  -- %25
      .pure (.allocaAddr 0 300) [],  -- %26
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .X64 false true 0,  -- %29
      .pure .sub64 [0, 4],  -- %30
      .pure (.const64 0x11#64) [],  -- %31
      .pure .sub64 [1, 0],  -- %32
      .pure .subFlags64 [2, 1]  -- %33
    ],
    term := .condBr (.flags .LS 0) 82 [8, 32, 31, 30, 29, 28, 27] 38 [8, 32, 31, 30,
      29, 28, 27] }

def wrongSenderNew_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %7
      .load .X64 false true 0  -- %8
    ],
    term := .jump 39 [0, 8, 7, 6, 5, 4, 3, 2] }

def wrongSenderNew_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %8
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .loadQ 11,  -- %12
      .pure (.const64 0x12#64) [],  -- %13
      .pure .add64 [12, 0],  -- %14
      .pure (.const64 0x10#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .H16 false false 0,  -- %17
      .pure .add64 [6, 16],  -- %18
      .storeQ 0 6,  -- effect
      .pure (.const64 0x10#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .H16 0 3,  -- effect
      .pure (.allocaAddr 0 300) [],  -- %21
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 9  -- effect
    ],
    term := .jump 41 [12, 9, 21, 20, 19, 18, 17, 16] }

def wrongSenderNew_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %8
      .loadPair64 0,  -- %9..%10
      .pure (.allocaAddr 0 28) [],  -- %11
      .loadPair64 0,  -- %12..%13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 15],  -- %17
      .pure (.allocaAddr 0 236) [],  -- %18
      .call 9 [0, 5, 9, 8, 6, 3, 1] 1,  -- %19
      .pure (.allocaAddr 0 300) [],  -- %20
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadPair64 0,  -- %23..%24
      .pure (.const64 0x2#64) [],  -- %25
      .pure .add64 [2, 0],  -- %26
      .pure .addFlags64 [3, 1]  -- %27
    ],
    term := .condBr (.flags .NE 0) 50 [25, 4, 3, 24, 27, 23, 22, 20] 42 [26, 3, 27,
      23, 21, 25, 24, 22, 20] }

def wrongSenderNew_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 300) [],  -- %9
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure .sub64 [0, 12],  -- %13
      .pure (.const64 0x7#64) [],  -- %14
      .pure .sub64 [1, 0],  -- %15
      .pure .subFlags64 [2, 1]  -- %16
    ],
    term := .condBr (.flags .LS 0) 84 [16, 15, 13, 12, 11, 10, 9, 8] 43 [14, 16, 15,
      13, 12, 11, 10, 9, 8] }

def wrongSenderNew_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [8, 7],  -- %9
      .store .X64 0 7,  -- effect
      .pure (.const64 0x8#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure (.allocaAddr 0 300) [],  -- %12
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 0 300) [],  -- %16
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .store .X64 0 7,  -- effect
      .pure .sub64 [3, 7],  -- %19
      .pure .subFlags64 [4, 8]  -- %20
    ],
    term := .condBr (.flags .LS 0) 45 [17, 16, 15, 20, 9, 14, 13, 12] 44 [20, 9, 5,
      17, 16, 15, 14, 13, 12] }

def wrongSenderNew_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 7) 60 [6, 5, 7, 4, 3, 2, 1, 0] 46 [7, 6, 5, 4, 3, 2,
      1, 0] }

def wrongSenderNew_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 0 [2, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 91 [] 47 [12, 0, 11, 10, 9, 8, 7, 6, 5] }

def wrongSenderNew_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 76) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .call 6 [13, 4, 2] 1  -- %15
    ],
    term := .condBr (.eqZero64 13) 61 [12, 13, 1, 15, 11, 10, 9, 8, 7] 48 [13, 12,
      1, 15, 11, 10, 9, 8, 7] }

def wrongSenderNew_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [2, 0] 1  -- %13
    ],
    term := .condBr (.eqZero64 0) 87 [] 49 [13, 0, 12, 11, 10, 9, 8, 7, 6, 5] }

def wrongSenderNew_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 68) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .call 6 [14, 4, 2] 1  -- %16
    ],
    term := .jump 62 [14, 16, 1, 13, 12, 11, 10, 9, 8, 7] }

def wrongSenderNew_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %10
      .load .X64 false true 0,  -- %11
      .storePair64 11 10 9,  -- effect
      .pure (.const64 0x10#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .storePair64 0 12 10,  -- effect
      .loadPairQ 2,  -- %14..%15
      .pure (.const64 0x20#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .storePair64 0 13 12,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %18
      .loadPair64 0,  -- %19..%20
      .pure (.const64 0x30#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .store .X64 0 16,  -- effect
      .pure (.const64 0x38#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .storeQ 0 10,  -- effect
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [5, 0],  -- %26
      .pure .addFlags64 [6, 1],  -- %27
      .pure (.const32 0x12#32) [],  -- %28
      .pure (.const64 0x48#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .storeQ 0 15,  -- effect
      .pure (.const64 0x0#64) [],  -- %31
      .pure (.csel64 .EQ) [0, 12, 4],  -- %32
      .pure (.const64 0x58#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .pure .zext32to64 [6],  -- %35
      .storePair64 1 3 0,  -- effect
      .pure (.allocaAddr 0 60) [],  -- %36
      .load .W32 false false 0,  -- %37
      .pure (.allocaAddr 0 0) [],  -- %38
      .load .W32 false false 0,  -- %39
      .pure .zext32to64 [2],  -- %40
      .pure .zext32to64 [1],  -- %41
      .pure (.shl64Imm 32) [0],  -- %42
      .pure .or64 [2, 0],  -- %43
      .pure (.const64 0x68#64) [],  -- %44
      .pure .add64 [44, 0],  -- %45
      .store .X64 0 2,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %46
      .load .W32 false false 0,  -- %47
      .pure (.const64 0x70#64) [],  -- %48
      .pure .add64 [48, 0],  -- %49
      .store .B8 0 2  -- effect
    ],
    term := .condBr (.eqZero64 42) 64 [45, 41, 40] 63 [42, 45, 41, 40] }

def wrongSenderNew_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 92) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 64 [8, 7, 6] }

def wrongSenderNew_ir_64 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 66 [0] 65 [1, 2, 0] }

def wrongSenderNew_ir_65 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 66 [6] }

def wrongSenderNew_ir_66 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 84) [],  -- %1
      .load .X64 false true 0,  -- %2
      .pure (.const64 0x1#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .pure .addFlags64 [2, 1]  -- %5
    ],
    term := .condBr (.flags .EQ 0) 69 [] 67 [5, 3] }

def wrongSenderNew_ir_67 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2]  -- %3
    ],
    term := .jump 68 [0, 2] }

def wrongSenderNew_ir_68 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .tailCall 1 [3, 2, 0] }

def wrongSenderNewIrOverrides : List (Nat × BasicBlock) :=
  [(0, wrongSenderNew_ir_0), (1, wrongSenderNew_ir_1), (3, wrongSenderNew_ir_3), (4, wrongSenderNew_ir_4), (5, wrongSenderNew_ir_5), (6, wrongSenderNew_ir_6), (7, wrongSenderNew_ir_7), (8, wrongSenderNew_ir_8), (9, wrongSenderNew_ir_9), (12, wrongSenderNew_ir_12), (13, wrongSenderNew_ir_13), (14, wrongSenderNew_ir_14), (17, wrongSenderNew_ir_17), (18, wrongSenderNew_ir_18), (19, wrongSenderNew_ir_19), (20, wrongSenderNew_ir_20), (21, wrongSenderNew_ir_21), (22, wrongSenderNew_ir_22), (23, wrongSenderNew_ir_23), (24, wrongSenderNew_ir_24), (25, wrongSenderNew_ir_25), (26, wrongSenderNew_ir_26), (27, wrongSenderNew_ir_27), (28, wrongSenderNew_ir_28), (29, wrongSenderNew_ir_29), (30, wrongSenderNew_ir_30), (31, wrongSenderNew_ir_31), (32, wrongSenderNew_ir_32), (33, wrongSenderNew_ir_33), (34, wrongSenderNew_ir_34), (35, wrongSenderNew_ir_35), (36, wrongSenderNew_ir_36), (37, wrongSenderNew_ir_37), (38, wrongSenderNew_ir_38), (39, wrongSenderNew_ir_39), (41, wrongSenderNew_ir_41), (42, wrongSenderNew_ir_42), (43, wrongSenderNew_ir_43), (45, wrongSenderNew_ir_45), (46, wrongSenderNew_ir_46), (47, wrongSenderNew_ir_47), (48, wrongSenderNew_ir_48), (49, wrongSenderNew_ir_49), (62, wrongSenderNew_ir_62), (63, wrongSenderNew_ir_63), (64, wrongSenderNew_ir_64), (65, wrongSenderNew_ir_65), (66, wrongSenderNew_ir_66), (67, wrongSenderNew_ir_67), (68, wrongSenderNew_ir_68)]

def wrongSenderNewAtom : CodeAtom := wrongSenderNewCompact.atom
def wrongSenderNewMachCFG : FnMachCFG := wrongSenderNewCompact.machCFG
def wrongSenderNewIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [300]
    blocks := wrongSenderNewCompact.irBlocks wrongSenderNewIrOverrides }

private theorem wrongSenderNew_meta_ok :
    checkFnCertMeta wrongSenderNewAtom wrongSenderNewMachCFG wrongSenderNewHints wrongSenderNewIR
      wrongSenderNewCompact.chunks wrongSenderNewCompact.tailBytes wrongSenderNewCompact.blockOffs = true := by
  decide +kernel

private theorem wrongSenderNew_mach_c0 :
    (((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).drop 0).take 16).all
      wrongSenderNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongSenderNew_lift_c0 :
    ((((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).zipIdx 0).drop 0).take 16).all
      (wrongSenderNewCompact.checkLiftEntryDirect wrongSenderNewCompact.blockOffs wrongSenderNewIrOverrides) = true := by
  decide +kernel
private theorem wrongSenderNew_mach_c1 :
    (((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).drop 16).take 16).all
      wrongSenderNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongSenderNew_lift_c1 :
    ((((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).zipIdx 0).drop 16).take 16).all
      (wrongSenderNewCompact.checkLiftEntryDirect wrongSenderNewCompact.blockOffs wrongSenderNewIrOverrides) = true := by
  decide +kernel
private theorem wrongSenderNew_mach_c2 :
    (((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).drop 32).take 16).all
      wrongSenderNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongSenderNew_lift_c2 :
    ((((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).zipIdx 0).drop 32).take 16).all
      (wrongSenderNewCompact.checkLiftEntryDirect wrongSenderNewCompact.blockOffs wrongSenderNewIrOverrides) = true := by
  decide +kernel
private theorem wrongSenderNew_mach_c3 :
    (((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).drop 48).take 16).all
      wrongSenderNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongSenderNew_lift_c3 :
    ((((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).zipIdx 0).drop 48).take 16).all
      (wrongSenderNewCompact.checkLiftEntryDirect wrongSenderNewCompact.blockOffs wrongSenderNewIrOverrides) = true := by
  decide +kernel
private theorem wrongSenderNew_mach_c4 :
    (((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).drop 64).take 16).all
      wrongSenderNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongSenderNew_lift_c4 :
    ((((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).zipIdx 0).drop 64).take 16).all
      (wrongSenderNewCompact.checkLiftEntryDirect wrongSenderNewCompact.blockOffs wrongSenderNewIrOverrides) = true := by
  decide +kernel
private theorem wrongSenderNew_mach_c5 :
    (((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).drop 80).take 16).all
      wrongSenderNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongSenderNew_lift_c5 :
    ((((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).zipIdx 0).drop 80).take 16).all
      (wrongSenderNewCompact.checkLiftEntryDirect wrongSenderNewCompact.blockOffs wrongSenderNewIrOverrides) = true := by
  decide +kernel

theorem wrongSenderNew_decompiled :
    checkFnDecompiled wrongSenderNewAtom wrongSenderNewMachCFG wrongSenderNewHints wrongSenderNewIR = true := by
  refine wrongSenderNewCompact.checkFnDecompiled_ok_direct wrongSenderNewIR wrongSenderNewIrOverrides rfl wrongSenderNew_meta_ok (by decide) ?_ ?_ (by decide)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact wrongSenderNew_mach_c0
    | 1 => exact wrongSenderNew_mach_c1
    | 2 => exact wrongSenderNew_mach_c2
    | 3 => exact wrongSenderNew_mach_c3
    | 4 => exact wrongSenderNew_mach_c4
    | 5 => exact wrongSenderNew_mach_c5
    | _ + 6 =>
      have hlen : (wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact wrongSenderNew_lift_c0
    | 1 => exact wrongSenderNew_lift_c1
    | 2 => exact wrongSenderNew_lift_c2
    | 3 => exact wrongSenderNew_lift_c3
    | 4 => exact wrongSenderNew_lift_c4
    | 5 => exact wrongSenderNew_lift_c5
    | _ + 6 =>
      have hlen : ((wrongSenderNewCompact.blockOffs.zip wrongSenderNewCompact.blocks).zipIdx 0).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem wrongSenderNew_all64 : wrongSenderNewHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp
