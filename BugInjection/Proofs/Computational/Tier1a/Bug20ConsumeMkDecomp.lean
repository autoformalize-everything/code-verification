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
# Canonical VDec Decompilation for `bug20ConsumeMk` (`Bug20ConsumeMkDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug20ConsumeMk`, using canonical `AtomId`
`⟨"tier1a_canon", 20⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

def bug20ConsumeMk_ro_2000Id : AtomId := ⟨"tier1a_ro", 2000⟩
def bug20ConsumeMk_ro_2001Id : AtomId := ⟨"tier1a_ro", 2001⟩
def bug20ConsumeMk_ro_2002Id : AtomId := ⟨"tier1a_ro", 2002⟩
def bug20ConsumeMk_ro_2003Id : AtomId := ⟨"tier1a_ro", 2003⟩
def bug20ConsumeMk_ro_2004Id : AtomId := ⟨"tier1a_ro", 2004⟩
def bug20ConsumeMk_ro_2005Id : AtomId := ⟨"tier1a_ro", 2005⟩
def bug20ConsumeMk_ro_2006Id : AtomId := ⟨"tier1a_ro", 2006⟩
def bug20ConsumeMk_ro_2007Id : AtomId := ⟨"tier1a_ro", 2007⟩
def bug20ConsumeMk_ro_2008Id : AtomId := ⟨"tier1a_ro", 2008⟩
def bug20ConsumeMk_ro_2009Id : AtomId := ⟨"tier1a_ro", 2009⟩
def bug20ConsumeMk_ro_2010Id : AtomId := ⟨"tier1a_ro", 2010⟩
def bug20ConsumeMk_ro_2011Id : AtomId := ⟨"tier1a_ro", 2011⟩
def bug20MkCloneRefId : AtomId := ⟨"tier1a_canon", 201⟩

def savedSlots_0 := savedCalleeSlots 0 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_3 : List (Loc × SymVal) :=
  ([(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)

def bug20ConsumeMkHints : FnHints :=
  { layout := {
      frameSize := 432,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 332, .slot 0 336 8, .slot 1 344 8, .slot 2
        352 8, .slot 3 360 8, .slot 4 368 8, .slot 5 376 8, .slot 6 384 8, .slot 7
        392 8, .slot 8 400 8, .slot 9 408 8, .slot 10 416 8, .slot 11 424 8] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [8, 0, 1, 2, 3, 4, 5, 6]),
      mkBIn (-432) symLocs_3 (g64 [22, 27, 3, 21]),
      mkBIn (-432) symLocs_3 (g64 [1, 20, 23, 21, 19, 22]),
      mkBIn (-432) symLocs_3 (g64 [1, 23, 21, 19, 22]),
      mkBIn (-432) symLocs_3 (g64 [8, 21, 1, 19, 9, 10, 22]),
      mkBIn (-432) symLocs_3 (g64 [1, 8, 19, 21, 10, 22]),
      mkBIn (-432) symLocs_0 (g64 [1, 21]),
      mkBIn (-432) symLocs_1 (g64 [25, 21, 1, 19, 22, 0, 24, 20, 27]),
      mkBIn (-432) symLocs_1 (g64 [0, 1, 26, 25, 19, 21, 22, 24, 20, 27, 28]),
      mkBIn (-432) symLocs_1 (g64 [26, 25, 19, 21, 22, 24, 20, 27, 28, 8]),
      mkBIn (-432) symLocs_1 (g64 [27, 22, 19, 24, 20, 23, 21, 26, 28, 25]),
      mkBIn (-432) symLocs_1 (g64 [19, 24, 20, 23, 21, 26, 28, 25, 8]),
      mkBIn (-432) symLocs_1 (g64 [20, 24, 27, 23, 21, 26, 19, 28, 22, 25]),
      mkBIn (-432) symLocs_1 (g64 [24, 27, 23, 21, 26, 19, 28, 22, 25]),
      mkBIn (-432) symLocs_1 (g64 [23, 21, 26, 19, 28, 22, 24, 25, 8]),
      mkBIn (-432) symLocs_1 (g64 [28, 9, 10, 11, 19, 17, 22, 24, 16, 15, 14, 18, 25, 8]),
      mkBIn (-432) savedSlots_0 (g64 [28, 14, 9, 10, 18, 25, 8]),
      mkBIn (-432) symLocs_0 (g64 [22, 9, 2, 4, 26, 3, 21, 27]),
      mkBIn (-432) symLocs_0 (g64 [4, 8, 21]),
      mkBIn (-432) symLocs_0 (g64 [8, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [21, 19, 0]),
      mkBIn (-432) ([(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0) (g64 [21, 9, 10, 22, 8]),
      mkBIn (-432) symLocs_1 (g64 [28]),
      mkBIn (-432) symLocs_1 (g64 [28]),
      mkBIn (-432) savedSlots_0 (g64 [28]),
      mkBIn (-432) symLocs_0 (g64 [2, 9, 26, 3, 21, 22, 27]),
      mkBIn (-432) symLocs_0 (g64 [26, 3, 21, 20, 22, 27]),
      mkBIn (-432) symLocs_0 (g64 [26, 21, 20, 22, 27]),
      mkBIn (-432) symLocs_0 (g64 [26, 3, 21, 20, 22, 27]),
      mkBIn (-432) symLocs_0 (g64 [20, 22, 27, 26]),
      mkBIn (-432) symLocs_0 (g64 [20, 19, 22, 27, 26]),
      mkBIn (-432) symLocs_0 (g64 [0, 22, 27, 19, 26, 20]),
      mkBIn (-432) symLocs_0 (g64 [1, 24, 27, 25, 23, 19, 26, 20, 22]),
      mkBIn (-432) symLocs_0 (g64 [27, 1, 25, 23, 19, 26, 20, 22]),
      mkBIn (-432) symLocs_0 (g64 [25, 27, 23, 19, 26, 20, 21, 22]),
      mkBIn (-432) symLocs_0 (g64 [24, 27, 23, 19, 26, 25, 20, 21, 22]),
      mkBIn (-432) symLocs_0 (g64 [27, 24, 23, 19, 26, 25, 20, 21, 22]),
      mkBIn (-432) symLocs_0 (g64 [25, 27, 20, 21, 19, 22]),
      mkBIn (-432) symLocs_1 (g64 [8, 1, 20, 21, 19, 22]),
      mkBIn (-432) symLocs_1 (g64 [8, 1, 27, 25, 28, 23, 26, 20, 24, 21, 19, 22]),
      mkBIn (-432) symLocs_1 (g64 [27, 25, 28, 23, 26, 20, 24, 21, 19, 22]),
      mkBIn (-432) symLocs_1 (g64 [28, 27, 25, 23, 26, 20, 24, 21, 19, 22]),
      mkBIn (-432) symLocs_1 (g64 [25, 23, 26, 20, 24, 21, 19, 22]),
      mkBIn (-432) symLocs_1 (g64 [26, 25, 23, 20, 24, 21, 19, 22]),
      mkBIn (-432) symLocs_1 (g64 [23, 20, 24, 21, 19, 22]),
      mkBIn (-432) symLocs_0 (g64 [24, 23, 20, 21, 19, 22]),
      mkBIn (-432) symLocs_0 (g64 [20, 21, 19, 22]),
      mkBIn (-432) symLocs_0 (g64 [8, 21, 20, 19, 22]),
      mkBIn (-432) symLocs_0 (g64 [20, 26, 22, 27]),
      mkBIn (-432) symLocs_0 (g64 [25, 27, 23, 19, 26, 20, 21, 22]),
      mkBIn (-432) symLocs_0 (g64 [27, 24, 23, 19, 26, 25, 20, 21, 22]),
      mkBIn (-432) symLocs_0 (g64 [20, 26, 22, 27]),
      mkBIn (-432) symLocs_0 (g64 [22, 27, 26, 20]),
      mkBIn (-432) symLocs_0 (g64 [1, 22, 26, 23, 20]),
      mkBIn (-432) symLocs_0 (g64 [0, 24, 22, 26, 23, 20]),
      mkBIn (-432) symLocs_0 (g64 [26, 24, 23, 21, 20]),
      mkBIn (-432) symLocs_0 (g64 [19, 1, 22, 21, 20]),
      mkBIn (-432) symLocs_0 (g64 [19, 22, 21, 20]),
      mkBIn (-432) ([(.gpr 28#5, .entrySp (-224))] ++ savedSlots_0) (g64 [19, 0, 20]),
      mkBIn (-432) savedSlots_0 [],
      mkBIn (-432) symLocs_1 (g64 [21, 8, 9, 1, 10, 22, 0, 25, 27, 20, 24]),
      mkBIn (-432) symLocs_1 (g64 [9, 10, 1, 0, 25, 27, 22, 20, 28, 24]),
      mkBIn (-432) symLocs_1 (g64 [10, 0, 25, 27, 1, 22, 20, 28, 24]),
      mkBIn (-432) symLocs_1 (g64 [0, 25, 27, 1, 22, 20, 24, 28]),
      mkBIn (-432) symLocs_1 (g64 [0, 1, 22, 21, 26, 19, 20, 27, 24, 28, 25]),
      mkBIn (-432) symLocs_1 (g64 [22, 21, 26, 19, 20, 27, 24, 28, 25]),
      mkBIn (-432) symLocs_1 (g64 [27, 22, 21, 26, 19, 20, 24, 28, 25]),
      mkBIn (-432) symLocs_1 (g64 [21, 26, 19, 20, 24, 28, 25]),
      mkBIn (-432) symLocs_1 (g64 [20, 24, 21, 28, 22, 25]),
      mkBIn (-432) symLocs_1 (g64 [24, 21, 28, 22, 25]),
      mkBIn (-432) symLocs_1 (g64 [23, 20, 24, 27, 21, 19, 28, 22, 25]),
      mkBIn (-432) savedSlots_0 (g64 [1, 22, 0, 20, 27, 25, 28]),
      mkBIn (-432) savedSlots_0 (g64 [1, 22, 0, 20, 27, 25, 28]),
      mkBIn (-432) savedSlots_0 (g64 [1, 22, 0, 20, 27, 25, 28]),
      mkBIn (-432) savedSlots_0 (g64 [1, 22, 0, 20, 27, 25, 28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [0, 1, 22, 20, 27, 25, 28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [22, 20, 27, 25, 28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [27, 22, 20, 25, 28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [20, 25, 28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [25, 20, 28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [1, 28, 21, 19]),
      mkBIn (-432) savedSlots_0 (g64 [28, 21, 19]),
      mkBIn (-432) symLocs_1 (g64 [23, 24, 27, 21, 19, 28, 22, 25]),
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] []
    ],
    retRegs := [] }

def bug20ConsumeMkAtomId : AtomId := ⟨"tier1a_canon", 20⟩

def bug20ConsumeMkBlocks : List CompactBlock := [
  { words := [
        0xd106c3ff#32, 0xa9157bfd#32, 0xa9166ffc#32, 0xa91767fa#32,
        0xa9185ff8#32, 0xa91957f6#32, 0xa91a4ff4#32, 0x910543fd#32,
        0xb940205a#32, 0xaa0103fb#32, 0xaa0003f6#32, 0xaa0803f5#32,
        0xd10203bc#32, 0xb9004fe3#32, 0x6b1a0069#32, 0xa9051be5#32,
        0xb90067fa#32, 0x54000cc2#32
      ] },
  { words := [
        0xa940d2d7#32, 0xaa1b03e2#32, 0x2a0303f3#32, 0xaa1703e0#32,
        0xaa1403e1#32, 0x94000000#32, 0xf100041f#32, 0x54001421#32
      ] },
  { words := [
        0xeb14003f#32, 0x54004762#32
      ] },
  { words := [
        0x52800d08#32, 0x9b085c29#32, 0xa943a929#32, 0x9b087d48#32,
        0xd101a121#32
      ], hasTerm := false },
  { words := [
        0xb4001328#32
      ] },
  { words := [
        0xb940c829#32, 0x9101a021#32, 0xd101a108#32, 0x6b13013f#32,
        0x54ffff61#32
      ] },
  { words := [
        0xd10203a0#32, 0x94000000#32, 0xa9400381#32, 0x3cc48380#32,
        0xa9415b88#32, 0xf9402f93#32, 0xf940238a#32, 0xb85e03b8#32,
        0x3d801fe0#32, 0xa942279b#32, 0xa9436794#32, 0xb40034b3#32
      ] },
  { words := [
        0xf9001bf9#32, 0xaa1503fc#32, 0x7940e3e8#32, 0x3941cbe9#32,
        0xf84733f5#32, 0xd10203aa#32, 0x3941fff9#32, 0xb847b3fa#32,
        0x781803a8#32, 0x381823a9#32, 0xf8003155#32, 0xb4000061#32
      ] },
  { words := [
        0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xaa19835a#32, 0xd3585e77#32, 0xd368feb5#32, 0xb40000b6#32
      ] },
  { words := [
        0xaa1b03e0#32, 0xaa1603e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xd358fe76#32, 0x52800033#32, 0x2a1803fb#32, 0xb40000f4#32
      ] },
  { words := [
        0xf9401be0#32, 0xaa1403e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x2a1803e8#32, 0x2a1b03f8#32
      ], hasTerm := false },
  { words := [
        0xd10203a9#32, 0xa9423bef#32, 0x294343f1#32, 0xf9400129#32,
        0xd368feeb#32, 0xaa1a62aa#32, 0xf9400bf2#32, 0x71000a7f#32,
        0x54000c60#32
      ] },
  { words := [
        0xa900ab89#32, 0x53107d69#32, 0x785783ac#32, 0x3857a3ad#32,
        0x385703aa#32, 0x29004793#32, 0x39006b89#32, 0xd360fec9#32,
        0x7900538c#32, 0xb85603ac#32, 0x3900ab8d#32, 0xb85633ad#32,
        0x39007f89#32, 0xf85683a9#32, 0xb900478c#32, 0xb804738d#32,
        0x7900338b#32, 0xb801b396#32, 0x29044398#32, 0xf802b38f#32
      ], hasTerm := false },
  { words := [
        0xf803338e#32, 0xf803b389#32, 0x39010f8a#32, 0xf804b392#32,
        0x39014f99#32, 0xb9005788#32, 0x14000159#32
      ] },
  { words := [
        0xaa1603e8#32, 0xf90037e9#32, 0xf84a0d0a#32, 0xeb09015f#32,
        0x54000e42#32
      ] },
  { words := [
        0x90000009#32, 0x2a0403f3#32, 0xf9400129#32, 0xb40004c9#32
      ] },
  { words := [
        0x910143e9#32, 0x9000000a#32, 0x9100014a#32, 0xa9072be9#32,
        0x90000009#32, 0x91000129#32, 0xa90827e8#32, 0x910193e8#32,
        0x90000009#32, 0x91000129#32, 0x9000000a#32, 0xd10047a0#32,
        0xa90927e8#32, 0x910133e8#32, 0x3dc00140#32, 0xa90a27e8#32,
        0x90000008#32, 0x91000108#32, 0x52800449#32, 0x9101c3ea#32,
        0x3d800780#32, 0xa903a788#32, 0x90000009#32, 0x91000129#32,
        0xa9052b89#32, 0x90000009#32, 0xd10203a1#32, 0x3dc00120#32,
        0xa900239f#32, 0x90000008#32, 0x3c828380#32, 0xfd400100#32,
        0x90000008#32, 0x91000108#32, 0xf9001388#32, 0xfd002780#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0x94000000#32, 0x52800480#32, 0x52800021#32, 0x94000000#32,
        0xb4003640#32
      ] },
  { words := [
        0x90000008#32, 0x91000108#32, 0x3900a2b3#32, 0xad400500#32,
        0x90000008#32, 0xad000400#32, 0x3dc00100#32, 0x528eae88#32,
        0x72acae48#32, 0xb9002008#32, 0x52800488#32, 0xa901a2a0#32,
        0x52800048#32, 0x3c8082a0#32, 0xb90002a8#32, 0x14000116#32
      ] },
  { words := [
        0xaa1503fc#32, 0x52800053#32, 0x71000a7f#32, 0x54fff3e1#32
      ] },
  { words := [
        0x90000008#32, 0xf9400108#32, 0xf1000d1f#32, 0x54000443#32
      ] },
  { words := [
        0x910143e8#32, 0x90000009#32, 0x91000129#32, 0xa90727e8#32,
        0x910133e8#32, 0x90000009#32, 0x91000129#32, 0xd10203ab#32,
        0x9000000a#32, 0xa90827e8#32, 0x90000008#32, 0x91000108#32,
        0x52800449#32, 0x3dc00140#32, 0x9101c3ea#32, 0xa903a568#32,
        0x90000009#32, 0x91000129#32, 0xa9052969#32, 0x90000009#32,
        0xd10047a0#32, 0x3d800560#32, 0x3dc00120#32, 0xd10203a1#32,
        0xa900217f#32, 0x90000008#32, 0x3c828160#32, 0xfd400100#32,
        0x90000008#32, 0x91000108#32, 0xf9001168#32, 0xfd002560#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0xd2800288#32, 0xb94067e9#32, 0xb9404fea#32, 0xf2f00008#32,
        0xb2400508#32, 0x29022b89#32, 0xf9000788#32, 0x52800048#32,
        0xb9000388#32, 0x140000e3#32
      ] },
  { words := [
        0x528c3508#32, 0xaa0203f4#32, 0x6b08013f#32, 0x54000589#32
      ] },
  { words := [
        0x90000008#32, 0xf9400108#32, 0xf1000d1f#32, 0x54000503#32
      ] },
  { words := [
        0x910143e8#32, 0x90000009#32, 0x91000129#32, 0xa90727e8#32,
        0x9101a3e8#32, 0x90000009#32, 0x91000129#32, 0x9000000a#32,
        0xd10047a0#32, 0xa90827e8#32, 0x910193e8#32, 0x90000009#32,
        0x91000129#32, 0x3dc00140#32, 0x9101c3ea#32, 0xa90927e8#32,
        0x910133e8#32, 0xd10203a1#32, 0xa90a27e8#32, 0x90000008#32,
        0x91000108#32, 0x52800449#32, 0x3d800780#32, 0xa903a788#32,
        0x90000009#32, 0x91000129#32, 0xa9052b89#32, 0x90000009#32,
        0x3dc00120#32, 0xa900239f#32, 0x90000008#32, 0x3c828380#32,
        0xfd400100#32, 0x90000008#32, 0x91000108#32, 0xf9001388#32,
        0xfd002780#32, 0x94000000#32, 0xb9404fe3#32
      ], hasTerm := false },
  { words := [
        0x6b03035f#32, 0xf90017f5#32, 0x54000e02#32
      ] },
  { words := [
        0x90000008#32, 0x52800033#32, 0x3dc00100#32, 0x3d800fe0#32
      ], hasTerm := false },
  { words := [
        0xd10203a0#32, 0x9101c3e3#32, 0xaa1403e1#32, 0x52800402#32,
        0x52800024#32, 0x3901c3f3#32, 0x94000000#32, 0x94000000#32,
        0x52800400#32, 0x52800021#32, 0x94000000#32, 0xb40023a0#32
      ] },
  { words := [
        0xad400780#32, 0xaa0003f7#32, 0xa940e2d9#32, 0xaa1b03e2#32,
        0xad000400#32, 0xaa1903e0#32, 0xaa1803e1#32, 0x94000000#32,
        0xf100041f#32, 0x540020e1#32
      ] },
  { words := [
        0xeb18003f#32, 0x540022e2#32
      ] },
  { words := [
        0x52800d08#32, 0xaa1b03f5#32, 0x9b086439#32, 0xf940233b#32,
        0xf9401b28#32, 0xeb08037f#32, 0x54000900#32
      ] },
  { words := [
        0xf9401f38#32, 0xb40000db#32
      ] },
  { words := [
        0x52800d08#32, 0x9101a300#32, 0xaa1803e1#32, 0x9b087f62#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0x3dc00fe0#32, 0x52800408#32, 0xf11f3f7f#32, 0xa9052317#32,
        0x91000768#32, 0xa9004f1f#32, 0xa9017f1f#32, 0xa9027f13#32,
        0xa9034f1f#32, 0x3d801300#32, 0xb900631a#32, 0xf9002328#32,
        0x540003e9#32
      ] },
  { words := [
        0xf9401f28#32, 0x52800d09#32, 0xf900233b#32, 0x9b092368#32,
        0xf9400101#32, 0xb100043f#32, 0x54000300#32
      ] },
  { words := [
        0xa941f11b#32, 0xa9436919#32, 0xa944e117#32, 0xb4000081#32
      ] },
  { words := [
        0xf9400500#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000bb#32
      ] },
  { words := [
        0xaa1c03e0#32, 0xaa1b03e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b9#32
      ] },
  { words := [
        0xaa1a03e0#32, 0xaa1903e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xd10203bc#32, 0xb40000b7#32
      ] },
  { words := [
        0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x52800048#32, 0xd10203a0#32, 0x9101c3e3#32, 0xaa1403e1#32,
        0x52800402#32, 0x52800024#32, 0x3901c3e8#32, 0x94000000#32,
        0xb9402288#32, 0x3100051f#32, 0x54001a00#32
      ] },
  { words := [
        0xad400780#32, 0x1100051a#32, 0xb9404fe9#32, 0xaa1503fb#32,
        0xb900229a#32, 0x6b09035f#32, 0xad0387e0#32, 0xad000680#32,
        0x54fff383#32
      ] },
  { words := [
        0x14000006#32
      ] },
  { words := [
        0x9100c320#32, 0x94000000#32, 0xf9401f38#32, 0xb5fff71b#32
      ] },
  { words := [
        0x17ffffbc#32
      ] },
  { words := [
        0x52800048#32, 0xd10203a0#32, 0x9101c3e3#32, 0xaa1403e1#32,
        0x52800402#32, 0x52800024#32, 0x3901c3e8#32, 0x94000000#32,
        0x3100075f#32, 0x540016e0#32
      ] },
  { words := [
        0xa940dad7#32, 0xaa1b03e2#32, 0xad400780#32, 0xaa1703e0#32,
        0xaa1603e1#32, 0xad0387e0#32, 0x94000000#32, 0xf100041f#32,
        0x540014a1#32
      ] },
  { words := [
        0xaa0103f8#32, 0x94000000#32, 0x52800400#32, 0x52800021#32,
        0x94000000#32, 0xb40014a0#32
      ] },
  { words := [
        0xad4387e0#32, 0xaa0003f5#32, 0xeb16031f#32, 0xad000400#32,
        0x54001662#32
      ] },
  { words := [
        0x52800d08#32, 0x11000756#32, 0x9b085f13#32, 0xf9402661#32,
        0xf100043f#32, 0x5400008b#32
      ] },
  { words := [
        0xf9402a60#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x52800408#32, 0xb9006276#32, 0xd10203a0#32, 0xa904d668#32,
        0x9101c3e3#32, 0xaa1403e1#32, 0xf9002e68#32, 0x52800033#32,
        0x52800402#32, 0x52800024#32, 0x3901c3f3#32, 0x94000000#32,
        0xb9402294#32, 0x94000000#32, 0x52800400#32, 0x52800021#32,
        0x94000000#32, 0xb40010a0#32
      ] },
  { words := [
        0xad400780#32, 0x52800408#32, 0xf94017e9#32, 0xb9000133#32,
        0xad000400#32, 0xa9008128#32, 0xf9000d28#32, 0xb9002134#32
      ], hasTerm := false },
  { words := [
        0xa95a4ff4#32, 0xa95957f6#32, 0xa9585ff8#32, 0xa95767fa#32,
        0xa9566ffc#32, 0xa9557bfd#32, 0x9106c3ff#32, 0xd65f03c0#32
      ] },
  { words := [
        0xaa1503fc#32, 0xf100811f#32, 0x54000801#32
      ] },
  { words := [
        0xf100813f#32, 0x54000841#32
      ] },
  { words := [
        0xf100415f#32, 0x54000881#32
      ] },
  { words := [
        0xf840f00a#32, 0xb9400328#32, 0xb8403329#32, 0xf840f36b#32,
        0xf8407013#32, 0xf9001bf9#32, 0xf90007ea#32, 0x79400b6a#32,
        0x39406c1a#32, 0xb81603a8#32, 0xb9401c08#32, 0xb8417015#32,
        0xb81633a9#32, 0x39401809#32, 0x781783aa#32, 0xf840736a#32,
        0xb90007e8#32, 0x39401b68#32, 0xa9022fea#32, 0xb940036b#32,
        0xb940000a#32, 0x381823a9#32, 0xf8407329#32, 0x39403f39#32,
        0x3817a3a8#32, 0x79400808#32, 0xf9000be9#32, 0xd10203a9#32,
        0x781803a8#32, 0xf8417368#32, 0xf8003133#32, 0x39407f69#32,
        0x29032fea#32, 0xf81683a8#32, 0x381703a9#32, 0xb4000061#32
      ] },
  { words := [
        0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b6#32
      ] },
  { words := [
        0xaa1b03e0#32, 0xaa1603e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xaa1a82b6#32, 0xd368fe75#32, 0xb40000b4#32
      ] },
  { words := [
        0xf9401be0#32, 0xaa1403e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf9403bf4#32, 0xf94007f7#32, 0x2a1f03f3#32, 0xb94007fb#32,
        0xb4000534#32
      ] },
  { words := [
        0xf9403fe8#32, 0xaa1703fa#32, 0xf9001be8#32, 0x17fffe35#32
      ] },
  { words := [
        0x90000013#32, 0x91000273#32, 0x52800355#32, 0x14000008#32
      ] },
  { words := [
        0x90000013#32, 0x91000273#32, 0x528002f5#32, 0x14000004#32
      ] },
  { words := [
        0x90000013#32, 0x91000273#32, 0x52800255#32
      ], hasTerm := false },
  { words := [
        0xb4000061#32
      ] },
  { words := [
        0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b6#32
      ] },
  { words := [
        0xaa1b03e0#32, 0xaa1603e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b4#32
      ] },
  { words := [
        0xaa1903e0#32, 0xaa1403e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf9403be1#32, 0xb4000081#32
      ] },
  { words := [
        0xf9403fe0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xd2800288#32, 0xf9000f95#32, 0xf2f00008#32, 0xa900cf88#32,
        0x52800048#32, 0xb9000388#32, 0x17ffff93#32
      ] },
  { words := [
        0xaa1703fa#32, 0x17fffe13#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x90000002#32, 0x91000042#32,
        0x528005e1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x90000002#32, 0x91000042#32,
        0x52800681#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52800401#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000002#32, 0x91000042#32, 0xaa0103e0#32, 0xaa1803e1#32,
        0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000002#32, 0x91000042#32, 0xaa0103e0#32, 0xaa1403e1#32,
        0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52800481#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true }
]

def bug20ConsumeMkCompact : CompactFn :=
  { atomId := bug20ConsumeMkAtomId
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
      (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
      0), (.sym
      "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
      false, 2, 1), (.sym "memmove" false, 3, 1), (.atom
      rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
      0, 3, 2), (.atom
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
      0, 1, 0), (.atom
      rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0, 5, 1),
      (.atom bug20MkCloneRefId 0, 2, 1), (.sym
      "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom
      rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
      0, 0, 0), (.sym
      "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, 0, 0),
      (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
      0, 0), (.atom cst16_off150AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, 0, 0), (.atom
      str1_1_off778AtomId 0, 0, 0), (.atom cst16_off180AtomId 0, 0, 0), (.atom
      cst8_off28AtomId 0, 0, 0), (.atom str1_1_off4dAtomId 0, 0, 0), (.atom
      bug20ConsumeMk_ro_2003Id 0, 0, 0), (.atom cst16_off190AtomId 0, 0, 0), (.atom
      str1_1_off5d4AtomId 0, 0, 0), (.atom cst16_off160AtomId 0, 0, 0), (.atom
      cst8_off30AtomId 0, 0, 0), (.atom str1_1_off742AtomId 0, 0, 0), (.atom
      cst8_off20AtomId 0, 0, 0), (.atom cst16_off170AtomId 0, 0, 0), (.atom
      bug20ConsumeMk_ro_2005Id 0, 0, 0), (.atom bug20ConsumeMk_ro_2006Id 0, 0, 0),
      (.atom bug20ConsumeMk_ro_2007Id 0, 0, 0)]
    relocs := [
      { offset := 0x5c, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0xa0, kind := .call26, target := .atom bug20MkCloneRefId 0, addend :=
          0 },
      { offset := 0x100, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x120, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x140, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1f0, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x1f8, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x204, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x208, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x210, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x214, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x220, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x224, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x228, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x238, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x240, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x244, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x258, kind := .adrpHi21, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x25c, kind := .addLo12, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x264, kind := .adrpHi21, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x26c, kind := .ldst128Lo12, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x274, kind := .adrpHi21, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x27c, kind := .ldst64Lo12, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x280, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x284, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x290, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x294, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x2a0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x2a8, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2003Id
          0, addend := 0 },
      { offset := 0x2ac, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2003Id
          0, addend := 0 },
      { offset := 0x2b8, kind := .adrpHi21, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x2c0, kind := .ldst128Lo12, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x2f8, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x2fc, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x30c, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x310, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x31c, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x320, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x328, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x330, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x334, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x33c, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x348, kind := .adrpHi21, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x34c, kind := .addLo12, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x354, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x360, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x36c, kind := .adrpHi21, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x374, kind := .ldst64Lo12, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x378, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x37c, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x388, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x3c4, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x3c8, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x3d8, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x3dc, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x3e8, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x3ec, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x3f0, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x400, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x404, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x408, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x420, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x424, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x434, kind := .adrpHi21, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x438, kind := .addLo12, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x440, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x444, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x44c, kind := .adrpHi21, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x454, kind := .ldst64Lo12, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x458, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x45c, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x468, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x47c, kind := .adrpHi21, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x484, kind := .ldst128Lo12, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x4a4, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x4a8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x4b4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x4d8, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x520, kind := .call26, target := .sym "memmove" false, addend :=
          0 },
      { offset := 0x58c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5a0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5b4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5cc, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5ec, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x628, kind := .call26, target := .atom
          rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
          0, addend := 0 },
      { offset := 0x654, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x678, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x688, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x694, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x6d0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x700, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x708, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x714, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x80c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x820, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x83c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x864, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2005Id 0, addend := 0 },
      { offset := 0x868, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2005Id 0, addend := 0 },
      { offset := 0x874, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2006Id 0, addend := 0 },
      { offset := 0x878, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2006Id 0, addend := 0 },
      { offset := 0x884, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2007Id 0, addend := 0 },
      { offset := 0x888, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2007Id 0, addend := 0 },
      { offset := 0x898, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8ac, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8c0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8d4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8fc, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2001Id
          0, addend := 0 },
      { offset := 0x900, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2001Id
          0, addend := 0 },
      { offset := 0x904, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2008Id
          0, addend := 0 },
      { offset := 0x908, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2008Id
          0, addend := 0 },
      { offset := 0x910, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x914, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2009Id
          0, addend := 0 },
      { offset := 0x918, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2009Id
          0, addend := 0 },
      { offset := 0x91c, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2010Id
          0, addend := 0 },
      { offset := 0x920, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2010Id
          0, addend := 0 },
      { offset := 0x928, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x934, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x938, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2011Id 0, addend := 0 },
      { offset := 0x93c, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2011Id 0, addend := 0 },
      { offset := 0x940, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
          false, addend := 0 },
      { offset := 0x944, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2002Id
          0, addend := 0 },
      { offset := 0x948, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2002Id
          0, addend := 0 },
      { offset := 0x954, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x958, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2000Id
          0, addend := 0 },
      { offset := 0x95c, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2000Id
          0, addend := 0 },
      { offset := 0x968, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x974, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x978, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2004Id
          0, addend := 0 },
      { offset := 0x97c, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2004Id
          0, addend := 0 },
      { offset := 0x988, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 }
    ]
    blocks := bug20ConsumeMkBlocks
    tail := [
      0x90000002#32, 0x91000042#32, 0xaa1803e0#32, 0xaa1603e1#32,
      0x94000000#32
    ]
    hints := bug20ConsumeMkHints }

def bug20ConsumeMk_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [5, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 15],  -- %16
      .pure (.allocaAddr 0 72) [],  -- %17
      .pure .trunc64to32 [13],  -- %18
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [14],  -- %19
      .pure .sub32 [0, 9],  -- %20
      .pure .subFlags32 [1, 10],  -- %21
      .pure (.allocaAddr 0 76) [],  -- %22
      .storePair64 0 16 15,  -- effect
      .pure (.allocaAddr 0 96) [],  -- %23
      .store .W32 0 13,  -- effect
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [14]  -- %25
    ],
    term := .condBr (.flags .CS 4) 17 [11, 1, 22, 20, 0, 21, 9, 13] 1 [11, 13, 21,
      9] }

def bug20ConsumeMk_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .loadPair64 0,  -- %6..%7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 7],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 8],  -- %16
      .call 5 [2, 0, 7] 2,  -- %17..%18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .sub64 [2, 0],  -- %20
      .pure .subFlags64 [3, 1],  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .undef64,  -- %24
      .pure .zext32to64 [12]  -- %25
    ],
    term := .condBr (.flags .NE 4) 22 [22, 3, 2, 25, 1] 2 [7, 18, 19, 22, 0, 25] }

def bug20ConsumeMk_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [5, 4],  -- %6
      .pure .subFlags64 [6, 5]  -- %7
    ],
    term := .condBr (.flags .CS 0) 90 [] 3 [7, 5, 4, 3, 2] }

def bug20ConsumeMk_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .madd64 [6, 0, 5],  -- %7
      .pure (.const64 0x38#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure .zext32to64 [6],  -- %12
      .pure .mul64 [1, 0],  -- %13
      .pure (.const64 0x68#64) [],  -- %14
      .pure .sub64 [4, 0]  -- %15
    ],
    term := .jump 4 [2, 13, 0, 12, 5, 4, 11] }

def bug20ConsumeMk_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 22 [5, 2, 1, 0, 6] 5 [4, 6, 3, 5, 1, 0] }

def bug20ConsumeMk_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const64 0x68#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure (.const64 0x68#64) [],  -- %11
      .pure .sub64 [10, 0],  -- %12
      .pure .trunc64to32 [10],  -- %13
      .pure .sub32 [5, 0],  -- %14
      .pure .subFlags32 [6, 1],  -- %15
      .pure .zext32to64 [7]  -- %16
    ],
    term := .condBr (.flags .NE 1) 4 [4, 13, 6, 14, 0, 12, 11] 6 [6, 13] }

def bug20ConsumeMk_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 204) [],  -- %2
      .call 8 [0, 2] 1,  -- %3
      .pure (.allocaAddr 0 204) [],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.allocaAddr 0 204) [],  -- %7
      .pure (.const64 0x48#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 204) [],  -- %11
      .pure (.const64 0x10#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadPair64 0,  -- %14..%15
      .pure (.allocaAddr 0 204) [],  -- %16
      .pure (.const64 0x58#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.allocaAddr 0 204) [],  -- %20
      .pure (.const64 0x40#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.allocaAddr 0 332) [],  -- %24
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 108) [],  -- %28
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %29
      .pure (.const64 0x20#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .loadPair64 0,  -- %32..%33
      .pure (.allocaAddr 0 204) [],  -- %34
      .pure (.const64 0x30#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .loadPair64 0,  -- %37..%38
      .pure .zext32to64 [11],  -- %39
      .pure .zext32to64 [12]  -- %40
    ],
    term := .condBr (.eqZero64 21) 61 [39, 26, 7, 35, 17, 25, 34, 2, 8, 3, 1] 7 [2,
      39, 35, 21, 25, 34, 0, 3, 8] }

def bug20ConsumeMk_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %9
      .store .X64 0 9,  -- effect
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.allocaAddr 0 108) [],  -- %12
      .load .H16 false false 0,  -- %13
      .pure (.allocaAddr 0 110) [],  -- %14
      .load .B8 false false 0,  -- %15
      .pure (.allocaAddr 0 111) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.allocaAddr 0 123) [],  -- %18
      .load .B8 false false 0,  -- %19
      .pure (.allocaAddr 0 119) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.allocaAddr 0 332) [],  -- %22
      .pure (.const64 0xffffffffffffff80#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .H16 0 11,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %25
      .pure (.const64 0xffffffffffffff82#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .B8 0 12,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %28
      .pure (.const64 0x3#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .X64 0 13,  -- effect
      .pure .zext32to64 [9],  -- %31
      .pure .zext32to64 [12],  -- %32
      .pure .zext32to64 [19],  -- %33
      .pure .zext32to64 [12],  -- %34
      .pure .zext32to64 [15]  -- %35
    ],
    term := .condBr (.eqZero64 33) 9 [4, 3, 32, 18, 31, 29, 28, 27, 24, 2] 8 [30,
      33, 1, 0, 32, 18, 31, 29, 28, 27, 24] }

def bug20ConsumeMk_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 32) [8],  -- %10
      .pure .or64 [10, 0],  -- %11
      .pure (.shl64Imm 40) [9],  -- %12
      .pure (.lsr64Imm 40) [9]  -- %13
    ],
    term := .condBr (.eqZero64 9) 11 [11, 8, 7, 1, 0, 2, 5, 12, 4] 10 [6, 9, 11, 8,
      7, 1, 0, 2, 5, 12] }

def bug20ConsumeMk_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 24) [8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [3],  -- %14
      .pure .zext32to64 [1],  -- %15
      .pure .zext32to64 [5]  -- %16
    ],
    term := .condBr (.eqZero64 14) 14 [13, 12, 11, 2, 10, 7, 15, 9, 8] 12 [14, 15,
      1, 13, 12, 11, 0, 10, 7, 9] }

def bug20ConsumeMk_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 20) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.lsr64Imm 32) [1],  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.allocaAddr 0 204) [],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.lsr64Imm 40) [18],  -- %19
      .pure (.shl64Imm 24) [17],  -- %20
      .pure .or64 [19, 0],  -- %21
      .pure (.allocaAddr 0 12) [],  -- %22
      .load .X64 false true 0,  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure (.const32 0x2#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1],  -- %27
      .pure .zext32to64 [13],  -- %28
      .pure .zext32to64 [12]  -- %29
    ],
    term := .condBr (.flags .EQ 2) 23 [25] 15 [25, 11, 8, 10, 26, 1, 24, 23, 0, 19,
      18, 6, 22, 21] }

def bug20ConsumeMk_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 0 14 13,  -- effect
      .pure .trunc64to32 [12],  -- %16
      .pure (.lsr32Imm 16) [0],  -- %17
      .pure (.allocaAddr 0 332) [],  -- %18
      .pure (.const64 0xffffffffffffff78#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .load .H16 false false 0,  -- %21
      .pure (.allocaAddr 0 332) [],  -- %22
      .pure (.const64 0xffffffffffffff7a#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .B8 false false 0,  -- %25
      .pure (.allocaAddr 0 332) [],  -- %26
      .pure (.const64 0xffffffffffffff70#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure .trunc64to32 [25],  -- %30
      .pure .zext32to64 [0],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure (.shl64Imm 32) [0],  -- %34
      .pure .or64 [3, 0],  -- %35
      .store .X64 35 0,  -- effect
      .pure (.const64 0x1a#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .store .B8 0 20,  -- effect
      .pure (.lsr64Imm 32) [31],  -- %38
      .pure (.const64 0x28#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .store .H16 0 19,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %41
      .pure (.const64 0xffffffffffffff60#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .load .W32 false false 0,  -- %44
      .pure (.const64 0x2a#64) [],  -- %45
      .pure .add64 [45, 0],  -- %46
      .store .B8 0 21,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %47
      .pure (.const64 0xffffffffffffff63#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.const64 0x1f#64) [],  -- %51
      .pure .add64 [51, 0],  -- %52
      .pure .trunc64to32 [14],  -- %53
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %54
      .pure (.const64 0xffffffffffffff68#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .load .X64 false true 0,  -- %57
      .pure (.const64 0x44#64) [],  -- %58
      .pure .add64 [58, 0],  -- %59
      .store .W32 0 15,  -- effect
      .pure (.const64 0x47#64) [],  -- %60
      .pure .add64 [60, 0],  -- %61
      .store .W32 0 11,  -- effect
      .pure (.const64 0x18#64) [],  -- %62
      .pure .add64 [62, 0],  -- %63
      .pure .trunc64to32 [60],  -- %64
      .store .H16 1 0,  -- effect
      .pure (.const64 0x1b#64) [],  -- %65
      .pure .add64 [65, 0],  -- %66
      .pure .trunc64to32 [60],  -- %67
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [60],  -- %68
      .pure .zext32to64 [0],  -- %69
      .pure .trunc64to32 [61],  -- %70
      .pure .zext32to64 [0],  -- %71
      .pure (.shl64Imm 32) [0],  -- %72
      .pure .or64 [3, 0],  -- %73
      .pure (.const64 0x20#64) [],  -- %74
      .pure .add64 [74, 0],  -- %75
      .store .X64 0 2,  -- effect
      .pure (.const64 0x2b#64) [],  -- %76
      .pure .add64 [76, 0],  -- %77
      .store .X64 0 68,  -- effect
      .pure .zext32to64 [48]  -- %78
    ],
    term := .jump 16 [78, 68, 21, 0, 67, 66, 65] }

def bug20ConsumeMk_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x33#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .store .X64 0 7,  -- effect
      .pure (.const64 0x3b#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .store .X64 0 8,  -- effect
      .pure (.const64 0x43#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .trunc64to32 [9],  -- %13
      .store .B8 1 0,  -- effect
      .pure (.const64 0x4b#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .X64 0 11,  -- effect
      .pure (.const64 0x53#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure .trunc64to32 [12],  -- %18
      .store .B8 1 0,  -- effect
      .pure (.const64 0x54#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .pure .trunc64to32 [14],  -- %21
      .store .W32 1 0  -- effect
    ],
    term := .jump 60 [] }

def bug20ConsumeMk_ir_60 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def bug20ConsumeMkIrOverrides : List (Nat × BasicBlock) :=
  [(0, bug20ConsumeMk_ir_0), (1, bug20ConsumeMk_ir_1), (2, bug20ConsumeMk_ir_2), (3, bug20ConsumeMk_ir_3), (4, bug20ConsumeMk_ir_4), (5, bug20ConsumeMk_ir_5), (6, bug20ConsumeMk_ir_6), (7, bug20ConsumeMk_ir_7), (9, bug20ConsumeMk_ir_9), (11, bug20ConsumeMk_ir_11), (14, bug20ConsumeMk_ir_14), (15, bug20ConsumeMk_ir_15), (16, bug20ConsumeMk_ir_16), (60, bug20ConsumeMk_ir_60)]

def bug20ConsumeMkAtom : CodeAtom := bug20ConsumeMkCompact.atom
def bug20ConsumeMkMachCFG : FnMachCFG := bug20ConsumeMkCompact.machCFG
def bug20ConsumeMkIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [332]
    blocks := bug20ConsumeMkCompact.irBlocks bug20ConsumeMkIrOverrides }

private theorem bug20ConsumeMk_meta_ok :
    checkFnCertMeta bug20ConsumeMkAtom bug20ConsumeMkMachCFG bug20ConsumeMkHints bug20ConsumeMkIR
      bug20ConsumeMkCompact.chunks bug20ConsumeMkCompact.tailBytes bug20ConsumeMkCompact.blockOffs = true := by
  decide +kernel

private theorem bug20ConsumeMk_mach_c0 :
    (((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).drop 0).take 16).all
      bug20ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug20ConsumeMk_lift_c0 :
    ((((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug20ConsumeMkCompact.checkLiftEntryDirect bug20ConsumeMkCompact.blockOffs bug20ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug20ConsumeMk_mach_c1 :
    (((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).drop 16).take 16).all
      bug20ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug20ConsumeMk_lift_c1 :
    ((((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug20ConsumeMkCompact.checkLiftEntryDirect bug20ConsumeMkCompact.blockOffs bug20ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug20ConsumeMk_mach_c2 :
    (((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).drop 32).take 16).all
      bug20ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug20ConsumeMk_lift_c2 :
    ((((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).zipIdx 0).drop 32).take 16).all
      (bug20ConsumeMkCompact.checkLiftEntryDirect bug20ConsumeMkCompact.blockOffs bug20ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug20ConsumeMk_mach_c3 :
    (((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).drop 48).take 16).all
      bug20ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug20ConsumeMk_lift_c3 :
    ((((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).zipIdx 0).drop 48).take 16).all
      (bug20ConsumeMkCompact.checkLiftEntryDirect bug20ConsumeMkCompact.blockOffs bug20ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug20ConsumeMk_mach_c4 :
    (((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).drop 64).take 16).all
      bug20ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug20ConsumeMk_lift_c4 :
    ((((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).zipIdx 0).drop 64).take 16).all
      (bug20ConsumeMkCompact.checkLiftEntryDirect bug20ConsumeMkCompact.blockOffs bug20ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug20ConsumeMk_mach_c5 :
    (((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).drop 80).take 16).all
      bug20ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug20ConsumeMk_lift_c5 :
    ((((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).zipIdx 0).drop 80).take 16).all
      (bug20ConsumeMkCompact.checkLiftEntryDirect bug20ConsumeMkCompact.blockOffs bug20ConsumeMkIrOverrides) = true := by
  decide +kernel

theorem bug20ConsumeMk_decompiled :
    checkFnDecompiled bug20ConsumeMkAtom bug20ConsumeMkMachCFG bug20ConsumeMkHints bug20ConsumeMkIR = true := by
  refine bug20ConsumeMkCompact.checkFnDecompiled_ok_direct bug20ConsumeMkIR bug20ConsumeMkIrOverrides rfl bug20ConsumeMk_meta_ok (by decide) ?_ ?_ (by decide)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug20ConsumeMk_mach_c0
    | 1 => exact bug20ConsumeMk_mach_c1
    | 2 => exact bug20ConsumeMk_mach_c2
    | 3 => exact bug20ConsumeMk_mach_c3
    | 4 => exact bug20ConsumeMk_mach_c4
    | 5 => exact bug20ConsumeMk_mach_c5
    | _ + 6 =>
      have hlen : (bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug20ConsumeMk_lift_c0
    | 1 => exact bug20ConsumeMk_lift_c1
    | 2 => exact bug20ConsumeMk_lift_c2
    | 3 => exact bug20ConsumeMk_lift_c3
    | 4 => exact bug20ConsumeMk_lift_c4
    | 5 => exact bug20ConsumeMk_lift_c5
    | _ + 6 =>
      have hlen : ((bug20ConsumeMkCompact.blockOffs.zip bug20ConsumeMkCompact.blocks).zipIdx 0).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug20ConsumeMk_all64 : bug20ConsumeMkHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
