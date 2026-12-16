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
# Canonical VDec Decompilation for `bug22ConsumeMk` (`Bug22ConsumeMkDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug22ConsumeMk`, using canonical `AtomId`
`⟨"tier1a_canon", 22⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

def bug22ConsumeMk_ro_2200Id : AtomId := ⟨"tier1a_ro", 2200⟩
def bug22ConsumeMk_ro_2201Id : AtomId := ⟨"tier1a_ro", 2201⟩
def bug22ConsumeMk_ro_2202Id : AtomId := ⟨"tier1a_ro", 2202⟩
def bug22ConsumeMk_ro_2203Id : AtomId := ⟨"tier1a_ro", 2203⟩
def bug22ConsumeMk_ro_2204Id : AtomId := ⟨"tier1a_ro", 2204⟩
def bug22ConsumeMk_ro_2205Id : AtomId := ⟨"tier1a_ro", 2205⟩

def savedSlots_0 := savedCalleeSlots 0 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)
def symLocs_3 : List (Loc × SymVal) :=
  ([(.gpr 23#5, .savedCallee .x23), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)

def bug22ConsumeMkHints : FnHints :=
  { layout := {
      frameSize := 480,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 380, .slot 0 384 8, .slot 1 392 8, .slot 2
        400 8, .slot 3 408 8, .slot 4 416 8, .slot 5 424 8, .slot 6 432 8, .slot 7
        440 8, .slot 8 448 8, .slot 9 456 8, .slot 10 464 8, .slot 11 472 8] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [8, 0, 1, 2, 3, 4, 5, 6]),
      mkBIn (-480) symLocs_3 (g64 [19, 22, 26, 28, 20]),
      mkBIn (-480) symLocs_3 (g64 [1, 19, 21, 26, 20, 22, 28]),
      mkBIn (-480) symLocs_3 (g64 [1, 21, 26, 19, 20, 22, 28]),
      mkBIn (-480) symLocs_3 (g64 [24, 8, 21, 20, 26, 19, 22, 28]),
      mkBIn (-480) symLocs_3 (g64 [8, 20, 2, 24, 21, 27, 26, 19, 22, 28]),
      mkBIn (-480) symLocs_3 (g64 [2, 27, 8, 20, 24, 21, 26, 9, 19, 22, 28]),
      mkBIn (-480) symLocs_3 (g64 [26, 9, 19, 22, 8, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [26, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [26]),
      mkBIn (-480) savedSlots_0 (g64 [26, 28, 20]),
      mkBIn (-480) symLocs_0 (g64 [19, 9, 2, 4, 28, 20, 26, 22]),
      mkBIn (-480) symLocs_0 (g64 [4, 8, 26]),
      mkBIn (-480) symLocs_0 (g64 [8, 26, 19]),
      mkBIn (-480) savedSlots_0 (g64 [26, 19]),
      mkBIn (-480) savedSlots_0 (g64 [26, 19, 0]),
      mkBIn (-480) symLocs_0 (g64 [2, 9, 28, 20, 19, 26, 22]),
      mkBIn (-480) symLocs_0 (g64 [28, 20, 19, 26, 22, 21]),
      mkBIn (-480) symLocs_0 (g64 [28, 19, 26, 22, 21]),
      mkBIn (-480) symLocs_0 (g64 [28, 20, 19, 26, 22, 21]),
      mkBIn (-480) symLocs_0 (g64 [26, 22, 19, 21, 28]),
      mkBIn (-480) symLocs_0 (g64 [21, 23, 19, 22, 28]),
      mkBIn (-480) symLocs_0 (g64 [0, 19, 22, 28, 21]),
      mkBIn (-480) symLocs_0 (g64 [1, 20, 24, 25, 28, 21]),
      mkBIn (-480) symLocs_0 (g64 [1, 24, 25, 28, 21, 20]),
      mkBIn (-480) symLocs_0 (g64 [19, 22, 25, 28, 21, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [26, 22, 25, 28, 19, 21, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [26, 22, 25, 28, 19, 21, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [19, 22, 21, 23, 24, 20]),
      mkBIn (-480) symLocs_1 (g64 [8, 1, 21, 23, 24, 20]),
      mkBIn (-480) symLocs_1 (g64 [8, 1, 19, 27, 22, 25, 26, 21, 28, 23, 24, 20]),
      mkBIn (-480) symLocs_1 (g64 [19, 27, 22, 25, 26, 21, 28, 23, 24, 20]),
      mkBIn (-480) symLocs_1 (g64 [22, 19, 27, 25, 26, 21, 28, 23, 24, 20]),
      mkBIn (-480) symLocs_1 (g64 [27, 25, 26, 21, 28, 23, 24, 20]),
      mkBIn (-480) symLocs_1 (g64 [26, 27, 25, 21, 28, 23, 24, 20]),
      mkBIn (-480) symLocs_1 (g64 [25, 21, 28, 23, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [28, 25, 21, 23, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [21, 23, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [8, 21, 23, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [24, 20, 22, 21, 28]),
      mkBIn (-480) symLocs_0 (g64 [19, 22, 25, 28, 21, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [26, 22, 25, 28, 19, 21, 24, 20]),
      mkBIn (-480) symLocs_0 (g64 [19, 22, 21, 28, 26]),
      mkBIn (-480) symLocs_0 (g64 [24, 20, 22, 21, 28]),
      mkBIn (-480) symLocs_0 (g64 [24, 20, 22, 21, 28, 26]),
      mkBIn (-480) symLocs_0 (g64 [1, 21, 20, 24, 28, 26]),
      mkBIn (-480) symLocs_0 (g64 [21, 0, 23, 20, 24, 28, 26]),
      mkBIn (-480) symLocs_0 (g64 [23, 24, 28, 22, 21, 26]),
      mkBIn (-480) symLocs_0 (g64 [19, 1, 28, 22, 21, 26]),
      mkBIn (-480) symLocs_0 (g64 [19, 28, 22, 21, 26]),
      mkBIn (-480) ([(.gpr 27#5, .entrySp (-224))] ++ savedSlots_0) (g64 [26, 19, 0, 20]),
      mkBIn (-480) symLocs_1 (g64 [8, 2, 24, 21, 26, 28, 20]),
      mkBIn (-480) ([(.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0) (g64 [22, 19, 25, 26, 28, 20]),
      mkBIn (-480) ([(.gpr 10#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96))] ++ savedSlots_0) (g64 [25, 22, 26, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [25, 23, 21, 22, 19, 26, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [23, 21, 22, 19, 26, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [1, 22, 21, 27, 26, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [22, 21, 27, 26, 28, 20, 8]),
      mkBIn (-480) symLocs_1 (g64 [21, 9, 1, 19, 27, 25, 26, 23, 28, 20, 22]),
      mkBIn (-480) symLocs_1 (g64 [21, 27, 25, 26, 23, 19, 28, 20, 22, 8]),
      mkBIn (-480) symLocs_1 (g64 [26, 9, 10, 11, 25, 15, 23, 19, 17, 16, 14, 18, 22, 8]),
      mkBIn (-480) savedSlots_0 (g64 [26, 14, 9, 10, 18, 22, 8]),
      mkBIn (-480) savedSlots_0 [],
      mkBIn (-480) symLocs_1 (g64 [19, 26, 25, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [26, 25, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [25, 1, 21, 26, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [25, 26, 28, 20]),
      mkBIn (-480) symLocs_1 (g64 [25, 0, 23, 19, 21, 26, 28, 20, 22]),
      mkBIn (-480) symLocs_1 (g64 [23, 19, 21, 26, 28, 20, 22]),
      mkBIn (-480) symLocs_1 (g64 [1, 23, 19, 21, 26, 28, 20, 22]),
      mkBIn (-480) symLocs_1 (g64 [23, 19, 21, 26, 28, 20, 22]),
      mkBIn (-480) symLocs_1 (g64 [1, 21, 26, 23, 28, 20, 22]),
      mkBIn (-480) symLocs_1 (g64 [21, 26, 23, 28, 20, 22]),
      mkBIn (-480) symLocs_1 (g64 [21, 1, 19, 25, 26, 23, 28, 20, 22]),
      mkBIn (-480) savedSlots_0 (g64 [26, 25]),
      mkBIn (-480) savedSlots_0 (g64 [25, 1, 21]),
      mkBIn (-480) savedSlots_0 (g64 [25, 1, 21]),
      mkBIn (-480) savedSlots_0 (g64 [25, 1, 21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [25, 21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [1, 21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [8, 21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [1, 21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [1, 21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [1, 21, 20, 19]),
      mkBIn (-480) savedSlots_0 (g64 [21, 20, 19]),
      mkBIn (-480) [] [],
      mkBIn (-480) symLocs_1 (g64 [19, 21, 25, 26, 23, 28, 20, 22]),
      mkBIn (-480) [] [],
      mkBIn (-480) [] [],
      mkBIn (-480) [] [],
      mkBIn (-480) [] [],
      mkBIn (-480) [] [],
      mkBIn (-480) [] [],
      mkBIn (-480) [] [],
      mkBIn (-480) [] []
    ],
    retRegs := [] }

def bug22ConsumeMkAtomId : AtomId := ⟨"tier1a_canon", 22⟩

def bug22ConsumeMkBlocks : List CompactBlock := [
  { words := [
        0xd10783ff#32, 0xa9187bfd#32, 0xa9196ffc#32, 0xa91a67fa#32,
        0xa91b5ff8#32, 0xa91c57f6#32, 0xa91d4ff4#32, 0x910603fd#32,
        0xb940205c#32, 0x2a0303f4#32, 0xaa0103f6#32, 0xaa0003f3#32,
        0xaa0803fa#32, 0xd10203bb#32, 0x6b1c0069#32, 0xb9007fe3#32,
        0xa9081be5#32, 0xb90097fc#32, 0x540009a2#32
      ] },
  { words := [
        0xa940ce75#32, 0xaa1603e2#32, 0xaa1503e0#32, 0xaa1303e1#32,
        0x94000000#32, 0xf100041f#32, 0x54000281#32
      ] },
  { words := [
        0xeb13003f#32, 0x54004b42#32
      ] },
  { words := [
        0x52800d08#32, 0x9b085435#32, 0xf94022b8#32, 0xb40001d8#32
      ] },
  { words := [
        0x9b087f09#32, 0xf9401ea8#32, 0xaa1f03fb#32, 0x9100e108#32,
        0xd101a122#32
      ], hasTerm := false },
  { words := [
        0xb9402909#32, 0x6b14013f#32, 0x54002aa0#32
      ] },
  { words := [
        0xd101a042#32, 0x9100077b#32, 0x9101a108#32, 0xb101a05f#32,
        0x54ffff21#32
      ] },
  { words := [
        0x52800059#32, 0x71000b3f#32, 0x540032c1#32
      ] },
  { words := [
        0x90000008#32, 0xf9400108#32, 0xf1000d1f#32, 0x54000483#32
      ] },
  { words := [
        0x910203e8#32, 0x90000009#32, 0x91000129#32, 0xa90a27e8#32,
        0x9101f3e8#32, 0x90000009#32, 0x91000129#32, 0xd10203ab#32,
        0x9000000a#32, 0xa90b27e8#32, 0x90000008#32, 0x91000108#32,
        0x52800449#32, 0x3dc00140#32, 0x910283ea#32, 0xa903a568#32,
        0x90000009#32, 0x91000129#32, 0xa9052969#32, 0x90000009#32,
        0xd10047a0#32, 0x3d800560#32, 0x3dc00120#32, 0xd10203a1#32,
        0xa900217f#32, 0x90000008#32, 0x3c828160#32, 0xfd400100#32,
        0x90000008#32, 0x91000108#32, 0xf9001168#32, 0xfd002560#32,
        0x94000000#32, 0xb94097fc#32, 0xb9407ff4#32
      ], hasTerm := false },
  { words := [
        0xd2800288#32, 0x52800049#32, 0x2902535c#32, 0xf2f00008#32,
        0xb9000349#32, 0xb2400508#32, 0xf9000748#32, 0x14000181#32
      ] },
  { words := [
        0xaa1303e8#32, 0xf9004fe9#32, 0xf84a0d0a#32, 0xeb09015f#32,
        0x540007e2#32
      ] },
  { words := [
        0x90000009#32, 0x2a0403f3#32, 0xf9400129#32, 0xb40004c9#32
      ] },
  { words := [
        0x910203e9#32, 0x9000000a#32, 0x9100014a#32, 0xa90a2be9#32,
        0x90000009#32, 0x91000129#32, 0xa90b27e8#32, 0x910253e8#32,
        0x90000009#32, 0x91000129#32, 0x9000000a#32, 0xd10047a0#32,
        0xa90c27e8#32, 0x9101f3e8#32, 0x3dc00140#32, 0xa90d27e8#32,
        0x90000008#32, 0x91000108#32, 0x52800449#32, 0x910283ea#32,
        0x3d800760#32, 0xa903a768#32, 0x90000009#32, 0x91000129#32,
        0xa9052b69#32, 0x90000009#32, 0xd10203a1#32, 0x3dc00120#32,
        0xa900237f#32, 0x90000008#32, 0x3c828360#32, 0xfd400100#32,
        0x90000008#32, 0x91000108#32, 0xf9001368#32, 0xfd002760#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0x94000000#32, 0x52800480#32, 0x52800021#32, 0x94000000#32,
        0xb4003d20#32
      ] },
  { words := [
        0x90000008#32, 0x91000108#32, 0x3900a353#32, 0xad400500#32,
        0x90000008#32, 0xad000400#32, 0x3dc00100#32, 0x528eae88#32,
        0x72acae48#32, 0xb9002008#32, 0x52800488#32, 0xa901a340#32,
        0x52800048#32, 0x3c808340#32, 0xb9000348#32, 0x1400013e#32
      ] },
  { words := [
        0x528c3508#32, 0xaa0203f5#32, 0x6b08013f#32, 0x54000589#32
      ] },
  { words := [
        0x90000008#32, 0xf9400108#32, 0xf1000d1f#32, 0x54000503#32
      ] },
  { words := [
        0x910203e8#32, 0x90000009#32, 0x91000129#32, 0xa90a27e8#32,
        0x910263e8#32, 0x90000009#32, 0x91000129#32, 0x9000000a#32,
        0xd10047a0#32, 0xa90b27e8#32, 0x910253e8#32, 0x90000009#32,
        0x91000129#32, 0x3dc00140#32, 0x910283ea#32, 0xa90c27e8#32,
        0x9101f3e8#32, 0xd10203a1#32, 0xa90d27e8#32, 0x90000008#32,
        0x91000108#32, 0x52800449#32, 0x3d800760#32, 0xa903a768#32,
        0x90000009#32, 0x91000129#32, 0xa9052b69#32, 0x90000009#32,
        0x3dc00120#32, 0xa900237f#32, 0x90000008#32, 0x3c828360#32,
        0xfd400100#32, 0x90000008#32, 0x91000108#32, 0xf9001368#32,
        0xfd002760#32, 0x94000000#32, 0xb9407ff4#32
      ], hasTerm := false },
  { words := [
        0x6b14039f#32, 0x54000e82#32
      ] },
  { words := [
        0x90000008#32, 0x52800037#32, 0xf90027fa#32, 0x3dc00100#32,
        0xa9054ff6#32, 0x3d801be0#32
      ], hasTerm := false },
  { words := [
        0xd10203a0#32, 0x910283e3#32, 0xaa1503e1#32, 0x52800402#32,
        0x52800024#32, 0x390283f7#32, 0x94000000#32, 0x94000000#32,
        0x52800400#32, 0x52800021#32, 0x94000000#32, 0xb40030c0#32
      ] },
  { words := [
        0xad400760#32, 0xaa0003f9#32, 0xa940d278#32, 0xaa1603e2#32,
        0xad000400#32, 0xaa1803e0#32, 0xaa1403e1#32, 0x94000000#32,
        0xf100041f#32, 0x54002d81#32
      ] },
  { words := [
        0xeb14003f#32, 0x54002fa2#32
      ] },
  { words := [
        0x52800d08#32, 0x9b086033#32, 0xf9402276#32, 0xf9401a68#32,
        0xeb0802df#32, 0x54000960#32
      ] },
  { words := [
        0xf9401e7a#32, 0xb40000d6#32
      ] },
  { words := [
        0x52800d08#32, 0x9101a340#32, 0xaa1a03e1#32, 0x9b087ec2#32,
        0x94000000#32
      ], hasTerm := false },
  { words := [
        0x52800028#32, 0x3dc01be0#32, 0x52800037#32, 0xa900235f#32,
        0xf11f3edf#32, 0xa9027f48#32, 0xa903235f#32, 0x52800408#32,
        0xa9052359#32, 0x910006c8#32, 0xa9017f5f#32, 0x3d801340#32,
        0xb900635c#32, 0xf9002268#32, 0x540003e9#32
      ] },
  { words := [
        0xf9401e68#32, 0x52800d09#32, 0xf9002276#32, 0x9b0922c8#32,
        0xf9400101#32, 0xb100043f#32, 0x54000300#32
      ] },
  { words := [
        0xa941d913#32, 0xa943691b#32, 0xa944f119#32, 0xb4000081#32
      ] },
  { words := [
        0xf9400500#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b3#32
      ] },
  { words := [
        0xaa1603e0#32, 0xaa1303e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000bb#32
      ] },
  { words := [
        0xaa1a03e0#32, 0xaa1b03e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xd10203bb#32, 0xb40000b9#32
      ] },
  { words := [
        0xaa1c03e0#32, 0xaa1903e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x52800048#32, 0xd10203a0#32, 0x910283e3#32, 0xaa1503e1#32,
        0x52800402#32, 0x52800024#32, 0x390283e8#32, 0x94000000#32,
        0xb94022a8#32, 0x3100051f#32, 0x540027a0#32
      ] },
  { words := [
        0xad400760#32, 0x11000508#32, 0xb9407fe9#32, 0xa9454ff6#32,
        0x2a0803fc#32, 0xb90022a8#32, 0x6b09011f#32, 0xad0507e0#32,
        0xad0006a0#32, 0x54fff343#32
      ] },
  { words := [
        0x14000008#32
      ] },
  { words := [
        0x9100c260#32, 0x94000000#32, 0xf9401e7a#32, 0xb5fff6b6#32
      ] },
  { words := [
        0x17ffffb9#32
      ] },
  { words := [
        0xa940d278#32, 0x14000002#32
      ] },
  { words := [
        0xf94027fa#32
      ], hasTerm := false },
  { words := [
        0xaa1803e0#32, 0xaa1403e1#32, 0xaa1603e2#32, 0x94000000#32,
        0xf100041f#32, 0x540022c1#32
      ] },
  { words := [
        0xaa0103f7#32, 0x94000000#32, 0x52800400#32, 0x52800021#32,
        0x94000000#32, 0xb40022c0#32
      ] },
  { words := [
        0xad4006a0#32, 0xaa0003f6#32, 0xeb1402ff#32, 0xad000400#32,
        0x54002482#32
      ] },
  { words := [
        0x52800d08#32, 0x9b0862f3#32, 0xf9402661#32, 0xf100043f#32,
        0x5400008b#32
      ] },
  { words := [
        0xf9402a60#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0x52800408#32, 0xb900627c#32, 0xd10203a0#32, 0xa904da68#32,
        0x910283e3#32, 0xaa1503e1#32, 0xf9002e68#32, 0x52800033#32,
        0x52800402#32, 0x52800024#32, 0x390283f3#32, 0x94000000#32,
        0xb94022b4#32, 0x94000000#32, 0x52800400#32, 0x52800021#32,
        0x94000000#32, 0xb4001ee0#32
      ] },
  { words := [
        0xad400760#32, 0x52800408#32, 0xb9000353#32, 0xa9008348#32,
        0xad000400#32, 0xf9000f48#32, 0xb9002354#32, 0x14000064#32
      ] },
  { words := [
        0xa97d4d0a#32, 0xaa0803e0#32, 0xa97e250b#32, 0xd10203b7#32,
        0x3dc00500#32, 0xf85c8c19#32, 0x9100c101#32, 0xa903a7ea#32,
        0xa97f250a#32, 0xa905a7eb#32, 0xa940250b#32, 0x3d8002e0#32,
        0xf9401116#32, 0xa902abe9#32, 0xb9402909#32, 0xf9002beb#32,
        0xb9004be9#32, 0x94000000#32, 0xd1000701#32, 0xb100073f#32,
        0xf90022a1#32, 0x54001e20#32
      ] },
  { words := [
        0x3dc002e0#32, 0xd10203aa#32, 0x3d802be0#32, 0xb4000a56#32
      ] },
  { words := [
        0x794143e8#32, 0x39428be9#32, 0xf84a33f3#32, 0x3942bff5#32,
        0xb84ab3f7#32, 0x781803a8#32, 0x381823a9#32, 0xf8003153#32,
        0xb40000b9#32
      ] },
  { words := [
        0xf9401fe0#32, 0xaa1903e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xaa1582fb#32, 0xd3585ec8#32, 0xd368fe75#32, 0xf9402fe1#32,
        0xf9001be8#32, 0xb4000081#32
      ] },
  { words := [
        0xf94023e0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb9404bf3#32, 0xd358fed7#32, 0xf94033e1#32, 0x52800039#32,
        0x2a1303e9#32, 0xb4000121#32
      ] },
  { words := [
        0xf9402be0#32, 0x52800022#32, 0xaa1503f8#32, 0x2a0903f5#32,
        0x94000000#32, 0x2a1303e8#32, 0x2a1503f3#32, 0xaa1803f5#32
      ], hasTerm := false },
  { words := [
        0xa942abee#32, 0xd10203a9#32, 0xf9400129#32, 0xb94027ef#32,
        0xf9400ff0#32, 0xb94017f1#32, 0xf94007f2#32, 0xd368fd4b#32,
        0xaa1b62aa#32, 0x71000b3f#32, 0x54ffcd80#32
      ] },
  { words := [
        0xa900ab49#32, 0x53107d69#32, 0x785783ac#32, 0x3857a3ad#32,
        0x385703aa#32, 0x29003f59#32, 0x39006b49#32, 0xd360fee9#32,
        0x7900534c#32, 0xb85603ac#32, 0x3900ab4d#32, 0xb85633ad#32,
        0x39007f49#32, 0xf85683a9#32, 0xb900474c#32, 0xb804734d#32,
        0x7900334b#32, 0xb801b357#32, 0x29044753#32, 0xf802b350#32
      ], hasTerm := false },
  { words := [
        0xf803334e#32, 0xf803b349#32, 0x39010f4a#32, 0xf804b352#32,
        0x39014f56#32, 0xb9005748#32
      ], hasTerm := false },
  { words := [
        0xa95d4ff4#32, 0xa95c57f6#32, 0xa95b5ff8#32, 0xa95a67fa#32,
        0xa9596ffc#32, 0xa9587bfd#32, 0x910783ff#32, 0xd65f03c0#32
      ] },
  { words := [
        0xf100827f#32, 0x54000901#32
      ] },
  { words := [
        0xf9401be8#32, 0xf94033e1#32, 0xaa1a03f5#32, 0xf100811f#32,
        0x54000921#32
      ] },
  { words := [
        0xf94017e8#32, 0xf100411f#32, 0x54000941#32
      ] },
  { words := [
        0xa943b3e0#32, 0xf9402beb#32, 0xb9400168#32, 0xb8403169#32,
        0x39403d76#32, 0xf840f00a#32, 0xf8407015#32, 0x39406c13#32,
        0xb81603a8#32, 0xb9401c08#32, 0xb8417017#32, 0xf9001bea#32,
        0x7940098a#32, 0xb81633a9#32, 0xf840f189#32, 0x781783aa#32,
        0xf840718a#32, 0xb90007e8#32, 0x39401988#32, 0xf9000fea#32,
        0xb940018a#32, 0xf90017e9#32, 0x39401809#32, 0x3817a3a8#32,
        0x79400808#32, 0xb90017ea#32, 0xb940000a#32, 0x381823a9#32,
        0xd10203a9#32, 0xb90027ea#32, 0xf840716a#32, 0x781803a8#32,
        0xf8417188#32, 0xf8003135#32, 0x39407d89#32, 0xf90007ea#32,
        0xf81683a8#32, 0x381703a9#32, 0xb4000099#32
      ] },
  { words := [
        0xaa1903e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf9402fe1#32, 0xb4000081#32
      ] },
  { words := [
        0xf94023e0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xaa1382f7#32, 0xd368feb5#32, 0xf94033e1#32, 0xb4000081#32
      ] },
  { words := [
        0xf9402be0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf94053e1#32, 0xb9404bf3#32, 0x2a1f03f9#32, 0xb40006c1#32
      ] },
  { words := [
        0xf94057e8#32, 0xf9401bfb#32, 0xb94007e9#32, 0xf9002be8#32,
        0x17ffff83#32
      ] },
  { words := [
        0xf94033e1#32, 0x90000013#32, 0x91000273#32, 0x52800354#32,
        0xaa1a03f5#32, 0x14000008#32
      ] },
  { words := [
        0x90000013#32, 0x91000273#32, 0x528002f4#32, 0x14000004#32
      ] },
  { words := [
        0x90000013#32, 0x91000273#32, 0x52800254#32
      ], hasTerm := false },
  { words := [
        0xb40000d9#32
      ] },
  { words := [
        0xf9401fe0#32, 0xaa1903e1#32, 0x52800022#32, 0x94000000#32,
        0xf94033e1#32
      ], hasTerm := false },
  { words := [
        0xf9402fe8#32, 0xb40000c8#32
      ] },
  { words := [
        0xf94023e0#32, 0xaa0803e1#32, 0x52800022#32, 0x94000000#32,
        0xf94033e1#32
      ], hasTerm := false },
  { words := [
        0xb4000081#32
      ] },
  { words := [
        0xf9402be0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf94053e1#32, 0xb4000081#32
      ] },
  { words := [
        0xf94057e0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xd2800288#32, 0xf9000eb4#32, 0xf2f00008#32, 0xa900cea8#32,
        0x52800048#32, 0xb90002a8#32, 0x17ffff86#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x90000002#32, 0x91000042#32,
        0x528005e1#32, 0x94000000#32
      ], words := [
        0xf9401bfb#32, 0x2a1303e8#32, 0xb94007f3#32, 0x17ffff57#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x90000002#32, 0x91000042#32,
        0x52800681#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52800401#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000002#32, 0x91000042#32, 0xaa0103e0#32, 0xaa1403e1#32,
        0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000002#32, 0x91000042#32, 0xaa0103e0#32, 0xaa1303e1#32,
        0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52800481#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000002#32, 0x91000042#32, 0xaa1703e0#32, 0xaa1403e1#32,
        0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true }
]

def bug22ConsumeMkCompact : CompactFn :=
  { atomId := bug22ConsumeMkAtomId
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
      (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom
      rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
      0, 0, 0), (.sym
      "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, 0, 0),
      (.atom cst16_off150AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, 0, 0), (.atom
      str1_1_off5d4AtomId 0, 0, 0), (.atom cst16_off160AtomId 0, 0, 0), (.atom
      cst8_off30AtomId 0, 0, 0), (.atom str1_1_off4dAtomId 0, 0, 0), (.sym
      "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, 0, 0),
      (.atom str1_1_off778AtomId 0, 0, 0), (.atom cst16_off180AtomId 0, 0, 0),
      (.atom cst8_off28AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, 0, 0), (.atom
      cst16_off190AtomId 0, 0, 0), (.atom str1_1_off742AtomId 0, 0, 0), (.atom
      cst8_off20AtomId 0, 0, 0), (.atom cst16_off170AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, 0, 0)]
    relocs := [
      { offset := 0x5c, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0xc0, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xc4, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xd4, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0xd8, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0xe4, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0xe8, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0xf0, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0xf8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0xfc, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x104, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x110, kind := .adrpHi21, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x114, kind := .addLo12, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x11c, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x128, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x134, kind := .adrpHi21, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x13c, kind := .ldst64Lo12, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x140, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x144, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x150, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x190, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x198, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x1a4, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x1a8, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x1b0, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1b4, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1c0, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1c4, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1c8, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x1d8, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x1e0, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x1e4, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x1f8, kind := .adrpHi21, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x1fc, kind := .addLo12, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x204, kind := .adrpHi21, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x20c, kind := .ldst128Lo12, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x214, kind := .adrpHi21, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x21c, kind := .ldst64Lo12, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x220, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x224, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x230, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x234, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x240, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x248, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, addend := 0 },
      { offset := 0x24c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, addend := 0 },
      { offset := 0x258, kind := .adrpHi21, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x260, kind := .ldst128Lo12, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x298, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x29c, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x2ac, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x2b0, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x2bc, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2c0, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2c4, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x2d4, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2d8, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2dc, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x2f4, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x2f8, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x308, kind := .adrpHi21, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x30c, kind := .addLo12, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x314, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x318, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x320, kind := .adrpHi21, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x328, kind := .ldst64Lo12, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x32c, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x330, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x33c, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x34c, kind := .adrpHi21, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x358, kind := .ldst128Lo12, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x37c, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x380, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x38c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x3b0, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x3f4, kind := .call26, target := .sym "memmove" false, addend :=
          0 },
      { offset := 0x468, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x47c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x490, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4a8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4c8, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x508, kind := .call26, target := .atom
          rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
          0, addend := 0 },
      { offset := 0x530, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x540, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x54c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x584, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5b4, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x5bc, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x5c8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x634, kind := .call26, target := .sym "memmove" false, addend :=
          0 },
      { offset := 0x688, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x6ac, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x6d8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x868, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x87c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x898, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8c4, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId 0, addend := 0 },
      { offset := 0x8c8, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId 0, addend := 0 },
      { offset := 0x8d8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, addend := 0 },
      { offset := 0x8dc, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, addend := 0 },
      { offset := 0x8e8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, addend := 0 },
      { offset := 0x8ec, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, addend := 0 },
      { offset := 0x904, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x920, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x934, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x948, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x968, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId 0, addend := 0 },
      { offset := 0x96c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId 0, addend := 0 },
      { offset := 0x970, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2202Id
          0, addend := 0 },
      { offset := 0x974, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2202Id
          0, addend := 0 },
      { offset := 0x97c, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x990, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId 0, addend := 0 },
      { offset := 0x994, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId 0, addend := 0 },
      { offset := 0x998, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2204Id
          0, addend := 0 },
      { offset := 0x99c, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2204Id
          0, addend := 0 },
      { offset := 0x9a4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x9b0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x9b4, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2203Id
          0, addend := 0 },
      { offset := 0x9b8, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2203Id
          0, addend := 0 },
      { offset := 0x9c4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x9c8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId 0, addend := 0 },
      { offset := 0x9cc, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId 0, addend := 0 },
      { offset := 0x9d0, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
          false, addend := 0 },
      { offset := 0x9d4, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2200Id
          0, addend := 0 },
      { offset := 0x9d8, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2200Id
          0, addend := 0 },
      { offset := 0x9e4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x9f0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x9f4, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2205Id
          0, addend := 0 },
      { offset := 0x9f8, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2205Id
          0, addend := 0 },
      { offset := 0xa04, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0xa08, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2201Id
          0, addend := 0 },
      { offset := 0xa0c, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2201Id
          0, addend := 0 },
      { offset := 0xa14, kind := .call26, target := .sym
          "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed"
          false, addend := 0 }
    ]
    blocks := bug22ConsumeMkBlocks
    tail := [
      0x90000002#32, 0x91000042#32, 0xaa1b03e0#32, 0x94000000#32
    ]
    hints := bug22ConsumeMkHints }

def bug22ConsumeMk_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [5, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [7],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 15],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 18],  -- %19
      .pure .trunc64to32 [15],  -- %20
      .pure .sub32 [0, 10],  -- %21
      .pure .subFlags32 [1, 11],  -- %22
      .pure (.allocaAddr 0 120) [],  -- %23
      .pure .trunc64to32 [19],  -- %24
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 124) [],  -- %25
      .storePair64 0 19 18,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %26
      .store .W32 0 16,  -- effect
      .pure .zext32to64 [5],  -- %27
      .pure .zext32to64 [17],  -- %28
      .pure .zext32to64 [15],  -- %29
      .pure .zext32to64 [19],  -- %30
      .pure .zext32to64 [17]  -- %31
    ],
    term := .condBr (.flags .CS 9) 11 [14, 4, 28, 26, 3, 2, 12, 16] 1 [14, 16, 12,
      1, 0] }

def bug22ConsumeMk_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.allocaAddr 0 148) [],  -- %10
      .store .X64 0 9,  -- effect
      .pure (.const64 0xa0#64) [],  -- %11
      .pure .add64 [2, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub64 [0, 12],  -- %14
      .pure .subFlags64 [1, 13]  -- %15
    ],
    term := .condBr (.flags .CS 0) 16 [13, 14, 11, 10, 15, 9, 8] 12 [12, 3, 9] }

def bug22ConsumeMk_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x61a8#32) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .sub32 [0, 3],  -- %11
      .pure .subFlags32 [1, 4]  -- %12
    ],
    term := .condBr (.flags .LS 0) 19 [10, 9, 8, 7, 6, 3] 17 [10, 9, 8, 7, 6, 3] }

def bug22ConsumeMk_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure .trunc64to32 [5],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .CS 0) 42 [7, 5, 4, 9, 6] 20 [6, 5, 7, 4, 9] }

def bug22ConsumeMk_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0  -- %7..%8
    ],
    term := .jump 44 [1, 0, 7, 6, 5, 4] }

def bug22ConsumeMk_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .call 5 [4, 2, 0] 2,  -- %12..%13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [2, 0],  -- %15
      .pure .subFlags64 [3, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 88 [] 45 [3, 13, 15, 16, 12, 11] }

def bug22ConsumeMk_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 0 [1, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 89 [] 46 [11, 0, 5, 10, 9, 8, 7] }

def bug22ConsumeMk_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .loadPairQ 6,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure .sub64 [8, 7],  -- %11
      .pure .subFlags64 [9, 8],  -- %12
      .storePairQ 11 5 4  -- effect
    ],
    term := .condBr (.flags .CS 0) 94 [] 47 [10, 8, 7, 2, 12, 6] }

def bug22ConsumeMk_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .madd64 [7, 0, 6],  -- %8
      .pure (.const64 0x48#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .sub64 [1, 0],  -- %13
      .pure .subFlags64 [2, 1]  -- %14
    ],
    term := .condBr (.flags .LT 0) 49 [6, 12, 11, 10, 9] 48 [6, 3, 12, 11, 10, 9] }

def bug22ConsumeMk_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [2, 9, 0] 0  -- call (void)
    ],
    term := .jump 49 [10, 8, 7, 6, 5] }

def bug22ConsumeMk_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %5
      .pure (.const64 0x60#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .store .W32 1 0,  -- effect
      .pure (.const64 0x48#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .zext32to64 [5],  -- %11
      .storePair64 1 0 9,  -- effect
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 9],  -- %13
      .pure (.const64 0x58#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .zext32to64 [10],  -- %16
      .store .X64 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.const32 0x20#32) [],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure (.allocaAddr 0 156) [],  -- %20
      .store .B8 0 3,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %21
      .pure .zext32to64 [3],  -- %22
      .pure (.allocaAddr 0 156) [],  -- %23
      .pure .zext32to64 [4],  -- %24
      .call 7 [3, 11, 2, 1, 0] 1,  -- %25
      .pure (.const64 0x20#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %29
      .pure (.const32 0x1#32) [],  -- %30
      .pure .zext32to64 [1],  -- %31
      .pure .zext32to64 [1],  -- %32
      .call 0 [1, 0] 1,  -- %33
      .pure .zext32to64 [16],  -- %34
      .pure .zext32to64 [6]  -- %35
    ],
    term := .condBr (.eqZero64 2) 89 [] 50 [31, 1, 2, 0] }

def bug22ConsumeMk_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %4
      .loadPairQ 0,  -- %5..%6
      .pure (.const32 0x20#32) [],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .store .W32 8 0,  -- effect
      .pure (.const64 0x8#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .zext32to64 [3],  -- %11
      .storePair64 1 0 9,  -- effect
      .storePairQ 9 6 5,  -- effect
      .pure (.const64 0x18#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure .zext32to64 [6],  -- %14
      .store .X64 1 0,  -- effect
      .pure (.const64 0x20#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure .trunc64to32 [13],  -- %17
      .store .W32 1 0  -- effect
    ],
    term := .jump 62 [] }

def bug22ConsumeMk_ir_62 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def bug22ConsumeMkIrOverrides : List (Nat × BasicBlock) :=
  [(0, bug22ConsumeMk_ir_0), (11, bug22ConsumeMk_ir_11), (16, bug22ConsumeMk_ir_16), (19, bug22ConsumeMk_ir_19), (42, bug22ConsumeMk_ir_42), (44, bug22ConsumeMk_ir_44), (45, bug22ConsumeMk_ir_45), (46, bug22ConsumeMk_ir_46), (47, bug22ConsumeMk_ir_47), (48, bug22ConsumeMk_ir_48), (49, bug22ConsumeMk_ir_49), (50, bug22ConsumeMk_ir_50), (62, bug22ConsumeMk_ir_62)]

def bug22ConsumeMkAtom : CodeAtom := bug22ConsumeMkCompact.atom
def bug22ConsumeMkMachCFG : FnMachCFG := bug22ConsumeMkCompact.machCFG
def bug22ConsumeMkIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [380]
    blocks := bug22ConsumeMkCompact.irBlocks bug22ConsumeMkIrOverrides }

private theorem bug22ConsumeMk_meta_ok :
    checkFnCertMeta bug22ConsumeMkAtom bug22ConsumeMkMachCFG bug22ConsumeMkHints bug22ConsumeMkIR
      bug22ConsumeMkCompact.chunks bug22ConsumeMkCompact.tailBytes bug22ConsumeMkCompact.blockOffs = true := by
  decide +kernel

private theorem bug22ConsumeMk_mach_c0 :
    (((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).drop 0).take 16).all
      bug22ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug22ConsumeMk_lift_c0 :
    ((((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug22ConsumeMkCompact.checkLiftEntryDirect bug22ConsumeMkCompact.blockOffs bug22ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug22ConsumeMk_mach_c1 :
    (((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).drop 16).take 16).all
      bug22ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug22ConsumeMk_lift_c1 :
    ((((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug22ConsumeMkCompact.checkLiftEntryDirect bug22ConsumeMkCompact.blockOffs bug22ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug22ConsumeMk_mach_c2 :
    (((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).drop 32).take 16).all
      bug22ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug22ConsumeMk_lift_c2 :
    ((((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).zipIdx 0).drop 32).take 16).all
      (bug22ConsumeMkCompact.checkLiftEntryDirect bug22ConsumeMkCompact.blockOffs bug22ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug22ConsumeMk_mach_c3 :
    (((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).drop 48).take 16).all
      bug22ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug22ConsumeMk_lift_c3 :
    ((((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).zipIdx 0).drop 48).take 16).all
      (bug22ConsumeMkCompact.checkLiftEntryDirect bug22ConsumeMkCompact.blockOffs bug22ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug22ConsumeMk_mach_c4 :
    (((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).drop 64).take 16).all
      bug22ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug22ConsumeMk_lift_c4 :
    ((((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).zipIdx 0).drop 64).take 16).all
      (bug22ConsumeMkCompact.checkLiftEntryDirect bug22ConsumeMkCompact.blockOffs bug22ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug22ConsumeMk_mach_c5 :
    (((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).drop 80).take 16).all
      bug22ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug22ConsumeMk_lift_c5 :
    ((((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).zipIdx 0).drop 80).take 16).all
      (bug22ConsumeMkCompact.checkLiftEntryDirect bug22ConsumeMkCompact.blockOffs bug22ConsumeMkIrOverrides) = true := by
  decide +kernel

theorem bug22ConsumeMk_decompiled :
    checkFnDecompiled bug22ConsumeMkAtom bug22ConsumeMkMachCFG bug22ConsumeMkHints bug22ConsumeMkIR = true := by
  refine bug22ConsumeMkCompact.checkFnDecompiled_ok_direct bug22ConsumeMkIR bug22ConsumeMkIrOverrides rfl bug22ConsumeMk_meta_ok (by decide) ?_ ?_ (by decide)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug22ConsumeMk_mach_c0
    | 1 => exact bug22ConsumeMk_mach_c1
    | 2 => exact bug22ConsumeMk_mach_c2
    | 3 => exact bug22ConsumeMk_mach_c3
    | 4 => exact bug22ConsumeMk_mach_c4
    | 5 => exact bug22ConsumeMk_mach_c5
    | _ + 6 =>
      have hlen : (bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug22ConsumeMk_lift_c0
    | 1 => exact bug22ConsumeMk_lift_c1
    | 2 => exact bug22ConsumeMk_lift_c2
    | 3 => exact bug22ConsumeMk_lift_c3
    | 4 => exact bug22ConsumeMk_lift_c4
    | 5 => exact bug22ConsumeMk_lift_c5
    | _ + 6 =>
      have hlen : ((bug22ConsumeMkCompact.blockOffs.zip bug22ConsumeMkCompact.blocks).zipIdx 0).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug22ConsumeMk_all64 : bug22ConsumeMkHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
