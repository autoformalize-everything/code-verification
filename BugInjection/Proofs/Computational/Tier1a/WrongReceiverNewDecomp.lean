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
# Canonical VDec Decompilation for `wrongReceiverNew` (`WrongReceiverNewDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `wrongReceiverNew`, using canonical `AtomId`
`⟨"tier1a_canon", 103⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

def wrongReceiverNew_ro_10300Id : AtomId := ⟨"tier1a_ro", 10300⟩
def wrongReceiverNew_ro_10301Id : AtomId := ⟨"tier1a_ro", 10301⟩

def savedSlots_0 := savedCalleeSlots 3 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 29#5, .entrySp (-96))] ++ savedSlots_0)

def wrongReceiverNewHints : FnHints :=
  { layout := {
      frameSize := 384,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .slot 0 8 8, .slot 1 16 8, .slot 2 24 8, .pad 32 4,
        .alloca 0 36 252, .slot 3 288 8, .slot 4 296 8, .slot 5 304 8, .slot 6 312
        8, .slot 7 320 8, .slot 8 328 8, .slot 9 336 8, .slot 10 344 8, .slot 11 352
        8, .slot 12 360 8, .slot 13 368 8, .slot 14 376 8],
      stackArgsBytes := 48 },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 7#5, .i64), (.stackArg 0, .i64), (.stackArg 1, .i64), (.stackArg 2, .i64), (.stackArg 3, .i64), (.stackArg 4, .i64), (.stackArg 5, .i64)],
      mkBIn (-384) symLocs_0 (g64 [19, 23, 26, 24, 21, 28, 27, 25]),
      mkBIn (-384) symLocs_0 (g64 [23, 19, 0, 26, 24, 21, 28, 27, 25]),
      mkBIn (-384) symLocs_0 [(.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 (g64 [26, 23, 24, 21, 28, 27, 19, 25]),
      mkBIn (-384) symLocs_0 [(.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) [] [],
      mkBIn (-384) [] [],
      mkBIn (-384) symLocs_0 [(.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 0#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 19#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 19#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 1, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.slot 2, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 1, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 24#5, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 0#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 25#5, .i64), (.gpr 8#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 26#5, .i64), (.gpr 1#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 (g64 [21, 0, 19, 27, 20, 23]),
      mkBIn (-384) savedSlots_0 (g64 [19, 27, 20, 23]),
      mkBIn (-384) savedSlots_0 (g64 [20, 19, 27, 23]),
      mkBIn (-384) savedSlots_0 (g64 [27, 23]),
      mkBIn (-384) savedSlots_0 (g64 [23, 27]),
      mkBIn (-384) savedSlots_0 [(.gpr 24#5, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 (g64 [19, 20, 23]),
      mkBIn (-384) savedSlots_0 (g64 [20, 19, 27, 23]),
      mkBIn (-384) savedSlots_0 (g64 [27, 23]),
      mkBIn (-384) savedSlots_0 [],
      mkBIn (-384) symLocs_0 [(.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i64), (.slot 1, .i64)],
      mkBIn (-384) symLocs_0 [(.gpr 22#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) savedSlots_0 [(.gpr 19#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.slot 1, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)],
      mkBIn (-384) [] [],
      mkBIn (-384) [] [],
      mkBIn (-384) [] [],
      mkBIn (-384) [] [],
      mkBIn (-384) [] [],
      mkBIn (-384) [] []
    ],
    retRegs := [] }

def wrongReceiverNewAtomId : AtomId := ⟨"tier1a_canon", 103⟩

def wrongReceiverNewBlocks : List CompactBlock := [
  { words := [
        0xd10603ff#32, 0xa9127bfd#32, 0xa9136ffc#32, 0xa91467fa#32,
        0xa9155ff8#32, 0xa91657f6#32, 0xa9174ff4#32, 0x910483fd#32,
        0x290b1be0#32, 0xaa0503e0#32, 0x2a0703fb#32, 0xa9048be1#32,
        0xaa0503f6#32, 0xaa0803f9#32, 0xf9403fa9#32, 0xa94863ba#32,
        0xf90023e9#32, 0xf9403ba9#32, 0xf9001fe9#32, 0xa9464fb7#32,
        0x94000000#32, 0xaa0003fc#32, 0xaa0103f5#32, 0xf9001bf6#32,
        0xb4000313#32
      ] },
  { words := [
        0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x94000000#32,
        0xb40031e0#32
      ] },
  { words := [
        0xaa1703e1#32, 0xaa1303e2#32, 0xaa0003f4#32, 0x94000000#32,
        0x92800016#32, 0xa9015ffa#32, 0xb4000218#32
      ] },
  { words := [
        0x94000000#32, 0xaa1803e0#32, 0x52800021#32, 0x94000000#32,
        0xb4003000#32
      ] },
  { words := [
        0xaa1a03e1#32, 0xaa1803e2#32, 0xaa0003f7#32, 0x94000000#32,
        0xaa1803fa#32, 0x14000006#32
      ] },
  { words := [
        0x52800034#32, 0x92800016#32, 0xa9015ffa#32, 0xb5fffe58#32
      ] },
  { words := [
        0x9280001a#32
      ], hasTerm := false },
  { words := [
        0xb9405fe9#32, 0x52800028#32, 0x910183e0#32, 0xa90673f5#32,
        0x291827e8#32, 0x29196fe8#32, 0xa9074ff5#32, 0xa9084ff4#32,
        0xa9095ffa#32, 0xa90a5bf8#32, 0x94000000#32, 0xb1000408#32,
        0x54002ca2#32
      ] },
  { words := [
        0x91002416#32, 0xeb0802df#32, 0x54002c43#32
      ] },
  { words := [
        0xb6f800b6#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0xaa1f03fb#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0xaa1b03e0#32, 0xaa1603e1#32, 0x94000000#32
      ], words := [
        0xb90027fb#32, 0xf90017fa#32, 0x94000000#32, 0xaa1603e0#32,
        0x52800021#32, 0x5280003b#32, 0x94000000#32, 0xb4fffec0#32
      ] },
  { words := [
        0xb9405be9#32, 0x52800088#32, 0xaa0003fa#32, 0xa93b03b6#32,
        0x2a091108#32, 0x52800029#32, 0xf81c03a9#32, 0x39000008#32,
        0x910183e0#32, 0x94000000#32, 0xb27ff7e8#32, 0xeb08001f#32,
        0x54002a28#32
      ] },
  { words := [
        0xf94017fb#32, 0xf10006df#32, 0x54001b00#32
      ] },
  { words := [
        0x52800028#32
      ], hasTerm := false },
  { words := [
        0x52800149#32, 0x38286b49#32, 0x91000508#32, 0xd10143a1#32,
        0xaa1503e0#32, 0xf81c03a8#32, 0x94000000#32, 0xf85c03b6#32,
        0xf85b03ba#32, 0xcb160348#32, 0xeb0802bf#32, 0x54001a68#32
      ] },
  { words := [
        0xb4000115#32
      ] },
  { words := [
        0xf85b83a8#32, 0xaa1c03e1#32, 0xaa1503e2#32, 0x8b160100#32,
        0x94000000#32, 0x8b1502d6#32, 0xf81c03b6#32
      ], hasTerm := false },
  { words := [
        0xeb16035f#32, 0x54001ba0#32
      ] },
  { words := [
        0xf85b83a8#32, 0x52800209#32, 0x910006ca#32, 0xd10143a1#32,
        0x38366909#32, 0xb9405fe8#32, 0xf81c03aa#32, 0x2a0803e0#32,
        0x94000000#32, 0xf85c03a1#32, 0xf85b03a8#32, 0xeb01011f#32,
        0x54001b00#32
      ] },
  { words := [
        0xf85b83a8#32, 0x52800309#32, 0x9100042a#32, 0x38216909#32,
        0xb94027e8#32, 0xd10143a1#32, 0xf81c03aa#32, 0x2a0803e0#32,
        0x94000000#32, 0xf85c03a1#32, 0xf85b03a8#32, 0xeb01011f#32,
        0x54001a40#32
      ] },
  { words := [
        0xf85b83a8#32, 0x52800449#32, 0x9100042a#32, 0xaa1303e0#32,
        0x38216909#32, 0xd10143a1#32, 0xf81c03aa#32, 0x94000000#32,
        0xf85c03b6#32, 0xf85b03a8#32, 0xcb160108#32, 0xeb08027f#32,
        0x54001988#32
      ] },
  { words := [
        0xb4000113#32
      ] },
  { words := [
        0xf85b83a8#32, 0xaa1403e1#32, 0xaa1303e2#32, 0x8b160100#32,
        0x94000000#32, 0x8b1302d6#32, 0xf81c03b6#32
      ], hasTerm := false },
  { words := [
        0xb100077f#32, 0xf90007fc#32, 0x54000320#32
      ] },
  { words := [
        0xf85b03a8#32, 0xeb16011f#32, 0x54001a20#32
      ] },
  { words := [
        0xf85b83a8#32, 0x910006ca#32, 0xd10143a1#32, 0xaa1803e0#32,
        0x52800549#32, 0x38366909#32, 0xf81c03aa#32, 0x94000000#32,
        0xf85c03b6#32, 0xf85b03a8#32, 0xcb160108#32, 0xeb08031f#32,
        0x54001988#32
      ] },
  { words := [
        0xb4000118#32
      ] },
  { words := [
        0xf85b83a8#32, 0xaa1703e1#32, 0xaa1803e2#32, 0x8b160100#32,
        0x94000000#32, 0x8b1802d6#32, 0xf81c03b6#32
      ], hasTerm := false },
  { words := [
        0xf85b83ba#32, 0xa9438be1#32, 0xa94493e3#32, 0xd100e3a0#32,
        0xaa1a03e5#32, 0xaa1603e6#32, 0x94000000#32, 0xa97cf3a8#32,
        0xb100091f#32, 0x54000481#32
      ] },
  { words := [
        0xf85b03a1#32, 0xcb160028#32, 0xf1001d1f#32, 0x54001929#32
      ] },
  { words := [
        0x910022db#32, 0xf8366b5c#32, 0xeb1b003f#32, 0x540000e9#32
      ] },
  { words := [
        0xaa1a03e0#32, 0x52800022#32, 0xaa1b03e3#32, 0x94000000#32,
        0xaa0003fa#32, 0xb4001c40#32
      ] },
  { words := [
        0xb4000713#32
      ] },
  { words := [
        0x94000000#32, 0xaa1303e0#32, 0x52800021#32, 0x94000000#32,
        0xb4001b20#32
      ] },
  { words := [
        0xf9400fe1#32, 0xaa1303e2#32, 0xaa0003f6#32, 0x94000000#32,
        0xb4000618#32
      ] },
  { words := [
        0x94000000#32, 0xaa1803e0#32, 0x52800021#32, 0x94000000#32,
        0xb40017e0#32
      ] },
  { words := [
        0xf9400be1#32, 0xaa1803e2#32, 0xaa0003fc#32, 0x94000000#32,
        0x14000027#32
      ] },
  { words := [
        0xd100e3a9#32, 0xf85b03a1#32, 0xa900f328#32, 0xad408520#32,
        0x92800009#32, 0xf9000329#32, 0x3c818320#32, 0x3c828321#32,
        0xb4000081#32
      ] },
  { words := [
        0xaa1a03e0#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf94007e0#32, 0xb4000095#32
      ] },
  { words := [
        0xaa1503e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb40000b3#32
      ] },
  { words := [
        0xaa1403e0#32, 0xaa1303e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf100037f#32, 0x5400054d#32
      ] },
  { words := [
        0xaa1703e0#32, 0xaa1b03e1#32, 0x52800022#32, 0xa9574ff4#32,
        0xa95657f6#32, 0xa9555ff8#32, 0xa95467fa#32, 0xa9536ffc#32,
        0xa9527bfd#32, 0x910603ff#32, 0x14000000#32
      ] },
  { words := [
        0x52800036#32, 0xb5fffa58#32
      ] },
  { words := [
        0x5280003c#32
      ], hasTerm := false },
  { words := [
        0xf9401be8#32, 0xb9405fe9#32, 0xa9007338#32, 0xa9015b38#32,
        0xad400500#32, 0xb94027e8#32, 0xa9026b33#32, 0x290d2329#32,
        0xb9405be8#32, 0x3c838320#32, 0x3c848321#32, 0xf9001b3b#32,
        0xf9002f3f#32, 0x3901c328#32, 0xb40000b5#32
      ] },
  { words := [
        0xf94007e0#32, 0xaa1503e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xf94017fb#32, 0xb40000b3#32
      ] },
  { words := [
        0xaa1403e0#32, 0xaa1303e1#32, 0x52800022#32, 0x94000000#32
      ], hasTerm := false },
  { words := [
        0xb100077f#32, 0x54fffb01#32
      ] },
  { words := [
        0xa9574ff4#32, 0xa95657f6#32, 0xa9555ff8#32, 0xa95467fa#32,
        0xa9536ffc#32, 0xa9527bfd#32, 0x910603ff#32, 0xd65f03c0#32
      ] },
  { words := [
        0xd10143a0#32, 0x52800021#32, 0x52800022#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa97ba3ba#32, 0x17ffff23#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0xaa1503e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0xf85b03ba#32,
        0xcb160348#32, 0xeb0802bf#32, 0x54ffe4a9#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0xaa1503e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0xf85b03ba#32,
        0x17ffff1c#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1a03e1#32, 0x52800022#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0x17ffff1d#32
      ] },
  { words := [
        0xd10143a0#32, 0x52800022#32, 0x52800023#32, 0x52800024#32,
        0x94000000#32, 0xf85c03a1#32, 0x17ffff23#32
      ] },
  { words := [
        0xd10143a0#32, 0x52800022#32, 0x52800023#32, 0x52800024#32,
        0x94000000#32, 0xf85c03a1#32, 0x17ffff29#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0xaa1303e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0xf85b03a8#32,
        0xcb160108#32, 0xeb08027f#32, 0x54ffe589#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0xaa1303e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0x17ffff24#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0x52800022#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0x17ffff29#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0xaa1803e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0xf85b03a8#32,
        0xcb160108#32, 0xeb08031f#32, 0x54ffe589#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0xaa1803e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xf85c03b6#32, 0x17ffff24#32
      ] },
  { words := [
        0xd10143a0#32, 0xaa1603e1#32, 0x52800102#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa97bdbba#32, 0xf85b03a1#32,
        0x910022db#32, 0xf8366b5c#32, 0xeb1b003f#32, 0x54ffe628#32
      ] },
  { words := [
        0x17ffff36#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x90000000#32, 0x91000000#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0xaa1803e1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0xaa1303e1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0xa93ca3a0#32, 0x90000000#32, 0x91000000#32, 0x90000003#32,
        0x91000063#32, 0x90000004#32, 0x91000084#32, 0xd100e3a2#32,
        0x528003a1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0xaa1303e1#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true }
]

def wrongReceiverNewCompact : CompactFn :=
  { atomId := wrongReceiverNewAtomId
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
      (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, 4, 1), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
      0), (.sym
      "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
      false, 1, 2), (.sym "memcpy" false, 3, 1), (.atom
      rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
      0, 2, 1), (.atom
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 0), (.atom
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
      0, 7, 1), (.atom
      rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
      0, 1, 1)]
    relocs := [
      { offset := 0x50, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false, addend := 0 },
      { offset := 0x64, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x70, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x84, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x94, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0xa0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xb4, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0xfc, kind := .call26, target := .atom
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
          0, addend := 0 },
      { offset := 0x124, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x130, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x140, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x16c, kind := .call26, target := .atom
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
          0, addend := 0 },
      { offset := 0x1a4, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x1d0, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x204, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x238, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x268, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x294, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x2d4, kind := .call26, target := .atom
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x300, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x324, kind := .call26, target := .atom
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
          0, addend := 0 },
      { offset := 0x360, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
      { offset := 0x370, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x37c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x390, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x398, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x3a4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x3b8, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x3ec, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x400, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x414, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x448, kind := .jump26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4a0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4b8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4f8, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x518, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x544, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x568, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x584, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5a0, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5c0, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5ec, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x60c, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x62c, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x658, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x678, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x698, kind := .adrpHi21, target := .atom
          wrongReceiverNew_ro_10300Id 0, addend := 0 },
      { offset := 0x69c, kind := .addLo12, target := .atom
          wrongReceiverNew_ro_10300Id 0, addend := 0 },
      { offset := 0x6a0, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
          false, addend := 0 },
      { offset := 0x6ac, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x6b8, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x6c0, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId 0, addend := 0 },
      { offset := 0x6c4, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId 0, addend := 0 },
      { offset := 0x6c8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_250AtomId 0, addend := 0 },
      { offset := 0x6cc, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_250AtomId 0, addend := 0 },
      { offset := 0x6d0, kind := .adrpHi21, target := .atom
          wrongReceiverNew_ro_10301Id 0, addend := 0 },
      { offset := 0x6d4, kind := .addLo12, target := .atom
          wrongReceiverNew_ro_10301Id 0, addend := 0 },
      { offset := 0x6e0, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false, addend := 0 },
      { offset := 0x6ec, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" false, addend := 0
          },
      { offset := 0x6f8, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }
    ]
    blocks := wrongReceiverNewBlocks
    tail := [
      0x52800020#32, 0xaa1b03e1#32, 0x94000000#32
    ]
    hints := wrongReceiverNewHints }

def wrongReceiverNew_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure .trunc64to32 [9],  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure (.shl64Imm 32) [0],  -- %19
      .pure .or64 [3, 0],  -- %20
      .pure (.allocaAddr 0 52) [],  -- %21
      .store .X64 0 1,  -- effect
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 16],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [16],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.allocaAddr 0 36) [],  -- %27
      .storePair64 0 25 24,  -- effect
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 22],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 30],  -- %31
      .pure (.allocaAddr 0 28) [],  -- %32
      .store .X64 0 20,  -- effect
      .pure (.allocaAddr 0 20) [],  -- %33
      .store .X64 0 22,  -- effect
      .call 4 [10] 2,  -- %34..%35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [0, 2],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 3],  -- %39
      .pure (.allocaAddr 0 12) [],  -- %40
      .store .X64 0 11,  -- effect
      .pure .zext32to64 [14],  -- %41
      .pure .zext32to64 [15]  -- %42
    ],
    term := .condBr (.eqZero64 32) 5 [29, 33, 28, 3, 5, 1, 32, 11] 1 [32, 33, 29,
      28, 3, 5, 0, 11] }

def wrongReceiverNew_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 0 [2, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 70 [] 2 [11, 12, 0, 10, 9, 8, 7, 6, 5] }

def wrongReceiverNew_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .call 5 [12, 4, 2] 1,  -- %15
      .pure (.const64 0xffffffffffffffff#64) []  -- %16
    ],
    term := .condBr (.eqZero64 12) 6 [11, 10, 9, 15, 2, 16, 12, 0, 8, 16, 13] 3 [12,
      13, 11, 10, 9, 15, 2, 0, 8, 16, 13] }

def wrongReceiverNew_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [2, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 69 [] 4 [14, 15, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5]
      }

def wrongReceiverNew_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 14],  -- %17
      .call 5 [15, 4, 2] 1,  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 18]  -- %20
    ],
    term := .jump 7 [17, 16, 15, 14, 13, 0, 3, 19, 12, 11, 10, 9] }

def wrongReceiverNew_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.allocaAddr 0 56) [],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure (.allocaAddr 0 60) [],  -- %15
      .storePair64 0 15 14,  -- effect
      .pure .zext32to64 [1],  -- %16
      .pure .zext32to64 [3],  -- %17
      .pure (.shl64Imm 32) [0],  -- %18
      .pure .or64 [2, 0],  -- %19
      .pure (.allocaAddr 0 156) [],  -- %20
      .store .X64 0 1,  -- effect
      .pure .zext32to64 [6],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .zext32to64 [0],  -- %23
      .pure (.shl64Imm 32) [0],  -- %24
      .pure .or64 [3, 0],  -- %25
      .pure (.allocaAddr 0 164) [],  -- %26
      .store .X64 0 1,  -- effect
      .pure (.allocaAddr 0 76) [],  -- %27
      .storePair64 0 27 24,  -- effect
      .pure (.allocaAddr 0 92) [],  -- %28
      .storePair64 0 24 25,  -- effect
      .pure (.allocaAddr 0 108) [],  -- %29
      .storePair64 0 24 23,  -- effect
      .pure (.allocaAddr 0 124) [],  -- %30
      .storePair64 0 23 22,  -- effect
      .pure (.allocaAddr 0 60) [],  -- %31
      .call 9 [0] 1,  -- %32
      .pure (.const64 0x1#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .pure .addFlags64 [2, 1]  -- %35
    ],
    term := .condBr (.flags .CS 0) 68 [] 8 [3, 1, 33, 30, 35, 34, 32, 31, 26, 28,
      29, 25, 24] }

def wrongReceiverNew_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64],
    ops := [
      .pure (.const64 0x9#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure .sub64 [0, 13],  -- %15
      .pure .subFlags64 [1, 14]  -- %16
    ],
    term := .condBr (.flags .CC 0) 68 [] 9 [2, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4]
      }

def wrongReceiverNew_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 11 63) 12 [10, 9, 11, 8, 7, 6, 5, 4, 3, 2, 1, 0] 10
      [] }

def wrongReceiverNew_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4) [],  -- %14
      .store .X64 0 13,  -- effect
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 13],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .zext32to64 [1],  -- %19
      .call 0 [3, 0] 1  -- %20
    ],
    term := .condBr (.eqZero64 0) 11 [] 13 [0, 18, 17, 16, 15, 14, 13, 12, 11, 10,
      9] }

def wrongReceiverNew_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const32 0x4#32) [],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14],  -- %15
      .pure (.allocaAddr 0 252) [],  -- %16
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .storePair64 0 17 18,  -- effect
      .pure (.shl32Imm 4) [6],  -- %19
      .pure .or32 [6, 0],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure (.allocaAddr 0 252) [],  -- %22
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .pure .zext32to64 [3],  -- %25
      .store .X64 1 0,  -- effect
      .store .B8 25 5,  -- effect
      .pure (.allocaAddr 0 60) [],  -- %26
      .call 9 [0] 1,  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure (.const64 0x7ffffffffffffffe#64) [],  -- %29
      .pure .or64 [1, 0],  -- %30
      .pure .sub64 [3, 0],  -- %31
      .pure .subFlags64 [4, 1]  -- %32
    ],
    term := .condBr (.flags .HI 0) 71 [] 14 [31, 17, 30, 29, 28, 27, 26, 25, 24, 23,
      22] }

def wrongReceiverNew_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .sub64 [13, 0],  -- %14
      .pure .subFlags64 [14, 1]  -- %15
    ],
    term := .condBr (.flags .EQ 0) 55 [13, 12, 11, 10, 3, 9, 8, 7, 6, 5] 15 [14, 13,
      12, 11, 10, 3, 9, 8, 7, 6, 5] }

def wrongReceiverNew_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 16 [12, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

def wrongReceiverNew_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.const32 0xa#32) [],  -- %12
      .pure .add64 [12, 11],  -- %13
      .store .B8 0 1,  -- effect
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 14],  -- %17
      .pure (.allocaAddr 0 252) [],  -- %18
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 5,  -- effect
      .pure (.allocaAddr 0 172) [],  -- %21
      .call 6 [4, 0] 1,  -- %22
      .pure (.allocaAddr 0 252) [],  -- %23
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .X64 false true 0,  -- %26
      .pure (.allocaAddr 0 252) [],  -- %27
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure .sub64 [0, 4],  -- %31
      .pure .sub64 [29, 0],  -- %32
      .pure .subFlags64 [30, 1]  -- %33
    ],
    term := .condBr (.flags .HI 0) 56 [7, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22] 17
      [31, 3, 7, 30, 29, 28, 27, 26, 25, 24, 23, 22] }

def wrongReceiverNew_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 11) 19 [10, 9, 7, 6, 5, 8, 4, 3, 11, 2, 1, 0] 18 [8,
      11, 9, 10, 7, 6, 5, 4, 3, 2, 1, 0] }

def wrongReceiverNew_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %12
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 16],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 17],  -- %19
      .pure .add64 [4, 17],  -- %20
      .call 5 [0, 3, 1] 1,  -- %21
      .pure .add64 [19, 20],  -- %22
      .pure (.allocaAddr 0 252) [],  -- %23
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .store .X64 0 3  -- effect
    ],
    term := .jump 19 [22, 3, 21, 20, 19, 25, 18, 17, 24, 16, 15, 14] }

def wrongReceiverNew_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure .sub64 [11, 10],  -- %12
      .pure .subFlags64 [12, 11]  -- %13
    ],
    term := .condBr (.flags .EQ 0) 58 [13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] 20 [12,
      11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

def wrongReceiverNew_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x10#32) [],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure .add64 [3, 17],  -- %18
      .store .B8 0 3,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 252) [],  -- %21
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 6,  -- effect
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [0, 4],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure (.allocaAddr 0 172) [],  -- %27
      .call 6 [1, 0] 1,  -- %28
      .pure (.allocaAddr 0 252) [],  -- %29
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .X64 false true 0,  -- %32
      .pure (.allocaAddr 0 252) [],  -- %33
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .load .X64 false true 0,  -- %36
      .pure .sub64 [0, 4],  -- %37
      .pure .subFlags64 [1, 5]  -- %38
    ],
    term := .condBr (.flags .EQ 0) 59 [6, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28] 21
      [6, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28] }

def wrongReceiverNew_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x18#32) [],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure .add64 [3, 17],  -- %18
      .store .B8 0 3,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 252) [],  -- %21
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 6,  -- effect
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [0, 4],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure (.allocaAddr 0 172) [],  -- %27
      .call 6 [1, 0] 1,  -- %28
      .pure (.allocaAddr 0 252) [],  -- %29
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .X64 false true 0,  -- %32
      .pure (.allocaAddr 0 252) [],  -- %33
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .load .X64 false true 0,  -- %36
      .pure .sub64 [0, 4],  -- %37
      .pure .subFlags64 [1, 5]  -- %38
    ],
    term := .condBr (.flags .EQ 0) 60 [6, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28] 22
      [6, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28] }

def wrongReceiverNew_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x22#32) [],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 17],  -- %19
      .pure .add64 [5, 19],  -- %20
      .store .B8 0 5,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %21
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 172) [],  -- %24
      .call 6 [5, 0] 1,  -- %25
      .pure (.allocaAddr 0 252) [],  -- %26
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 252) [],  -- %30
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .load .X64 false true 0,  -- %33
      .pure .sub64 [0, 4],  -- %34
      .pure .sub64 [33, 0],  -- %35
      .pure .subFlags64 [34, 1]  -- %36
    ],
    term := .condBr (.flags .HI 0) 61 [7, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26] 23
      [35, 33, 32, 34, 7, 31, 30, 29, 28, 27, 26] }

def wrongReceiverNew_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 10) 25 [9, 8, 6, 5, 4, 3, 10, 2, 7, 1, 0] 24 [7, 10,
      6, 9, 8, 5, 4, 3, 2, 1, 0] }

def wrongReceiverNew_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 15],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 16],  -- %18
      .pure .add64 [4, 16],  -- %19
      .call 5 [0, 3, 1] 1,  -- %20
      .pure .add64 [18, 19],  -- %21
      .pure (.allocaAddr 0 252) [],  -- %22
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .X64 0 3  -- effect
    ],
    term := .jump 25 [21, 20, 3, 19, 18, 17, 23, 16, 24, 15, 14] }

def wrongReceiverNew_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .addFlags64 [12, 1]  -- %13
    ],
    term := .condBr (.flags .EQ 0) 30 [11, 10, 12, 8, 7, 13, 5, 9, 6, 4, 3] 26 [11,
      9, 6, 10, 12, 8, 7, 13, 5, 4, 3] }

def wrongReceiverNew_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .sub64 [0, 14],  -- %15
      .pure .subFlags64 [1, 15]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 63 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 27
      [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

def wrongReceiverNew_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const64 0x1#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 16],  -- %18
      .pure (.const32 0x2a#32) [],  -- %19
      .pure .add64 [5, 19],  -- %20
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %21
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 172) [],  -- %24
      .call 6 [6, 0] 1,  -- %25
      .pure (.allocaAddr 0 252) [],  -- %26
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 252) [],  -- %30
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .load .X64 false true 0,  -- %33
      .pure .sub64 [0, 4],  -- %34
      .pure .sub64 [33, 0],  -- %35
      .pure .subFlags64 [34, 1]  -- %36
    ],
    term := .condBr (.flags .HI 0) 64 [7, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26] 28
      [35, 7, 34, 33, 32, 31, 30, 29, 28, 27, 26] }

def wrongReceiverNew_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 10) 30 [9, 7, 6, 5, 4, 3, 2, 10, 8, 1, 0] 29 [8, 10,
      9, 7, 6, 5, 4, 3, 2, 1, 0] }

def wrongReceiverNew_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 15],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 16],  -- %18
      .pure .add64 [4, 16],  -- %19
      .call 5 [0, 3, 1] 1,  -- %20
      .pure .add64 [18, 19],  -- %21
      .pure (.allocaAddr 0 252) [],  -- %22
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .X64 0 3  -- effect
    ],
    term := .jump 30 [3, 21, 20, 19, 18, 17, 16, 23, 24, 15, 14] }

def wrongReceiverNew_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.allocaAddr 0 20) [],  -- %15
      .loadPair64 0,  -- %16..%17
      .pure (.allocaAddr 0 36) [],  -- %18
      .loadPair64 0,  -- %19..%20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 7],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 23],  -- %24
      .pure (.allocaAddr 0 196) [],  -- %25
      .call 8 [0, 9, 8, 6, 5, 3, 1] 1,  -- %26
      .pure (.allocaAddr 0 252) [],  -- %27
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .loadPair64 0,  -- %30..%31
      .pure (.const64 0x2#64) [],  -- %32
      .pure .add64 [2, 0],  -- %33
      .pure .addFlags64 [3, 1]  -- %34
    ],
    term := .condBr (.flags .NE 0) 39 [33, 4, 3, 32, 31, 20, 30, 29, 28, 26] 31 [34,
      3, 20, 30, 27, 25, 24, 33, 31, 32, 28, 26] }

def wrongReceiverNew_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %12
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure .sub64 [0, 15],  -- %16
      .pure (.const64 0x7#64) [],  -- %17
      .pure .sub64 [1, 0],  -- %18
      .pure .subFlags64 [2, 1]  -- %19
    ],
    term := .condBr (.flags .LS 0) 66 [19, 18, 16, 15, 14, 13, 12, 11, 10, 9, 8] 32
      [19, 17, 18, 4, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

def wrongReceiverNew_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure .add64 [13, 14],  -- %15
      .store .X64 0 13,  -- effect
      .pure .sub64 [12, 1],  -- %16
      .pure .subFlags64 [13, 2]  -- %17
    ],
    term := .condBr (.flags .LS 0) 34 [13, 12, 11, 10, 9, 16, 3, 8, 7, 6, 5] 33 [16,
      3, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

def wrongReceiverNew_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 10) 47 [9, 7, 6, 10, 5, 4, 3, 2, 1, 0] 35 [10, 8, 9,
      6, 5, 4, 3, 7, 2, 1, 0] }

def wrongReceiverNew_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [2, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 72 [] 36 [14, 15, 0, 13, 12, 11, 10, 9, 8, 7, 6,
      5] }

def wrongReceiverNew_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .call 5 [13, 15, 2] 1  -- %16
    ],
    term := .condBr (.eqZero64 13) 48 [12, 13, 1, 15, 11, 10, 9, 7, 6, 5] 37 [13, 8,
      12, 1, 15, 11, 10, 9, 7, 6, 5] }

def wrongReceiverNew_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 3 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [2, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 69 [] 38 [14, 15, 0, 13, 12, 11, 10, 9, 8, 7, 6,
      5] }

def wrongReceiverNew_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .call 5 [13, 15, 2] 1  -- %16
    ],
    term := .jump 49 [13, 15, 1, 12, 11, 10, 9, 8, 7, 6, 5] }

def wrongReceiverNew_ir_46 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .zext32to64 [0]  -- %7
    ],
    term := .tailCall 1 [4, 2, 0] }

def wrongReceiverNew_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 56) [],  -- %13
      .load .W32 false false 0,  -- %14
      .storePair64 14 13 12,  -- effect
      .pure (.const64 0x10#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .storePair64 0 15 13,  -- effect
      .loadPairQ 4,  -- %17..%18
      .pure (.allocaAddr 0 0) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const64 0x20#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .storePair64 0 18 17,  -- effect
      .pure .zext32to64 [8],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure (.shl64Imm 32) [0],  -- %25
      .pure .or64 [2, 0],  -- %26
      .pure (.const64 0x68#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .X64 0 2,  -- effect
      .pure (.allocaAddr 0 52) [],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x38#64) [],  -- %31
      .pure .add64 [31, 0],  -- %32
      .storeQ 0 15,  -- effect
      .pure (.const64 0x48#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .storeQ 0 16,  -- effect
      .pure (.const64 0x30#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .store .X64 0 30,  -- effect
      .pure (.const64 0x58#64) [],  -- %37
      .pure .add64 [37, 0],  -- %38
      .pure (.const64 0x0#64) [],  -- %39
      .store .X64 1 0,  -- effect
      .pure (.const64 0x70#64) [],  -- %40
      .pure .add64 [40, 0],  -- %41
      .store .B8 0 11  -- effect
    ],
    term := .condBr (.eqZero64 34) 51 [37, 32, 31] 50 [33, 34, 37, 32, 31] }

def wrongReceiverNew_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 1 [8, 2, 0] 0  -- call (void)
    ],
    term := .jump 51 [6, 5, 4] }

def wrongReceiverNew_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %3
      .load .X64 false true 0  -- %4
    ],
    term := .condBr (.eqZero64 4) 53 [0, 2] 52 [3, 4, 0, 2] }

def wrongReceiverNew_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 53 [7, 6] }

def wrongReceiverNew_ir_53 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure .addFlags64 [3, 1]  -- %4
    ],
    term := .condBr (.flags .NE 0) 46 [3, 4] 54 [] }

def wrongReceiverNewIrOverrides : List (Nat × BasicBlock) :=
  [(0, wrongReceiverNew_ir_0), (1, wrongReceiverNew_ir_1), (2, wrongReceiverNew_ir_2), (3, wrongReceiverNew_ir_3), (4, wrongReceiverNew_ir_4), (7, wrongReceiverNew_ir_7), (8, wrongReceiverNew_ir_8), (9, wrongReceiverNew_ir_9), (12, wrongReceiverNew_ir_12), (13, wrongReceiverNew_ir_13), (14, wrongReceiverNew_ir_14), (15, wrongReceiverNew_ir_15), (16, wrongReceiverNew_ir_16), (17, wrongReceiverNew_ir_17), (18, wrongReceiverNew_ir_18), (19, wrongReceiverNew_ir_19), (20, wrongReceiverNew_ir_20), (21, wrongReceiverNew_ir_21), (22, wrongReceiverNew_ir_22), (23, wrongReceiverNew_ir_23), (24, wrongReceiverNew_ir_24), (25, wrongReceiverNew_ir_25), (26, wrongReceiverNew_ir_26), (27, wrongReceiverNew_ir_27), (28, wrongReceiverNew_ir_28), (29, wrongReceiverNew_ir_29), (30, wrongReceiverNew_ir_30), (31, wrongReceiverNew_ir_31), (32, wrongReceiverNew_ir_32), (34, wrongReceiverNew_ir_34), (35, wrongReceiverNew_ir_35), (36, wrongReceiverNew_ir_36), (37, wrongReceiverNew_ir_37), (38, wrongReceiverNew_ir_38), (46, wrongReceiverNew_ir_46), (49, wrongReceiverNew_ir_49), (50, wrongReceiverNew_ir_50), (51, wrongReceiverNew_ir_51), (52, wrongReceiverNew_ir_52), (53, wrongReceiverNew_ir_53)]

def wrongReceiverNewAtom : CodeAtom := wrongReceiverNewCompact.atom
def wrongReceiverNewMachCFG : FnMachCFG := wrongReceiverNewCompact.machCFG
def wrongReceiverNewIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [252]
    blocks := wrongReceiverNewCompact.irBlocks wrongReceiverNewIrOverrides }

private theorem wrongReceiverNew_meta_ok :
    checkFnCertMeta wrongReceiverNewAtom wrongReceiverNewMachCFG wrongReceiverNewHints wrongReceiverNewIR
      wrongReceiverNewCompact.chunks wrongReceiverNewCompact.tailBytes wrongReceiverNewCompact.blockOffs = true := by
  decide +kernel

private theorem wrongReceiverNew_mach_c0 :
    (((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).drop 0).take 16).all
      wrongReceiverNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongReceiverNew_lift_c0 :
    ((((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).zipIdx 0).drop 0).take 16).all
      (wrongReceiverNewCompact.checkLiftEntryDirect wrongReceiverNewCompact.blockOffs wrongReceiverNewIrOverrides) = true := by
  decide +kernel
private theorem wrongReceiverNew_mach_c1 :
    (((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).drop 16).take 16).all
      wrongReceiverNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongReceiverNew_lift_c1 :
    ((((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).zipIdx 0).drop 16).take 16).all
      (wrongReceiverNewCompact.checkLiftEntryDirect wrongReceiverNewCompact.blockOffs wrongReceiverNewIrOverrides) = true := by
  decide +kernel
private theorem wrongReceiverNew_mach_c2 :
    (((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).drop 32).take 16).all
      wrongReceiverNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongReceiverNew_lift_c2 :
    ((((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).zipIdx 0).drop 32).take 16).all
      (wrongReceiverNewCompact.checkLiftEntryDirect wrongReceiverNewCompact.blockOffs wrongReceiverNewIrOverrides) = true := by
  decide +kernel
private theorem wrongReceiverNew_mach_c3 :
    (((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).drop 48).take 16).all
      wrongReceiverNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongReceiverNew_lift_c3 :
    ((((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).zipIdx 0).drop 48).take 16).all
      (wrongReceiverNewCompact.checkLiftEntryDirect wrongReceiverNewCompact.blockOffs wrongReceiverNewIrOverrides) = true := by
  decide +kernel
private theorem wrongReceiverNew_mach_c4 :
    (((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).drop 64).take 16).all
      wrongReceiverNewCompact.checkMachEntry = true := by
  decide +kernel
private theorem wrongReceiverNew_lift_c4 :
    ((((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).zipIdx 0).drop 64).take 16).all
      (wrongReceiverNewCompact.checkLiftEntryDirect wrongReceiverNewCompact.blockOffs wrongReceiverNewIrOverrides) = true := by
  decide +kernel

theorem wrongReceiverNew_decompiled :
    checkFnDecompiled wrongReceiverNewAtom wrongReceiverNewMachCFG wrongReceiverNewHints wrongReceiverNewIR = true := by
  refine wrongReceiverNewCompact.checkFnDecompiled_ok_direct wrongReceiverNewIR wrongReceiverNewIrOverrides rfl wrongReceiverNew_meta_ok (by decide) ?_ ?_ (by decide)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact wrongReceiverNew_mach_c0
    | 1 => exact wrongReceiverNew_mach_c1
    | 2 => exact wrongReceiverNew_mach_c2
    | 3 => exact wrongReceiverNew_mach_c3
    | 4 => exact wrongReceiverNew_mach_c4
    | _ + 5 =>
      have hlen : (wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).length ≤ 80 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact wrongReceiverNew_lift_c0
    | 1 => exact wrongReceiverNew_lift_c1
    | 2 => exact wrongReceiverNew_lift_c2
    | 3 => exact wrongReceiverNew_lift_c3
    | 4 => exact wrongReceiverNew_lift_c4
    | _ + 5 =>
      have hlen : ((wrongReceiverNewCompact.blockOffs.zip wrongReceiverNewCompact.blocks).zipIdx 0).length ≤ 80 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem wrongReceiverNew_all64 : wrongReceiverNewHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp
