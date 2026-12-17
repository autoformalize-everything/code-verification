/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Arm64.V4
public import ProofLib.Arm64.Testing.V4.Pilots.CtCert1

/-!
# ProofLib V4 Constant-Time Pilot Cert 2 (`L1 -> L2`, `.traced`) Fixtures

Auto-generated deterministically by `arm64-decompile --v4 --v4-leak-model traced` for
`fieldFromBytesCt` and `fieldSqrDitLoop`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 4512

namespace ProofLib.Arm64.Testing.V4.Pilots.Ct

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4

@[expose] public def fieldFromBytesCt_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [2, 0],
        Op.load .w64 0,
        Op.load .w128 6,
        Op.store .w128 8 0,
        Op.pure (.const .w64 (9223372036854775807#64)) [],
        Op.pure (.bin .and .w64) [2, 0],
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [11, 0],
        Op.store .w64 0 8,
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.store .w64 0 4,
      ],
      term := Term.ret [] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def fieldFromBytesCt_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def fieldFromBytesCt_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `fieldFromBytesCt` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #0 `arg0` (.mut, len=symbolic, publicBase=true)
  - origin #1 `arg1` (.immut q, len=symbolic, publicBase=true)
Memory accesses (6):
  - b0.s2 load .w64 via v3 -> arg1 + 16 (8B)
  - b0.s5 load .w64 via v6 -> arg1 + 24 (8B)
  - b0.s6 load .w128 via v1 -> arg1 (16B)
  - b0.s7 store .w128 via v0 -> arg0 (16B)
  - b0.s12 store .w64 via v12 -> arg0 + 16 (8B)
  - b0.s15 store .w64 via v14 -> arg0 + 24 (8B)
-/
@[expose] public def fieldFromBytesCt_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.mut, none, true),
  (1, "arg1", Kind.immut .discarded, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `fieldFromBytesCt_l2`. -/
public theorem fieldFromBytesCt_l2_wf :
    fieldFromBytesCt_l2.wf arm64RawTable fieldFromBytesCt_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def fieldFromBytesCt_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers fieldFromBytesCt_l2 fieldFromBytesCt_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem fieldFromBytesCt_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    fieldFromBytesCt_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .traced ctx hPers fieldFromBytesCt_l1

@[expose] public def fieldSqrDitLoop_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (38#64)) [],
        Op.pure (.const .w64 (19#64)) [],
      ],
      term := Term.br 1 [6, 5, 4, 3, 2, 1, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [7, 6],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [9, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [11, 8],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [13, 10],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [15, 13],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [17, 15],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [18, 17],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [20, 19],
        Op.pure (.bin .add .w64) [12, 5],
        Op.pure (.ovf .addU .w64) [13, 6],
        Op.pure (.adc .w64) [11, 6, 0],
        Op.pure (.adcCarry .w64) [12, 7, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [5, 0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [27, 26],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [29, 28],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [32, 30],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [34, 32],
        Op.pure (.bin .add .w64) [11, 15],
        Op.pure (.ovf .addU .w64) [12, 16],
        Op.pure (.adc .w64) [24, 10, 0],
        Op.pure (.adcCarry .w64) [25, 11, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [5, 0, 1],
        Op.pure (.bin .add .w64) [3, 7],
        Op.pure (.ovf .addU .w64) [4, 8],
        Op.pure (.adc .w64) [13, 2, 0],
        Op.pure (.adcCarry .w64) [14, 3, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [15, 0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [49, 49],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [51, 51],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [52, 52],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [54, 54],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [55, 55],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [57, 57],
        Op.pure (.bin .add .w64) [51, 51],
        Op.pure (.ovf .addU .w64) [52, 52],
        Op.pure (.adc .w64) [39, 39, 0],
        Op.pure (.adcCarry .w64) [40, 40, 1],
        Op.pure (.adc .w64) [27, 27, 0],
        Op.pure (.adcCarry .w64) [28, 28, 1],
        Op.pure (.adc .w64) [23, 23, 0],
        Op.pure (.adcCarry .w64) [24, 24, 1],
        Op.pure (.adc .w64) [23, 23, 0],
        Op.pure (.adcCarry .w64) [24, 24, 1],
        Op.pure (.adc .w64) [22, 22, 0],
        Op.pure (.adcCarry .w64) [23, 23, 1],
        Op.pure .boolNot [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.select (.int .w64)) [4, 3, 0],
        Op.pure (.bin .add .w64) [17, 26],
        Op.pure (.ovf .addU .w64) [18, 27],
        Op.pure (.adc .w64) [17, 25, 0],
        Op.pure (.adcCarry .w64) [18, 26, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [80, 80],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [82, 82],
        Op.pure (.adc .w64) [21, 30, 4],
        Op.pure (.adcCarry .w64) [22, 31, 5],
        Op.pure (.adc .w64) [21, 29, 0],
        Op.pure (.adcCarry .w64) [22, 30, 1],
        Op.pure (.adc .w64) [21, 30, 0],
        Op.pure (.adcCarry .w64) [22, 31, 1],
        Op.pure (.adc .w64) [21, 7, 0],
        Op.pure (.adcCarry .w64) [22, 8, 1],
        Op.pure (.adc .w64) [16, 8, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [91, 7],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [93, 9],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [95, 9],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [97, 11],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [99, 11],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [101, 13],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [103, 13],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [105, 15],
        Op.pure (.bin .add .w64) [60, 13],
        Op.pure (.ovf .addU .w64) [61, 14],
        Op.pure (.adc .w64) [34, 11, 0],
        Op.pure (.adcCarry .w64) [35, 12, 1],
        Op.pure (.adc .w64) [34, 9, 0],
        Op.pure (.adcCarry .w64) [35, 10, 1],
        Op.pure (.adc .w64) [30, 7, 0],
        Op.pure (.adcCarry .w64) [31, 8, 1],
        Op.pure .boolNot [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.select (.int .w64)) [4, 3, 0],
        Op.pure (.bin .add .w64) [7, 18],
        Op.pure (.ovf .addU .w64) [8, 19],
        Op.pure (.adc .w64) [2, 16, 0],
        Op.pure (.ovf .addU .w64) [2, 2],
        Op.pure (.const .w64 (9223372036854775807#64)) [],
        Op.pure (.bin .and .w64) [4, 0],
        Op.pure (.adc .w64) [3, 3, 2],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [127, 1],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .add .w64) [23, 0],
        Op.pure (.ovf .addU .w64) [24, 1],
        Op.pure (.adc .w64) [23, 38, 0],
        Op.pure (.adcCarry .w64) [24, 39, 1],
        Op.pure (.adc .w64) [23, 36, 0],
        Op.pure (.adcCarry .w64) [24, 37, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [11, 0, 1],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [140, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 1 [11, 9, 7, 4, 2, 142, 141] 2 [11, 9] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
      ],
      term := Term.ret [1, 0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def fieldSqrDitLoop_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def fieldSqrDitLoop_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 1), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 113)]

/-- Legible `OriginMem` hints for `fieldSqrDitLoop` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def fieldSqrDitLoop_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `fieldSqrDitLoop_l2`. -/
public theorem fieldSqrDitLoop_l2_wf :
    fieldSqrDitLoop_l2.wf arm64RawTable fieldSqrDitLoop_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def fieldSqrDitLoop_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers fieldSqrDitLoop_l2 fieldSqrDitLoop_l1

end ProofLib.Arm64.Testing.V4.Pilots.Ct
