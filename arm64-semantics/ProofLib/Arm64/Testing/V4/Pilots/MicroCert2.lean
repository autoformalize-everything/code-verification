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
public import ProofLib.Arm64.Testing.V4.Pilots.MicroCert1

/-!
# ProofLib V4 Micro Pilot Cert 2 (`L1 -> L2`) Fixtures

Auto-generated deterministically by `arm64-decompile --v4 --v4-leak-model erased` for
`asciiUpperBuf`, `countDelims`, and `byteCopy`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.Pilots.Micro

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4

@[expose] public def asciiUpperBuf_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 3 [3, 2] 1 [] },
    { params := [],
      ops := [
      ],
      term := Term.ret [] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [6, 0],
      ],
      term := Term.condBr 2 1 [] 3 [0, 4] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 1,
        Op.pure (.zext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (97#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (25#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .uge .w32) [3, 2],
        Op.pure (.cmp .ne .w32) [2, 1],
        Op.pure .boolAnd [1, 0],
      ],
      term := Term.condBr 0 2 [15, 14] 4 [15, 14, 11] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (32#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w8) [0],
        Op.store .w8 7 0,
      ],
      term := Term.br 2 [7, 6] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def asciiUpperBuf_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def asciiUpperBuf_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 1), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 6)]

/-- Legible `OriginMem` hints for `asciiUpperBuf` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
Memory accesses (2):
  - b3.s0 load .w8 via v15 -> <flat-fallback> [flat]
  - b4.s5 store .w8 via v34 -> <flat-fallback> [flat]
-/
@[expose] public def asciiUpperBuf_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `asciiUpperBuf_l2`. -/
public theorem asciiUpperBuf_l2_wf :
    asciiUpperBuf_l2.wf arm64RawTable asciiUpperBuf_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def asciiUpperBuf_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers asciiUpperBuf_l2 asciiUpperBuf_l1

@[expose] public def countDelims_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [4, 0],
      ],
      term := Term.condBr 0 2 [2] 1 [6, 5, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w8 4,
        Op.pure (.zext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (10#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [11, 0],
        Op.pure (.select (.int .w64)) [2, 12, 0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [15, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 1 [15, 2, 4] 2 [4] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def countDelims_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def countDelims_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 2), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 8)]

/-- Legible `OriginMem` hints for `countDelims` (untrusted; checked against `Resolves`/`InstOk`).
Origins (1):
  - origin #0 `arg0` (.immut q, len=symbolic, publicBase=true)
Memory accesses (1):
  - b1.s2 load .w8 via v7 -> arg0 + <varying> (1B)
-/
@[expose] public def countDelims_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.immut .discarded, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `countDelims_l2`. -/
public theorem countDelims_l2_wf :
    countDelims_l2.wf arm64RawTable countDelims_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def countDelims_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers countDelims_l2 countDelims_l1

@[expose] public def byteCopy_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [2, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.pure (.cmp .ult .w64) [5, 4],
        Op.pure .boolOr [0, 1],
      ],
      term := Term.condBr 0 5 [7, 6, 5] 1 [7, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 8 [] 2 [4, 3, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [2, 0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [5, 0],
      ],
      term := Term.br 3 [4, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
        Op.pure (.bin .add .w64) [3, 4],
        Op.load .w8 0,
        Op.pure (.zext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [9, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .add .w64) [9, 7],
        Op.pure (.trunc .w64 .w8) [4],
        Op.store .w8 1 0,
        Op.pure (.cmp .ne .w64) [3, 2],
      ],
      term := Term.condBr 0 3 [4, 13, 12] 4 [] },
    { params := [],
      ops := [
      ],
      term := Term.br 8 [] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 8 [] 6 [4, 3, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
      ],
      term := Term.br 7 [3, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w8 4,
        Op.pure (.zext .w8 .w32) [0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [7, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [9, 0],
        Op.pure (.trunc .w64 .w8) [5],
        Op.store .w8 11 0,
        Op.pure (.cmp .ne .w64) [4, 3],
      ],
      term := Term.condBr 0 7 [10, 5, 2] 8 [] },
    { params := [],
      ops := [
      ],
      term := Term.ret [] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def byteCopy_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def byteCopy_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 3), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 11)]

/-- Legible `OriginMem` hints for `byteCopy` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #0 `arg0` (.mut, len=symbolic, publicBase=true)
  - origin #1 `arg1` (.immut q, len=symbolic, publicBase=true)
Memory accesses (4):
  - b3.s3 load .w8 via v28 -> arg1 + v23 - 1 (1B) [flat]
  - b3.s11 store .w8 via v39 -> arg0 + v27 - 1 (1B) [flat]
  - b7.s2 load .w8 via v52 -> arg1 + <varying> (1B)
  - b7.s11 store .w8 via v54 -> <flat-fallback> [flat]
-/
@[expose] public def byteCopy_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.mut, none, true),
  (1, "arg1", Kind.immut .discarded, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `byteCopy_l2`. -/
public theorem byteCopy_l2_wf :
    byteCopy_l2.wf arm64RawTable byteCopy_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def byteCopy_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers byteCopy_l2 byteCopy_l1

end ProofLib.Arm64.Testing.V4.Pilots.Micro
