/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

/-!
# Placement-Generic ProofLib V4 AtomBridge Meta for `bridgeDemoSharded` (2 shards)
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 4096

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

/-- Entry AAPCS64 calling convention for `bridgeDemoSharded` (`CallConv Arm64Loc`). -/
@[expose] public def bridgeDemoSharded_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `bridgeDemoSharded`. -/
@[expose] public def bridgeDemoSharded_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, bridgeDemoSharded_cc),
  (1, {
    argLocs := [Arm64Loc.x0],
    retLocs := [Arm64Loc.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [(.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `bridgeDemoSharded`. -/
@[expose] public def bridgeDemoSharded_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (bridgeDemoSharded_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `bridgeDemoSharded` (`checkArm64Atom`). -/
@[expose] public def bridgeDemoSharded_hints : Arm64AtomHints := {
  frameSize := 32,
  maxCalleeStack := 32,
  chunks := [.localAlloca 0 16, .saved, .saved],
  spills := [{ slot := 0, offsetFromEntrySp := (-32), size := 16 }],
  callees := [
    { sym := 1, target := .atom helperAtomId 0, addend := (0), ccId := 1, stackNeed := 32, flavor := .sysv },
  ],
  blocks := [
    { off := 0x0, insnsLen := 4, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp bridgeDemoSharded_cc, retState := .inReg, freeSlots := [(-16), (-8)], dead := false },
    { off := 0x10, insnsLen := 4, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (-32), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
    { off := 0x20, insnsLen := 1, entryLocs := [], spOff := (-32), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
    { off := 0x24, insnsLen := 3, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (-32), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
  ],
  syms := [
    { sym := 0, target := .sym "kData" false, addend := (0) },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `bridgeDemoSharded`. -/
@[expose] public def bridgeDemoSharded_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 16, align := 16 }],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (0)) [],
        Op.store .w64 0 1,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [2, 0],
      ],
      term := Term.condBr 0 2 [] 1 [3] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.call 1 1 [1],
      ],
      term := Term.br 3 [0] },
    { params := [],
      ops := [
        Op.pure (.allocaAddr 0 (0)) [],
        Op.load .w64 0,
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
  ]
}

end ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded
