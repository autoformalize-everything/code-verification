/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Arm64.V4

/-!
# ProofLib V4 Micro Pilot Cert 1 (`L0 -> L1`) Fixtures

Auto-generated deterministically by `arm64-decompile --v4 --v4-leak-model erased` for three
compiled AArch64 micro (`<100i`) atoms:
- `asciiUpperBuf` (12 insns, 5 blocks): in-place mutable-buffer ASCII uppercasing loop
- `countDelims` (9 insns, 3 blocks): read-only byte-counting loop
- `byteCopy` (18 insns, 9 blocks): overlapping forward/backward byte copy
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.Pilots.Micro

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def asciiUpperBuf_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def asciiUpperBuf_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xb50000a1#32],
      staticPcs := [0x0#64] },
    { addr := 0x4#64,
      insns := [0xd65f03c0#32],
      staticPcs := [0x4#64] },
    { addr := 0x8#64,
      insns := [0xf1000421#32, 0x91000400#32, 0x54ffffa0#32],
      staticPcs := [0x8#64, 0xc#64, 0x10#64] },
    { addr := 0x14#64,
      insns := [0x39400008#32, 0x51018509#32, 0x7100653f#32, 0x54ffff48#32],
      staticPcs := [0x14#64, 0x18#64, 0x1c#64, 0x20#64] },
    { addr := 0x24#64,
      insns := [0x51008108#32, 0x39000008#32, 0x17fffff7#32],
      staticPcs := [0x24#64, 0x28#64, 0x2c#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def asciiUpperBuf_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem asciiUpperBuf_prologue_valid :
    PrologueShape.isValidArm64 asciiUpperBuf_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `asciiUpperBuf` (`ProofLib.V4.CallConv`). -/
@[expose] public def asciiUpperBuf_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64)],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `asciiUpperBuf` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def asciiUpperBuf_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (asciiUpperBuf_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def asciiUpperBuf_l1 : V4Fn := {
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
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [9, 0],
      ],
      term := Term.condBr 4 1 [] 3 [0, 7] },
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
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 2 [18, 17] 4 [18, 17, 14] },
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

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def asciiUpperBuf_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable asciiUpperBuf_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((asciiUpperBuf_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable asciiUpperBuf_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Static well-formedness check (`V4Fn.wf`) for `asciiUpperBuf_l1`. -/
public theorem asciiUpperBuf_l1_wf :
    asciiUpperBuf_l1.wf arm64RawTable asciiUpperBuf_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `asciiUpperBuf` under `LeakModel .erased`. -/
public theorem asciiUpperBuf_cert1_structural_ok :
    checkL0L1 asciiUpperBuf_structuralCheck asciiUpperBuf_l0 asciiUpperBuf_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `asciiUpperBuf` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem asciiUpperBuf_cert1_blocks_ok :
    L0L1BlocksOk asciiUpperBuf_structuralCheck asciiUpperBuf_l0 asciiUpperBuf_l1 :=
  l0L1BlocksOk_of_check asciiUpperBuf_structuralCheck asciiUpperBuf_l0 asciiUpperBuf_l1 asciiUpperBuf_cert1_structural_ok

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def countDelims_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def countDelims_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xaa1f03e8#32, 0xb40000c1#32],
      staticPcs := [0x0#64, 0x4#64] },
    { addr := 0x8#64,
      insns := [0x38401409#32, 0x7100293f#32, 0x9a881508#32, 0xf1000421#32, 0x54ffff81#32],
      staticPcs := [0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64] },
    { addr := 0x1c#64,
      insns := [0xaa0803e0#32, 0xd65f03c0#32],
      staticPcs := [0x1c#64, 0x20#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def countDelims_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem countDelims_prologue_valid :
    PrologueShape.isValidArm64 countDelims_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `countDelims` (`ProofLib.V4.CallConv`). -/
@[expose] public def countDelims_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `countDelims` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def countDelims_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (countDelims_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def countDelims_l1 : V4Fn := {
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
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [15, 0],
        Op.pure (.select (.int .w64)) [2, 16, 0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [19, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [23, 4],
        Op.pure (.ovf .subS .w64) [24, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 1 [23, 6, 8] 2 [8] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def countDelims_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable countDelims_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((countDelims_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable countDelims_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Static well-formedness check (`V4Fn.wf`) for `countDelims_l1`. -/
public theorem countDelims_l1_wf :
    countDelims_l1.wf arm64RawTable countDelims_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `countDelims` under `LeakModel .erased`. -/
public theorem countDelims_cert1_structural_ok :
    checkL0L1 countDelims_structuralCheck countDelims_l0 countDelims_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `countDelims` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem countDelims_cert1_blocks_ok :
    L0L1BlocksOk countDelims_structuralCheck countDelims_l0 countDelims_l1 :=
  l0L1BlocksOk_of_check countDelims_structuralCheck countDelims_l0 countDelims_l1 countDelims_cert1_structural_ok

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def byteCopy_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def byteCopy_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xeb01001f#32, 0x54000149#32],
      staticPcs := [0x0#64, 0x4#64] },
    { addr := 0x8#64,
      insns := [0xb40001e2#32],
      staticPcs := [0x8#64] },
    { addr := 0xc#64,
      insns := [0xd1000428#32, 0xd1000409#32],
      staticPcs := [0xc#64, 0x10#64] },
    { addr := 0x14#64,
      insns := [0xaa0203ea#32, 0x3862690b#32, 0xf1000442#32, 0x382a692b#32, 0x54ffff81#32],
      staticPcs := [0x14#64, 0x18#64, 0x1c#64, 0x20#64, 0x24#64] },
    { addr := 0x28#64,
      insns := [0x14000007#32],
      staticPcs := [0x28#64] },
    { addr := 0x2c#64,
      insns := [0xb40000c2#32],
      staticPcs := [0x2c#64] },
    { addr := 0x30#64,
      insns := [0xaa0003e8#32],
      staticPcs := [0x30#64] },
    { addr := 0x34#64,
      insns := [0x38401429#32, 0xf1000442#32, 0x38001509#32, 0x54ffffa1#32],
      staticPcs := [0x34#64, 0x38#64, 0x3c#64, 0x40#64] },
    { addr := 0x44#64,
      insns := [0xd65f03c0#32],
      staticPcs := [0x44#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def byteCopy_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem byteCopy_prologue_valid :
    PrologueShape.isValidArm64 byteCopy_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `byteCopy` (`ProofLib.V4.CallConv`). -/
@[expose] public def byteCopy_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
    retLocs := [],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64)],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `byteCopy` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def byteCopy_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (byteCopy_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def byteCopy_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [2, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [6, 5],
        Op.pure (.ovf .subS .w64) [7, 6],
        Op.pure .boolNot [1],
        Op.pure .boolOr [0, 3],
      ],
      term := Term.condBr 0 5 [10, 9, 8] 1 [10, 9, 8] },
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
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [13, 4],
        Op.pure (.ovf .subS .w64) [14, 5],
        Op.pure (.bin .add .w64) [13, 11],
        Op.pure (.trunc .w64 .w8) [8],
        Op.store .w8 1 0,
        Op.pure .boolNot [4],
      ],
      term := Term.condBr 0 3 [8, 17, 16] 4 [] },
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
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [11, 4],
        Op.pure (.ovf .subS .w64) [12, 5],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [13, 0],
        Op.pure (.trunc .w64 .w8) [9],
        Op.store .w8 15 0,
        Op.pure .boolNot [5],
      ],
      term := Term.condBr 0 7 [14, 9, 2] 8 [] },
    { params := [],
      ops := [
      ],
      term := Term.ret [] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def byteCopy_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable byteCopy_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((byteCopy_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable byteCopy_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Static well-formedness check (`V4Fn.wf`) for `byteCopy_l1`. -/
public theorem byteCopy_l1_wf :
    byteCopy_l1.wf arm64RawTable byteCopy_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `byteCopy` under `LeakModel .erased`. -/
public theorem byteCopy_cert1_structural_ok :
    checkL0L1 byteCopy_structuralCheck byteCopy_l0 byteCopy_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `byteCopy` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem byteCopy_cert1_blocks_ok :
    L0L1BlocksOk byteCopy_structuralCheck byteCopy_l0 byteCopy_l1 :=
  l0L1BlocksOk_of_check byteCopy_structuralCheck byteCopy_l0 byteCopy_l1 byteCopy_cert1_structural_ok

end ProofLib.Arm64.Testing.V4.Pilots.Micro
