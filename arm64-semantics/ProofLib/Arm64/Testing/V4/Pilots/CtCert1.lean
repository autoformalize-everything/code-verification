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
# ProofLib V4 Constant-Time Pilot Cert 1 (`L0 -> L1`, `.traced`) Fixtures

Auto-generated deterministically by `arm64-decompile --v4 --v4-leak-model traced` for two
compiled AArch64 constant-time crypto atoms:
- `fieldFromBytesCt` (6 insns, 1 block): branchless 32-byte field deserialization masking bit 255
- `fieldSqrDitLoop` (71 insns, 3 blocks): `FEAT_DIT` 4-limb squaring loop with 14 `UMULH` islands
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 4512

namespace ProofLib.Arm64.Testing.V4.Pilots.Ct

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def fieldFromBytesCt_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def fieldFromBytesCt_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xa9412428#32, 0x3dc00020#32, 0x3d800000#32, 0x9240f929#32, 0xa9012408#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def fieldFromBytesCt_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem fieldFromBytesCt_prologue_valid :
    PrologueShape.isValidArm64 fieldFromBytesCt_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `fieldFromBytesCt` (`ProofLib.V4.CallConv`). -/
@[expose] public def fieldFromBytesCt_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `fieldFromBytesCt` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def fieldFromBytesCt_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (fieldFromBytesCt_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def fieldFromBytesCt_l1 : V4Fn := {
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

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def fieldFromBytesCt_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable fieldFromBytesCt_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((fieldFromBytesCt_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable fieldFromBytesCt_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Static well-formedness check (`V4Fn.wf`) for `fieldFromBytesCt_l1`. -/
public theorem fieldFromBytesCt_l1_wf :
    fieldFromBytesCt_l1.wf arm64RawTable fieldFromBytesCt_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `fieldFromBytesCt` under `LeakModel .traced`. -/
public theorem fieldFromBytesCt_cert1_structural_ok :
    checkL0L1 fieldFromBytesCt_structuralCheck fieldFromBytesCt_l0 fieldFromBytesCt_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `fieldFromBytesCt` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem fieldFromBytesCt_cert1_blocks_ok :
    L0L1BlocksOk fieldFromBytesCt_structuralCheck fieldFromBytesCt_l0 fieldFromBytesCt_l1 :=
  l0L1BlocksOk_of_check fieldFromBytesCt_structuralCheck fieldFromBytesCt_l0 fieldFromBytesCt_l1 fieldFromBytesCt_cert1_structural_ok

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def fieldSqrDitLoop_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def fieldSqrDitLoop_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xd28004d3#32, 0xd2800274#32],
      staticPcs := [0x0#64, 0x4#64] },
    { addr := 0x8#64,
      insns := [0x9b017c05#32, 0x9bc17c06#32, 0x9b037c07#32, 0x9bc37c08#32, 0x9b027c0d#32, 0x9bc27c0e#32, 0x9b027c2f#32, 0x9bc27c30#32, 0xab0d00c6#32, 0xba0e00e7#32, 0x9a1f0210#32, 0x9b037c49#32, 0x9bc37c4a#32, 0x9b037c2d#32, 0x9bc37c2e#32, 0xab0f00e7#32, 0xba100108#32, 0x9a1f01ce#32, 0xab0d0108#32, 0xba0e0129#32, 0x9a1f014a#32, 0x9b007c0b#32, 0x9bc07c0d#32, 0x9b017c2e#32, 0x9bc17c2f#32, 0x9b027c50#32, 0x9bc27c51#32, 0xab0500a5#32, 0xba0600c6#32, 0xba0700e7#32, 0xba080108#32, 0xba090129#32, 0xba0a014a#32, 0x9a9f37ec#32, 0xab0d00a5#32, 0xba0e00c6#32, 0x9b037c6d#32, 0x9bc37c6e#32, 0xba0f00e7#32, 0xba100108#32, 0xba110129#32, 0xba0d014a#32, 0x9a0e018c#32, 0x9b087e6d#32, 0x9bc87e68#32, 0x9b097e6e#32, 0x9bc97e69#32, 0x9b0a7e6f#32, 0x9bca7e6a#32, 0x9b0c7e70#32, 0x9bcc7e6c#32, 0xab0d016b#32, 0xba0e00a5#32, 0xba0f00c6#32, 0xba1000e7#32, 0x9a9f37ed#32, 0xab0a00e7#32, 0x9a0c01ad#32, 0xab0700ff#32, 0x9240f8e7#32, 0x9a0d01ad#32, 0x9b0d7e8d#32, 0xab0d0160#32, 0xba0800a1#32, 0xba0900c2#32, 0x9a1f00e3#32, 0xf1000484#32, 0x54fff7a1#32],
      staticPcs := [0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64, 0x1c#64, 0x20#64, 0x24#64, 0x28#64, 0x2c#64, 0x30#64, 0x34#64, 0x38#64, 0x3c#64, 0x40#64, 0x44#64, 0x48#64, 0x4c#64, 0x50#64, 0x54#64, 0x58#64, 0x5c#64, 0x60#64, 0x64#64, 0x68#64, 0x6c#64, 0x70#64, 0x74#64, 0x78#64, 0x7c#64, 0x80#64, 0x84#64, 0x88#64, 0x8c#64, 0x90#64, 0x94#64, 0x98#64, 0x9c#64, 0xa0#64, 0xa4#64, 0xa8#64, 0xac#64, 0xb0#64, 0xb4#64, 0xb8#64, 0xbc#64, 0xc0#64, 0xc4#64, 0xc8#64, 0xcc#64, 0xd0#64, 0xd4#64, 0xd8#64, 0xdc#64, 0xe0#64, 0xe4#64, 0xe8#64, 0xec#64, 0xf0#64, 0xf4#64, 0xf8#64, 0xfc#64, 0x100#64, 0x104#64, 0x108#64, 0x10c#64, 0x110#64, 0x114#64] },
    { addr := 0x118#64,
      insns := [0xd65f03c0#32],
      staticPcs := [0x118#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def fieldSqrDitLoop_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem fieldSqrDitLoop_prologue_valid :
    PrologueShape.isValidArm64 fieldSqrDitLoop_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `fieldSqrDitLoop` (`ProofLib.V4.CallConv`). -/
@[expose] public def fieldSqrDitLoop_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4],
    retLocs := [Arm64Loc.x0, Arm64Loc.x1],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64), (.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `fieldSqrDitLoop` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def fieldSqrDitLoop_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (fieldSqrDitLoop_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def fieldSqrDitLoop_l1 : V4Fn := {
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
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [16, 9],
        Op.pure (.ovf .addS .w64) [17, 10],
        Op.pure (.adc .w64) [15, 10, 1],
        Op.pure (.adcCarry .w64) [16, 11, 2],
        Op.pure (.adcOvf .w64) [17, 12, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [13, 0, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [35, 34],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [37, 36],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [40, 38],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [42, 40],
        Op.pure (.bin .add .w64) [15, 23],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [19, 27],
        Op.pure (.ovf .addS .w64) [20, 28],
        Op.pure (.adc .w64) [36, 14, 1],
        Op.pure (.adcCarry .w64) [37, 15, 2],
        Op.pure (.adcOvf .w64) [38, 16, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [13, 0, 5],
        Op.pure (.bin .add .w64) [7, 15],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [11, 19],
        Op.pure (.ovf .addS .w64) [12, 20],
        Op.pure (.adc .w64) [25, 6, 1],
        Op.pure (.adcCarry .w64) [26, 7, 2],
        Op.pure (.adcOvf .w64) [27, 8, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [31, 0, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [73, 73],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [75, 75],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [76, 76],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [78, 78],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [79, 79],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [81, 81],
        Op.pure (.bin .add .w64) [75, 75],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [79, 79],
        Op.pure (.ovf .addS .w64) [80, 80],
        Op.pure (.adc .w64) [67, 67, 1],
        Op.pure (.adcCarry .w64) [68, 68, 2],
        Op.pure (.adcOvf .w64) [69, 69, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [51, 51, 4],
        Op.pure (.adcCarry .w64) [52, 52, 5],
        Op.pure (.adcOvf .w64) [53, 53, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [43, 43, 4],
        Op.pure (.adcCarry .w64) [44, 44, 5],
        Op.pure (.adcOvf .w64) [45, 45, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [43, 43, 4],
        Op.pure (.adcCarry .w64) [44, 44, 5],
        Op.pure (.adcOvf .w64) [45, 45, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [42, 42, 4],
        Op.pure (.adcCarry .w64) [43, 43, 5],
        Op.pure (.adcOvf .w64) [44, 44, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure .boolNot [4],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.select (.int .w64)) [4, 3, 0],
        Op.pure (.bin .add .w64) [41, 50],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [45, 54],
        Op.pure (.ovf .addS .w64) [46, 55],
        Op.pure (.adc .w64) [41, 53, 1],
        Op.pure (.adcCarry .w64) [42, 54, 2],
        Op.pure (.adcOvf .w64) [43, 55, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [136, 136],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [138, 138],
        Op.pure (.adc .w64) [45, 62, 8],
        Op.pure (.adcCarry .w64) [46, 63, 9],
        Op.pure (.adcOvf .w64) [47, 64, 10],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [45, 65, 4],
        Op.pure (.adcCarry .w64) [46, 66, 5],
        Op.pure (.adcOvf .w64) [47, 67, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [45, 70, 4],
        Op.pure (.adcCarry .w64) [46, 71, 5],
        Op.pure (.adcOvf .w64) [47, 72, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [45, 19, 4],
        Op.pure (.adcCarry .w64) [46, 20, 5],
        Op.pure (.adcOvf .w64) [47, 21, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [40, 24, 4],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [163, 19],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [165, 21],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [167, 17],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [169, 19],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [171, 15],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [173, 17],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [175, 13],
        Op.pure (.bin .add .w64) [1, 0],
        Op.isaRaw 10 [177, 15],
        Op.pure (.bin .add .w64) [108, 13],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [112, 17],
        Op.pure (.ovf .addS .w64) [113, 18],
        Op.pure (.adc .w64) [62, 15, 1],
        Op.pure (.adcCarry .w64) [63, 16, 2],
        Op.pure (.adcOvf .w64) [64, 17, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [62, 17, 4],
        Op.pure (.adcCarry .w64) [63, 18, 5],
        Op.pure (.adcOvf .w64) [64, 19, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [58, 19, 4],
        Op.pure (.adcCarry .w64) [59, 20, 5],
        Op.pure (.adcOvf .w64) [60, 21, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure .boolNot [4],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.select (.int .w64)) [4, 3, 0],
        Op.pure (.bin .add .w64) [11, 34],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [15, 38],
        Op.pure (.ovf .addS .w64) [16, 39],
        Op.pure (.adc .w64) [6, 36, 1],
        Op.pure (.bin .add .w64) [6, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [10, 10],
        Op.pure (.ovf .addS .w64) [11, 11],
        Op.pure (.const .w64 (9223372036854775807#64)) [],
        Op.pure (.bin .and .w64) [13, 0],
        Op.pure (.adc .w64) [8, 8, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [224, 1],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .add .w64) [48, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.ovf .addU .w64) [52, 4],
        Op.pure (.ovf .addS .w64) [53, 5],
        Op.pure (.adc .w64) [48, 67, 1],
        Op.pure (.adcCarry .w64) [49, 68, 2],
        Op.pure (.adcOvf .w64) [50, 69, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.adc .w64) [48, 69, 4],
        Op.pure (.adcCarry .w64) [49, 70, 5],
        Op.pure (.adcOvf .w64) [50, 71, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [3, 0],
        Op.pure (.cmp .eq .w64) [4, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [23, 0, 5],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .sub .w64) [249, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [253, 4],
        Op.pure (.ovf .subS .w64) [254, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 1 [27, 21, 15, 8, 6, 255, 254] 2 [27, 21] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
      ],
      term := Term.ret [1, 0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def fieldSqrDitLoop_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable fieldSqrDitLoop_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((fieldSqrDitLoop_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable fieldSqrDitLoop_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Static well-formedness check (`V4Fn.wf`) for `fieldSqrDitLoop_l1`. -/
public theorem fieldSqrDitLoop_l1_wf :
    fieldSqrDitLoop_l1.wf arm64RawTable fieldSqrDitLoop_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `fieldSqrDitLoop` under `LeakModel .traced`. -/
public theorem fieldSqrDitLoop_cert1_structural_ok :
    checkL0L1 fieldSqrDitLoop_structuralCheck fieldSqrDitLoop_l0 fieldSqrDitLoop_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `fieldSqrDitLoop` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem fieldSqrDitLoop_cert1_blocks_ok :
    L0L1BlocksOk fieldSqrDitLoop_structuralCheck fieldSqrDitLoop_l0 fieldSqrDitLoop_l1 :=
  l0L1BlocksOk_of_check fieldSqrDitLoop_structuralCheck fieldSqrDitLoop_l0 fieldSqrDitLoop_l1 fieldSqrDitLoop_cert1_structural_ok

end ProofLib.Arm64.Testing.V4.Pilots.Ct
