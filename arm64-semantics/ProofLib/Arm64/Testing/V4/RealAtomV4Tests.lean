/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.CallConv
import ProofLib.Core.V4.L1.Cert1
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Core.V4.Shallow.Origins
import ProofLib.Arm64.V4

/-!
# Real-Atom ProofLib V4 E2E Regression Suite (`RealAtomV4Tests`)

Auto-verified verbatim against live `tools/vdec/vdec-arm64` output by
`tools/vdec/vdec-arm64/tests/v4_real_atoms.rs` (`UPDATE_V4_REAL_ATOM_TESTS=1`).
Covers micro (`<100i`) and small (`100-500i`) compiled AArch64 atoms under both
`LeakModel.erased` and `LeakModel.traced`:
- `V4Fn.wf` on both `L1` and `L2`, single-file and balanced multi-shard Cert 1
  (`ListForall2.append_zipIdx`), and multi-SP `PrologueShape.isValidArm64`.
- Multi-block CFGs, calls, noreturn `abort`, loops, recovered 122-arm `Term.switch`,
  128-bit SIMD zeroing (`MOVI` + `STP Q128`), `CCMP`, and `EXTR`.
- Composed `L2` raising refinement (`ProofLib.V4.L2.raiseFn_refines`) with both empty
  and full `arm64RawTableEntries` (`RawTableConsistent arm64V4Arch`), plus strict op-count
  reduction checks and `.traced` store-coalesce/rodata invariants.
- `LeakModel.traced` CT checks (`arm64IslandSpec_ditSafe_ctTrace?` on `UMULH`/`AESE`/`AESMC`/
  `PMULL64`/`SHA256H`, `arm64V4Arch_ditInv_traced`, and fail-closed `.rawVarTime`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8192

namespace ProofLib.Arm64.Testing.V4.RealAtomV4Tests

open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.Arm64.V4

/-! ### boundCalc_cert1 -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def boundCalc_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def boundCalc_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0x8b403008#32, 0x8b403908#32, 0x8b406508#32, 0x91003508#32, 0xeb00011f#32, 0xda9f2100#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def boundCalc_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem boundCalc_prologue_valid :
    PrologueShape.isValidArm64 boundCalc_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `boundCalc` (`ProofLib.V4.CallConv`). -/
def boundCalc_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `boundCalc` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def boundCalc_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (boundCalc_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def boundCalc_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (12#64)) [],
        Op.pure (.bin .lshr .w64) [1, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (14#64)) [],
        Op.pure (.bin .lshr .w64) [4, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (25#64)) [],
        Op.pure (.bin .lshr .w64) [7, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (13#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .sub .w64) [0, 11],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [4, 15],
        Op.pure (.ovf .subS .w64) [5, 16],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.un .not .w64) [0],
        Op.pure (.select (.int .w64)) [3, 8, 0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def boundCalc_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable boundCalc_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((boundCalc_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable boundCalc_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def boundCalc_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := boundCalc_l0.entry,
  blocks := boundCalc_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `boundCalc`. -/
def boundCalc_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `boundCalc`. -/
def boundCalc_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased boundCalc_callConvs boundCalc_hints boundCalc_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `boundCalc_l1`. -/
theorem boundCalc_l1_wf :
    boundCalc_l1.wf arm64RawTable boundCalc_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `bound_calc` under `LeakModel .erased`. -/
theorem boundCalc_cert1_structural_ok :
    checkL0L1 boundCalc_structuralCheck boundCalc_l0 boundCalc_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `bound_calc` (plugs into `l0ToL1_sound_of_blocks_*`). -/
theorem boundCalc_cert1_blocks_ok :
    L0L1BlocksOk boundCalc_structuralCheck boundCalc_l0 boundCalc_l1 :=
  l0L1BlocksOk_of_check boundCalc_structuralCheck boundCalc_l0 boundCalc_l1 boundCalc_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `bound_calc` under `LeakModel .erased`. -/
theorem boundCalc_cert1_arm64_ok :
    checkL0L1 boundCalc_arm64Check boundCalc_l0_instrs boundCalc_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `bound_calc` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
theorem boundCalc_cert1_arm64_blocks_ok :
    L0L1BlocksOk boundCalc_arm64Check boundCalc_l0_instrs boundCalc_l1 :=
  l0L1BlocksOk_of_check boundCalc_arm64Check boundCalc_l0_instrs boundCalc_l1 boundCalc_cert1_arm64_ok

/-! ### boundCalc_cert2 -/
def boundCalc_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (12#64)) [],
        Op.pure (.bin .lshr .w64) [1, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (14#64)) [],
        Op.pure (.bin .lshr .w64) [4, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (25#64)) [],
        Op.pure (.bin .lshr .w64) [7, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (13#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.cmp .uge .w64) [0, 11],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.un .not .w64) [0],
        Op.pure (.select (.int .w64)) [2, 3, 0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def boundCalc_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def boundCalc_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 5)]

/-- Legible `OriginMem` hints for `boundCalc` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
def boundCalc_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `boundCalc_l2`. -/
theorem boundCalc_l2_wf :
    boundCalc_l2.wf arm64RawTable boundCalc_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def boundCalc_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers boundCalc_l2 boundCalc_l1

/-! ### windowSlide_meta -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def windowSlide_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def windowSlide_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xb940840a#32, 0xf9403c09#32, 0xb9405008#32, 0x8b0a052b#32, 0x2a0803e9#32, 0xd100096b#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64] },
    { addr := 0x18#64,
      insns := [0x7940016c#32, 0x6b08018c#32, 0x1a8c33ec#32, 0x7100054a#32, 0x781fe56c#32, 0x54ffff61#32],
      staticPcs := [0x18#64, 0x1c#64, 0x20#64, 0x24#64, 0x28#64, 0x2c#64] },
    { addr := 0x30#64,
      insns := [0xf940380a#32, 0x8b08054a#32, 0xd100094a#32],
      staticPcs := [0x30#64, 0x34#64, 0x38#64] },
    { addr := 0x3c#64,
      insns := [0x7940014b#32, 0x6b08016b#32, 0x1a8b33eb#32, 0x71000529#32, 0x781fe54b#32, 0x54ffff61#32],
      staticPcs := [0x3c#64, 0x40#64, 0x44#64, 0x48#64, 0x4c#64, 0x50#64] },
    { addr := 0x54#64,
      insns := [0x52800028#32, 0xb9174808#32, 0xd65f03c0#32],
      staticPcs := [0x54#64, 0x58#64, 0x5c#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def windowSlide_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem windowSlide_prologue_valid :
    PrologueShape.isValidArm64 windowSlide_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `windowSlide` (`ProofLib.V4.CallConv`). -/
def windowSlide_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0],
    retLocs := [],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64)],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `windowSlide` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def windowSlide_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (windowSlide_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def windowSlide_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (132#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (120#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 (80#64)) [],
        Op.pure (.bin .add .w64) [8, 0],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .shl .w64) [8, 0],
        Op.pure (.bin .add .w64) [6, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .sub .w64) [5, 0],
      ],
      term := Term.br 1 [20, 9, 2, 16, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w16 0,
        Op.pure (.zext .w16 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [2, 0],
        Op.pure (.cmp .eq .w32) [3, 1],
        Op.pure (.cmp .uge .w32) [6, 5],
        Op.pure (.ovf .subS .w32) [7, 6],
        Op.pure .boolNot [1],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [7],
        Op.pure (.select (.int .w32)) [2, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [17],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [2, 0],
        Op.pure (.cmp .eq .w32) [3, 1],
        Op.pure (.cmp .uge .w32) [6, 5],
        Op.pure (.ovf .subS .w32) [7, 6],
        Op.pure (.const .w64 (18446744073709551614#64)) [],
        Op.pure (.bin .add .w64) [26, 0],
        Op.pure (.trunc .w64 .w16) [11],
        Op.store .w16 28 0,
        Op.pure .boolNot [5],
      ],
      term := Term.condBr 0 1 [33, 32, 31, 9, 2] 2 [33, 32, 31] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (112#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .shl .w64) [5, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
      ],
      term := Term.br 3 [10, 9, 8, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w16 0,
        Op.pure (.zext .w16 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.trunc .w64 .w32) [5],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [2, 0],
        Op.pure (.cmp .eq .w32) [3, 1],
        Op.pure (.cmp .uge .w32) [6, 5],
        Op.pure (.ovf .subS .w32) [7, 6],
        Op.pure .boolNot [1],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [7],
        Op.pure (.select (.int .w32)) [2, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [17],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [2, 0],
        Op.pure (.cmp .eq .w32) [3, 1],
        Op.pure (.cmp .uge .w32) [6, 5],
        Op.pure (.ovf .subS .w32) [7, 6],
        Op.pure (.const .w64 (18446744073709551614#64)) [],
        Op.pure (.bin .add .w64) [26, 0],
        Op.pure (.trunc .w64 .w16) [11],
        Op.store .w16 28 0,
        Op.pure .boolNot [5],
      ],
      term := Term.condBr 0 3 [32, 31, 9, 2] 4 [32] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (5960#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 1 0,
      ],
      term := Term.ret [] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def windowSlide_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable windowSlide_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((windowSlide_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable windowSlide_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def windowSlide_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := windowSlide_l0.entry,
  blocks := windowSlide_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `windowSlide`. -/
def windowSlide_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x8, Arm64Loc.x9, Arm64Loc.x10, Arm64Loc.x11]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x8, Arm64Loc.x9]
    | 3 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x8, Arm64Loc.x9, Arm64Loc.x10]
    | 4 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `windowSlide`. -/
def windowSlide_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced windowSlide_callConvs windowSlide_hints windowSlide_l0_instrs

/-! ### windowSlide_shard0 -/
theorem windowSlide_cert1_shard0_ok :
    checkL0L1Slice windowSlide_structuralCheck windowSlide_l0 windowSlide_l1 0 2 = true := by
  decide

theorem windowSlide_cert1_shard0 :
    ListForall2
      (fun p blk => windowSlide_structuralCheck.checkBlock windowSlide_l0 windowSlide_l1 p.2 p.1 blk = true)
      (((windowSlide_l0.blocks.drop 0).take 2).zipIdx 0)
      ((windowSlide_l1.blocks.drop 0).take 2) :=
  l0L1Slice_ok windowSlide_structuralCheck windowSlide_l0 windowSlide_l1 0 2 windowSlide_cert1_shard0_ok

theorem windowSlide_cert1_arm64_shard0_ok :
    checkL0L1Slice windowSlide_arm64Check windowSlide_l0_instrs windowSlide_l1 0 2 = true := by
  decide

theorem windowSlide_cert1_arm64_shard0 :
    ListForall2
      (fun p blk => windowSlide_arm64Check.checkBlock windowSlide_l0_instrs windowSlide_l1 p.2 p.1 blk = true)
      (((windowSlide_l0_instrs.blocks.drop 0).take 2).zipIdx 0)
      ((windowSlide_l1.blocks.drop 0).take 2) :=
  l0L1Slice_ok windowSlide_arm64Check windowSlide_l0_instrs windowSlide_l1 0 2 windowSlide_cert1_arm64_shard0_ok

/-! ### windowSlide_shard1 -/
theorem windowSlide_cert1_shard1_ok :
    checkL0L1Slice windowSlide_structuralCheck windowSlide_l0 windowSlide_l1 2 3 = true := by
  decide

theorem windowSlide_cert1_shard1 :
    ListForall2
      (fun p blk => windowSlide_structuralCheck.checkBlock windowSlide_l0 windowSlide_l1 p.2 p.1 blk = true)
      (((windowSlide_l0.blocks.drop 2).take 3).zipIdx 2)
      ((windowSlide_l1.blocks.drop 2).take 3) :=
  l0L1Slice_ok windowSlide_structuralCheck windowSlide_l0 windowSlide_l1 2 3 windowSlide_cert1_shard1_ok

theorem windowSlide_cert1_arm64_shard1_ok :
    checkL0L1Slice windowSlide_arm64Check windowSlide_l0_instrs windowSlide_l1 2 3 = true := by
  decide

theorem windowSlide_cert1_arm64_shard1 :
    ListForall2
      (fun p blk => windowSlide_arm64Check.checkBlock windowSlide_l0_instrs windowSlide_l1 p.2 p.1 blk = true)
      (((windowSlide_l0_instrs.blocks.drop 2).take 3).zipIdx 2)
      ((windowSlide_l1.blocks.drop 2).take 3) :=
  l0L1Slice_ok windowSlide_arm64Check windowSlide_l0_instrs windowSlide_l1 2 3 windowSlide_cert1_arm64_shard1_ok

/-! ### windowSlide_top -/
/-- Balanced `ListForall2.append_zipIdx` shard composition for `window_slide`. -/
theorem windowSlide_cert1_shards_ok :
    L0L1BlocksOk windowSlide_structuralCheck windowSlide_l0 windowSlide_l1 :=
  (ListForall2.append_zipIdx 2 windowSlide_cert1_shard0 windowSlide_cert1_shard1)

/-- Balanced semantic `Arm64Cert1` `ListForall2.append_zipIdx` shard composition for `window_slide`. -/
theorem windowSlide_cert1_arm64_shards_ok :
    L0L1BlocksOk windowSlide_arm64Check windowSlide_l0_instrs windowSlide_l1 :=
  (ListForall2.append_zipIdx 2 windowSlide_cert1_arm64_shard0 windowSlide_cert1_arm64_shard1)

/-- Static well-formedness check (`V4Fn.wf`) for `windowSlide_l1`. -/
theorem windowSlide_l1_wf :
    windowSlide_l1.wf arm64RawTable windowSlide_callConvs.sigOf = true := by
  decide

/-! ### windowSlide_cert2 -/
def windowSlide_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (132#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (120#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 (80#64)) [],
        Op.pure (.bin .add .w64) [8, 0],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .shl .w64) [8, 0],
        Op.pure (.bin .add .w64) [6, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .sub .w64) [5, 0],
      ],
      term := Term.br 1 [20, 9, 2, 16, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w16 0,
        Op.pure (.zext .w16 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.cmp .ult .w32) [3, 2],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.select (.int .w32)) [2, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [12],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w64 (18446744073709551614#64)) [],
        Op.pure (.bin .add .w64) [17, 0],
        Op.pure (.trunc .w64 .w16) [7],
        Op.store .w16 19 0,
        Op.pure (.cmp .ne .w32) [5, 3],
      ],
      term := Term.condBr 0 1 [24, 23, 22, 5, 2] 2 [24, 23, 22] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (112#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .shl .w64) [5, 0],
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
      ],
      term := Term.br 3 [10, 9, 8, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w16 0,
        Op.pure (.zext .w16 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.trunc .w64 .w32) [5],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.cmp .ult .w32) [3, 2],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.select (.int .w32)) [2, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [12],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w64 (18446744073709551614#64)) [],
        Op.pure (.bin .add .w64) [17, 0],
        Op.pure (.trunc .w64 .w16) [7],
        Op.store .w16 19 0,
        Op.pure (.cmp .ne .w32) [5, 3],
      ],
      term := Term.condBr 0 3 [23, 22, 5, 2] 4 [23] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (5960#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 1 0,
      ],
      term := Term.ret [] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def windowSlide_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def windowSlide_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 4), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 18)]

/-- Legible `OriginMem` hints for `windowSlide` (untrusted; checked against `Resolves`/`InstOk`).
Origins (1):
  - origin #0 `arg0` (.mut, len=symbolic, publicBase=true)
Memory accesses (9):
  - b0.s2 load .w32 via v2 -> arg0 + 132 (4B)
  - b0.s6 load .w64 via v6 -> arg0 + 120 (8B)
  - b0.s9 load .w32 via v9 -> arg0 + 80 (4B)
  - b1.s0 load .w16 via v25 -> <flat-fallback> [flat]
  - b1.s19 store .w16 via v25 -> <flat-fallback> [flat]
  - b2.s2 load .w64 via v59 -> arg0 + 112 (8B)
  - b3.s0 load .w16 via v69 -> <flat-fallback> [flat]
  - b3.s19 store .w16 via v69 -> <flat-fallback> [flat]
  - b4.s5 store .w32 via v103 -> arg0 + 5960 (4B)
-/
def windowSlide_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.mut, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `windowSlide_l2`. -/
theorem windowSlide_l2_wf :
    windowSlide_l2.wf arm64RawTable windowSlide_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def windowSlide_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers windowSlide_l2 windowSlide_l1

/-! ### tableZero_cert1 -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def tableZero_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def tableZero_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0x52801a88#32],
      staticPcs := [0x0#64] },
    { addr := 0x4#64,
      insns := [0x7828681f#32, 0x91001108#32, 0xf115311f#32, 0x54ffffa1#32],
      staticPcs := [0x4#64, 0x8#64, 0xc#64, 0x10#64] },
    { addr := 0x14#64,
      insns := [0xaa1f03e8#32, 0x91272009#32],
      staticPcs := [0x14#64, 0x18#64] },
    { addr := 0x1c#64,
      insns := [0x7828693f#32, 0x91001108#32, 0xf101e11f#32, 0x54ffffa1#32],
      staticPcs := [0x1c#64, 0x20#64, 0x24#64, 0x28#64] },
    { addr := 0x2c#64,
      insns := [0xaa1f03e8#32, 0x912af009#32],
      staticPcs := [0x2c#64, 0x30#64] },
    { addr := 0x34#64,
      insns := [0x7828693f#32, 0x91001108#32, 0xf101311f#32, 0x54ffffa1#32],
      staticPcs := [0x34#64, 0x38#64, 0x3c#64, 0x40#64] },
    { addr := 0x44#64,
      insns := [0x6f00e400#32, 0x52800028#32, 0x5282e309#32, 0xb9170c1f#32, 0x7909a808#32, 0x3ca96800#32, 0xb917281f#32, 0xd65f03c0#32],
      staticPcs := [0x44#64, 0x48#64, 0x4c#64, 0x50#64, 0x54#64, 0x58#64, 0x5c#64, 0x60#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def tableZero_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem tableZero_prologue_valid :
    PrologueShape.isValidArm64 tableZero_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `tableZero` (`ProofLib.V4.CallConv`). -/
def tableZero_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0],
    retLocs := [],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64)],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `tableZero` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def tableZero_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (tableZero_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def tableZero_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (212#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 1 [2, 0] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w16) [0],
        Op.store .w16 2 0,
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [4, 0],
        Op.pure (.const .w64 (1356#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 1 [14, 8] 2 [14] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 (2504#64)) [],
        Op.pure (.bin .add .w64) [4, 0],
      ],
      term := Term.br 3 [5, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w16) [0],
        Op.store .w16 2 0,
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 (120#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 3 [15, 8, 13] 4 [15] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 (2748#64)) [],
        Op.pure (.bin .add .w64) [4, 0],
      ],
      term := Term.br 5 [5, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w16) [0],
        Op.store .w16 2 0,
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 (76#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 5 [15, 8, 13] 6 [15] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const128 (0#128)) [],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (5912#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (5900#64)) [],
        Op.pure (.bin .add .w64) [6, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
        Op.pure (.const .w64 (1236#64)) [],
        Op.pure (.bin .add .w64) [10, 0],
        Op.pure (.trunc .w64 .w16) [8],
        Op.store .w16 1 0,
        Op.pure (.bin .add .w64) [12, 7],
        Op.store .w128 0 12,
        Op.pure (.const .w64 (5928#64)) [],
        Op.pure (.bin .add .w64) [14, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
      ],
      term := Term.ret [] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def tableZero_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable tableZero_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((tableZero_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable tableZero_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def tableZero_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := tableZero_l0.entry,
  blocks := tableZero_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `tableZero`. -/
def tableZero_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x8]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 3 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x8, Arm64Loc.x9]
    | 4 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 5 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x8, Arm64Loc.x9]
    | 6 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `tableZero`. -/
def tableZero_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased tableZero_callConvs tableZero_hints tableZero_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `tableZero_l1`. -/
theorem tableZero_l1_wf :
    tableZero_l1.wf arm64RawTable tableZero_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `table_zero` under `LeakModel .erased`. -/
theorem tableZero_cert1_structural_ok :
    checkL0L1 tableZero_structuralCheck tableZero_l0 tableZero_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `table_zero` (plugs into `l0ToL1_sound_of_blocks_*`). -/
theorem tableZero_cert1_blocks_ok :
    L0L1BlocksOk tableZero_structuralCheck tableZero_l0 tableZero_l1 :=
  l0L1BlocksOk_of_check tableZero_structuralCheck tableZero_l0 tableZero_l1 tableZero_cert1_structural_ok

/-! ### tableZero_cert2 -/
def tableZero_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (212#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 1 [2, 0] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w16) [0],
        Op.store .w16 2 0,
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [4, 0],
        Op.pure (.const .w64 (1356#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 1 [10, 4] 2 [10] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 (2504#64)) [],
        Op.pure (.bin .add .w64) [4, 0],
      ],
      term := Term.br 3 [5, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w16) [0],
        Op.store .w16 2 0,
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 (120#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 3 [11, 4, 9] 4 [11] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 (2748#64)) [],
        Op.pure (.bin .add .w64) [4, 0],
      ],
      term := Term.br 5 [5, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w16) [0],
        Op.store .w16 2 0,
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.pure (.const .w64 (76#64)) [],
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 5 [11, 4, 9] 6 [11] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const128 (0#128)) [],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (5912#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (5900#64)) [],
        Op.pure (.bin .add .w64) [6, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
        Op.pure (.const .w64 (1236#64)) [],
        Op.pure (.bin .add .w64) [10, 0],
        Op.pure (.trunc .w64 .w16) [8],
        Op.store .w16 1 0,
        Op.pure (.bin .add .w64) [12, 7],
        Op.store .w128 0 12,
        Op.pure (.const .w64 (5928#64)) [],
        Op.pure (.bin .add .w64) [14, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
      ],
      term := Term.ret [] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def tableZero_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def tableZero_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 3), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 12)]

/-- Legible `OriginMem` hints for `tableZero` (untrusted; checked against `Resolves`/`InstOk`).
Origins (1):
  - origin #0 `arg0` (.mut, len=symbolic, publicBase=true)
Memory accesses (7):
  - b1.s3 store .w16 via v5 -> arg0 + v4 (2B)
  - b3.s3 store .w16 via v27 -> arg0 + v25 + 2504 (2B)
  - b5.s3 store .w16 via v49 -> arg0 + v47 + 2748 (2B)
  - b6.s9 store .w32 via v69 -> arg0 + 5900 (4B)
  - b6.s13 store .w16 via v73 -> arg0 + 1236 (2B)
  - b6.s15 store .w128 via v75 -> arg0 + v67 (16B)
  - b6.s20 store .w32 via v77 -> arg0 + 5928 (4B)
-/
def tableZero_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.mut, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `tableZero_l2`. -/
theorem tableZero_l2_wf :
    tableZero_l2.wf arm64RawTable tableZero_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def tableZero_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers tableZero_l2 tableZero_l1

/-! ### streamEncode_cert1 -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def streamEncode_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def streamEncode_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xd102c3ff#32, 0xf100005f#32, 0xa90957f6#32, 0xaa0003f5#32, 0xfa400864#32, 0x12800020#32, 0xa9077bfd#32, 0x1a9f07e8#32, 0xa9085ff8#32, 0x9101c3fd#32, 0xa90a4ff4#32, 0xb40006e1#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64, 0x1c#64, 0x20#64, 0x24#64, 0x28#64, 0x2c#64] },
    { addr := 0x30#64,
      insns := [0x370006c8#32],
      staticPcs := [0x30#64] },
    { addr := 0x34#64,
      insns := [0xf9400036#32, 0xaa0303f4#32, 0xaa0103f3#32, 0xb5000055#32],
      staticPcs := [0x34#64, 0x38#64, 0x3c#64, 0x40#64] },
    { addr := 0x44#64,
      insns := [0xb5000636#32],
      staticPcs := [0x44#64] },
    { addr := 0x48#64,
      insns := [0x90000008#32, 0x91000108#32, 0x910003e0#32, 0x2a0403e1#32, 0xaa0203f7#32, 0xaa0803e2#32, 0x52800e03#32, 0xf900027f#32, 0xa904ffff#32, 0xf90023ff#32, 0x94000000#32, 0x350004a0#32],
      staticPcs := [0x48#64, 0x4c#64, 0x50#64, 0x54#64, 0x58#64, 0x5c#64, 0x60#64, 0x64#64, 0x68#64, 0x6c#64, 0x70#64, 0x74#64] },
    { addr := 0x78#64,
      insns := [0x2a1f03e8#32, 0xf9000ff5#32, 0x52800098#32, 0xb90023ff#32, 0xf90003f7#32, 0x12800017#32, 0xb9000bff#32, 0x34000148#32],
      staticPcs := [0x78#64, 0x7c#64, 0x80#64, 0x84#64, 0x88#64, 0x8c#64, 0x90#64, 0x94#64] },
    { addr := 0x98#64,
      insns := [0xb9400be8#32, 0x340001c8#32],
      staticPcs := [0x98#64, 0x9c#64] },
    { addr := 0xa0#64,
      insns := [0xf100029f#32, 0x910003e0#32, 0x1a9f0301#32, 0x94000000#32, 0x350001c0#32],
      staticPcs := [0xa0#64, 0xa4#64, 0xa8#64, 0xac#64, 0xb0#64] },
    { addr := 0xb4#64,
      insns := [0xb94023e8#32, 0x35ffff08#32],
      staticPcs := [0xb4#64, 0xb8#64] },
    { addr := 0xbc#64,
      insns := [0xeb1702df#32, 0x9a9732c8#32, 0xcb0802d6#32, 0xb90023e8#32, 0xb9400be8#32, 0x35fffe88#32],
      staticPcs := [0xbc#64, 0xc0#64, 0xc4#64, 0xc8#64, 0xcc#64, 0xd0#64] },
    { addr := 0xd4#64,
      insns := [0xeb17029f#32, 0x9a973288#32, 0xcb080294#32, 0xb9000be8#32, 0x17ffffef#32],
      staticPcs := [0xd4#64, 0xd8#64, 0xdc#64, 0xe0#64, 0xe4#64] },
    { addr := 0xe8#64,
      insns := [0xf9400fe8#32, 0xcb150108#32, 0xf9000268#32, 0x2a0003f3#32, 0x910003e0#32, 0x94000000#32, 0x7100067f#32, 0x1a9303e0#32],
      staticPcs := [0xe8#64, 0xec#64, 0xf0#64, 0xf4#64, 0xf8#64, 0xfc#64, 0x100#64, 0x104#64] },
    { addr := 0x108#64,
      insns := [0xa94a4ff4#32, 0xa94957f6#32, 0xa9485ff8#32, 0xa9477bfd#32, 0x9102c3ff#32, 0xd65f03c0#32],
      staticPcs := [0x108#64, 0x10c#64, 0x110#64, 0x114#64, 0x118#64, 0x11c#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def streamEncode_prologue : PrologueShape := {
  spAdjusts := [{ insnOffset := 0, delta := (-176) }],
  totalFrameBytes := 176
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem streamEncode_prologue_valid :
    PrologueShape.isValidArm64 streamEncode_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `streamEncode` (`ProofLib.V4.CallConv`). -/
def streamEncode_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (1, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (2, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (3, {
    argLocs := [Arm64Loc.x0],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `streamEncode` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def streamEncode_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (streamEncode_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def streamEncode_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 112, align := 16 }],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .sub .w64) [3, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [7, 4],
        Op.pure (.ovf .subS .w64) [8, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 12],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .sub .w64) [11, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [15, 4],
        Op.pure (.ovf .subS .w64) [16, 5],
        Op.pure (.constBool false) [],
        Op.pure (.constBool true) [],
        Op.pure (.constBool false) [],
        Op.pure (.constBool false) [],
        Op.pure (.select .bool) [15, 7, 3],
        Op.pure (.select .bool) [16, 7, 3],
        Op.pure (.select .bool) [17, 7, 3],
        Op.pure (.select .bool) [18, 7, 3],
        Op.pure (.const .w32 (4294967294#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.select (.int .w32)) [8, 3, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (112)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [37, 0],
      ],
      term := Term.condBr 0 12 [9] 1 [9, 38, 37, 36, 35, 3, 26] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .and .w64) [2, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 12 [10] 2 [10, 9, 8, 7, 6, 4] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w64 4,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 4],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [6, 0],
      ],
      term := Term.condBr 0 4 [10, 8, 7, 2, 4, 6] 3 [12, 10, 8, 7, 2, 4, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 12 [8] 4 [7, 6, 5, 4, 3, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [7],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 12],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.pure (.const .w32 (112#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.store .w64 15 0,
        Op.pure (.allocaAddr 0 (72)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.store .w64 2 1,
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.store .w64 0 2,
        Op.pure (.allocaAddr 0 (64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.store .w64 1 0,
        Op.call 1 1 [18, 14, 10, 8],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 12 [3] 5 [27, 26, 25, 24, 16] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (24)) [],
        Op.store .w64 0 9,
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (32)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
        Op.pure (.allocaAddr 0 (0)) [],
        Op.store .w64 0 11,
        Op.pure (.const .w32 (4294967295#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (8)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
        Op.pure (.trunc .w64 .w32) [12],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 9 [23, 22, 21, 20, 6, 12] 6 [23, 22, 21, 20, 6, 12] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (8)) [],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 10 [11, 10, 9, 8, 7, 6] 7 [11, 10, 9, 8, 7, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .sub .w64) [4, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [8, 4],
        Op.pure (.ovf .subS .w64) [9, 5],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.trunc .w64 .w32) [8],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.select (.int .w32)) [5, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.call 2 2 [4, 0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 11 [3, 21, 20] 8 [21, 20, 19, 18, 17, 16] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (32)) [],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 6 [11, 10, 9, 8, 7, 6] 9 [11, 10, 9, 8, 7, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [2, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [6, 5],
        Op.pure (.ovf .subS .w64) [7, 6],
        Op.pure .boolNot [1],
        Op.pure (.select (.int .w64)) [0, 9, 8],
        Op.pure (.bin .sub .w64) [10, 0],
        Op.pure (.allocaAddr 0 (32)) [],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 1 0,
        Op.pure (.allocaAddr 0 (8)) [],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 7 [22, 21, 20, 8, 18, 17] 10 [22, 21, 20, 8, 18, 17] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [3, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [7, 5],
        Op.pure (.ovf .subS .w64) [8, 6],
        Op.pure .boolNot [1],
        Op.pure (.select (.int .w64)) [0, 10, 8],
        Op.pure (.bin .sub .w64) [11, 0],
        Op.pure (.allocaAddr 0 (8)) [],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 1 0,
      ],
      term := Term.br 7 [16, 15, 2, 13, 12, 11] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (24)) [],
        Op.load .w64 0,
        Op.pure (.bin .sub .w64) [0, 3],
        Op.store .w64 3 0,
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.call 3 3 [0],
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [11],
        Op.pure (.select (.int .w32)) [4, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 12 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def streamEncode_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable streamEncode_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((streamEncode_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable streamEncode_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def streamEncode_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := streamEncode_l0.entry,
  blocks := streamEncode_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `streamEncode`. -/
def streamEncode_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x21]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x21]
    | 3 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x2, Arm64Loc.x4, Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22]
    | 4 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x2, Arm64Loc.x4, Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22]
    | 5 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22, Arm64Loc.x23]
    | 6 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24]
    | 7 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24]
    | 8 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24]
    | 9 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24]
    | 10 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x21, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24]
    | 11 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x21, Arm64Loc.x19]
    | 12 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | _ => [],
  blkSpOff := fun bid =>
    match bid with
    | 0 => (0)
    | 1 => (-176)
    | 2 => (-176)
    | 3 => (-176)
    | 4 => (-176)
    | 5 => (-176)
    | 6 => (-176)
    | 7 => (-176)
    | 8 => (-176)
    | 9 => (-176)
    | 10 => (-176)
    | 11 => (-176)
    | 12 => (-176)
    | _ => 0,
  blkSaved := fun bid =>
    match bid with
    | 0 => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 1 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 2 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 3 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 4 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 5 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 6 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 7 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 8 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 9 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 10 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 11 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 12 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-24) .w64), (Arm64Loc.x22, .spilled (-32) .w64), (Arm64Loc.x23, .spilled (-40) .w64), (Arm64Loc.x24, .spilled (-48) .w64), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-64) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun bid =>
    match bid with
    | 0 => .inReg
    | 1 => .spilled (-56) .w64
    | 2 => .spilled (-56) .w64
    | 3 => .spilled (-56) .w64
    | 4 => .spilled (-56) .w64
    | 5 => .spilled (-56) .w64
    | 6 => .spilled (-56) .w64
    | 7 => .spilled (-56) .w64
    | 8 => .spilled (-56) .w64
    | 9 => .spilled (-56) .w64
    | 10 => .spilled (-56) .w64
    | 11 => .spilled (-56) .w64
    | 12 => .spilled (-56) .w64
    | _ => .inReg,
  blkSpills := fun _ => [{ slot := 0, offsetFromEntrySp := (-176), size := 112 }]
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `streamEncode`. -/
def streamEncode_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased streamEncode_callConvs streamEncode_hints streamEncode_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `streamEncode_l1`. -/
theorem streamEncode_l1_wf :
    streamEncode_l1.wf arm64RawTable streamEncode_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `stream_encode` under `LeakModel .erased`. -/
theorem streamEncode_cert1_structural_ok :
    checkL0L1 streamEncode_structuralCheck streamEncode_l0 streamEncode_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `stream_encode` (plugs into `l0ToL1_sound_of_blocks_*`). -/
theorem streamEncode_cert1_blocks_ok :
    L0L1BlocksOk streamEncode_structuralCheck streamEncode_l0 streamEncode_l1 :=
  l0L1BlocksOk_of_check streamEncode_structuralCheck streamEncode_l0 streamEncode_l1 streamEncode_cert1_structural_ok

/-! ### streamEncode_cert2 -/
def streamEncode_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 112, align := 16 }],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .sub .w64) [3, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 9],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .sub .w64) [8, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.pure (.constBool true) [],
        Op.pure (.select .bool) [7, 1, 0],
        Op.pure (.const .w32 (4294967294#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.select (.int .w32)) [6, 3, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [24, 0],
      ],
      term := Term.condBr 0 12 [8] 1 [8, 25, 24, 23, 22, 2, 16] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .and .w64) [2, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 12 [10] 2 [10, 9, 8, 7, 6, 4] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w64 4,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 4],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [6, 0],
      ],
      term := Term.condBr 0 4 [10, 8, 7, 2, 4, 6] 3 [12, 10, 8, 7, 2, 4, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 12 [8] 4 [7, 6, 5, 4, 3, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [7],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 12],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.pure (.const .w32 (112#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.store .w64 15 0,
        Op.pure (.allocaAddr 0 (72)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.store .w64 2 1,
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.store .w64 0 2,
        Op.pure (.allocaAddr 0 (64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.store .w64 1 0,
        Op.call 1 1 [18, 14, 10, 8],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 12 [3] 5 [27, 26, 25, 24, 16] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (24)) [],
        Op.store .w64 0 9,
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (32)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
        Op.pure (.allocaAddr 0 (0)) [],
        Op.store .w64 0 11,
        Op.pure (.const .w32 (4294967295#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (8)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w32) [0],
        Op.store .w32 2 0,
        Op.pure (.trunc .w64 .w32) [12],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 9 [23, 22, 21, 20, 6, 12] 6 [23, 22, 21, 20, 6, 12] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (8)) [],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 10 [11, 10, 9, 8, 7, 6] 7 [11, 10, 9, 8, 7, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .sub .w64) [4, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.trunc .w64 .w32) [5],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.select (.int .w32)) [3, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.call 2 2 [4, 0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 11 [3, 18, 17] 8 [18, 17, 16, 15, 14, 13] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (32)) [],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 6 [11, 10, 9, 8, 7, 6] 9 [11, 10, 9, 8, 7, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.cmp .ult .w64) [2, 1],
        Op.pure (.select (.int .w64)) [0, 3, 2],
        Op.pure (.bin .sub .w64) [4, 0],
        Op.pure (.allocaAddr 0 (32)) [],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 1 0,
        Op.pure (.allocaAddr 0 (8)) [],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 7 [16, 15, 14, 8, 12, 11] 10 [16, 15, 14, 8, 12, 11] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.cmp .ult .w64) [3, 1],
        Op.pure (.select (.int .w64)) [0, 4, 2],
        Op.pure (.bin .sub .w64) [5, 0],
        Op.pure (.allocaAddr 0 (8)) [],
        Op.pure (.trunc .w64 .w32) [2],
        Op.store .w32 1 0,
      ],
      term := Term.br 7 [10, 9, 2, 7, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (24)) [],
        Op.load .w64 0,
        Op.pure (.bin .sub .w64) [0, 3],
        Op.store .w64 3 0,
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.call 3 3 [0],
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [8],
        Op.pure (.select (.int .w32)) [2, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 12 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def streamEncode_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def streamEncode_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 2), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 31)]

/-- Legible `OriginMem` hints for `streamEncode` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #1 `arg1` (.immut q, len=symbolic, publicBase=true)
  - origin #5 `stack_0` (.mut, len=112B, publicBase=true)
Memory accesses (16):
  - b2.s0 load .w64 via v52 -> arg1 (8B)
  - b4.s13 store .w64 via v76 -> <flat-fallback> [flat]
  - b4.s17 store .w64 via v92 -> stack_0 + 72 (8B)
  - b4.s20 store .w64 via v96 -> stack_0 + 80 (8B)
  - b4.s23 store .w64 via v97 -> stack_0 + 64 (8B)
  - b5.s5 store .w64 via v112 -> stack_0 + 24 (8B)
  - b5.s11 store .w32 via v115 -> stack_0 + 32 (4B)
  - b5.s13 store .w64 via v118 -> stack_0 (8B)
  - b5.s19 store .w32 via v121 -> stack_0 + 8 (4B)
  - b6.s1 load .w32 via v133 -> stack_0 + 8 (4B)
  - b8.s1 load .w32 via v167 -> stack_0 + 32 (4B)
  - b9.s5 store .w32 via v188 -> stack_0 + 32 (4B)
  - b9.s7 load .w32 via v190 -> stack_0 + 8 (4B)
  - b10.s5 store .w32 via v211 -> stack_0 + 8 (4B)
  - b11.s1 load .w64 via v216 -> stack_0 + 24 (8B)
  - b11.s3 store .w64 via v215 -> <flat-fallback> [flat]
Call-site origin slices (3):
  - b4.s24 call `helper_init` (arg0=stack_0 (0B))
  - b7.s9 call `helper_step` (arg0=stack_0 (0B))
  - b11.s9 call `helper_end` (arg0=stack_0 (0B))
-/
def streamEncode_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (1, "arg1", Kind.immut .discarded, none, true),
  (5, "stack_0", Kind.mut, some 112, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `streamEncode_l2`. -/
theorem streamEncode_l2_wf :
    streamEncode_l2.wf arm64RawTable streamEncode_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def streamEncode_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers streamEncode_l2 streamEncode_l1

/-! ### frameResume_cert1 -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def frameResume_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def frameResume_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xa9be7bfd#32, 0xa9014ffc#32, 0x910003fd#32, 0xd11203ff#32, 0xaa0003f3#32, 0x9109c3e0#32, 0x94000000#32, 0xf9400a63#32, 0xb50000c3#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64, 0x1c#64, 0x20#64] },
    { addr := 0x24#64,
      insns := [0x9109c3e0#32, 0x910003e1#32, 0xaa1303e2#32, 0x94000000#32, 0x94000000#32],
      staticPcs := [0x24#64, 0x28#64, 0x2c#64, 0x30#64, 0x34#64] },
    { addr := 0x38#64,
      insns := [0xf9400e64#32, 0x9109c3e0#32, 0x910003e1#32, 0xaa1303e2#32, 0x94000000#32, 0x94000000#32],
      staticPcs := [0x38#64, 0x3c#64, 0x40#64, 0x44#64, 0x48#64, 0x4c#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def frameResume_prologue : PrologueShape := {
  spAdjusts := [{ insnOffset := 0, delta := (-32) }, { insnOffset := 3, delta := (-1152) }],
  totalFrameBytes := 1184
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem frameResume_prologue_valid :
    PrologueShape.isValidArm64 frameResume_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `frameResume` (`ProofLib.V4.CallConv`). -/
def frameResume_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0],
    retLocs := [],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64)],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (1, {
    argLocs := [Arm64Loc.x0],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (2, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (3, {
    argLocs := [],
    retLocs := [],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (4, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `frameResume` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def frameResume_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (frameResume_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def frameResume_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 1152, align := 16 }],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (1152)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 2],
        Op.pure (.allocaAddr 0 (624)) [],
        Op.call 0 1 [0],
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 2 [2, 7] 1 [7] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (624)) [],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
        Op.call 1 2 [3, 2],
        Op.call 2 3 [],
      ],
      term := Term.unreachable },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (24#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.allocaAddr 0 (624)) [],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 6],
        Op.call 3 4 [3, 2, 0, 8, 4],
        Op.call 2 3 [],
      ],
      term := Term.unreachable },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def frameResume_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable frameResume_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((frameResume_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable frameResume_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def frameResume_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := frameResume_l0.entry,
  blocks := frameResume_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `frameResume`. -/
def frameResume_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x19]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x3, Arm64Loc.x19]
    | _ => [],
  blkSpOff := fun bid =>
    match bid with
    | 0 => (0)
    | 1 => (-1184)
    | 2 => (-1184)
    | _ => 0,
  blkSaved := fun bid =>
    match bid with
    | 0 => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 1 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .spilled (-16) .w64), (Arm64Loc.x29, .spilled (-32) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 2 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .spilled (-16) .w64), (Arm64Loc.x29, .spilled (-32) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun bid =>
    match bid with
    | 0 => .inReg
    | 1 => .spilled (-24) .w64
    | 2 => .spilled (-24) .w64
    | _ => .inReg,
  blkSpills := fun _ => [{ slot := 0, offsetFromEntrySp := (-1184), size := 1152 }]
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `frameResume`. -/
def frameResume_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced frameResume_callConvs frameResume_hints frameResume_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `frameResume_l1`. -/
theorem frameResume_l1_wf :
    frameResume_l1.wf arm64RawTable frameResume_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `frame_resume` under `LeakModel .traced`. -/
theorem frameResume_cert1_structural_ok :
    checkL0L1 frameResume_structuralCheck frameResume_l0 frameResume_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `frame_resume` (plugs into `l0ToL1_sound_of_blocks_*`). -/
theorem frameResume_cert1_blocks_ok :
    L0L1BlocksOk frameResume_structuralCheck frameResume_l0 frameResume_l1 :=
  l0L1BlocksOk_of_check frameResume_structuralCheck frameResume_l0 frameResume_l1 frameResume_cert1_structural_ok

/-! ### frameResume_cert2 -/
def frameResume_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 1152, align := 16 }],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.allocaAddr 0 (624)) [],
        Op.call 0 1 [0],
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w64 0,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 2 [2, 7] 1 [7] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (624)) [],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.call 1 2 [1, 0],
        Op.call 2 3 [],
      ],
      term := Term.unreachable },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (24#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 0,
        Op.pure (.allocaAddr 0 (624)) [],
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 6],
        Op.call 3 4 [3, 2, 0, 8, 4],
        Op.call 2 3 [],
      ],
      term := Term.unreachable },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def frameResume_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def frameResume_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 3)]

/-- Legible `OriginMem` hints for `frameResume` (untrusted; checked against `Resolves`/`InstOk`).
Origins (1):
  - origin #1 `stack_0` (.immut q, len=1152B, publicBase=true)
Memory accesses (2):
  - b0.s6 load .w64 via v7 -> <flat-fallback> [flat]
  - b2.s2 load .w64 via v20 -> <flat-fallback> [flat]
Call-site origin slices (3):
  - b0.s3 call `helper_getcontext` (arg0=stack_0 + 624 (0B))
  - b1.s2 call `helper_phase2` (arg0=stack_0 + 624 (0B), arg1=stack_0 (0B)) [same-origin-args]
  - b2.s7 call `helper_phase2_forced` (arg0=stack_0 + 624 (0B), arg1=stack_0 (0B)) [same-origin-args]
-/
def frameResume_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (1, "stack_0", Kind.immut .discarded, some 1152, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `frameResume_l2`. -/
theorem frameResume_l2_wf :
    frameResume_l2.wf arm64RawTable frameResume_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def frameResume_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers frameResume_l2 frameResume_l1

/-! ### encodedPtrDecode_meta -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def encodedPtrDecode_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def encodedPtrDecode_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xa9bd7bfd#32, 0xf9000bf5#32, 0xa9024ff4#32, 0x910003fd#32, 0x12000c68#32, 0xf9400033#32, 0x71000d1f#32, 0x5400014d#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64, 0x1c#64] },
    { addr := 0x20#64,
      insns := [0x7100251f#32, 0x5400038d#32],
      staticPcs := [0x20#64, 0x24#64] },
    { addr := 0x28#64,
      insns := [0x7100291f#32, 0x54000760#32],
      staticPcs := [0x28#64, 0x2c#64] },
    { addr := 0x30#64,
      insns := [0x71002d1f#32, 0x54000780#32],
      staticPcs := [0x30#64, 0x34#64] },
    { addr := 0x38#64,
      insns := [0x7100311f#32, 0x54000620#32],
      staticPcs := [0x38#64, 0x3c#64] },
    { addr := 0x40#64,
      insns := [0x14000054#32],
      staticPcs := [0x40#64] },
    { addr := 0x44#64,
      insns := [0x7100051f#32, 0x5400018c#32],
      staticPcs := [0x44#64, 0x48#64] },
    { addr := 0x4c#64,
      insns := [0x340005a8#32],
      staticPcs := [0x4c#64] },
    { addr := 0x50#64,
      insns := [0x7100051f#32, 0x540009e1#32],
      staticPcs := [0x50#64, 0x54#64] },
    { addr := 0x58#64,
      insns := [0xaa0103e0#32, 0xaa0203e1#32, 0x2a0303f4#32, 0xaa0403f5#32, 0x94000000#32, 0xaa1503e4#32, 0x2a1403e3#32, 0x1400002f#32],
      staticPcs := [0x58#64, 0x5c#64, 0x60#64, 0x64#64, 0x68#64, 0x6c#64, 0x70#64, 0x74#64] },
    { addr := 0x78#64,
      insns := [0x7100091f#32, 0x54000480#32],
      staticPcs := [0x78#64, 0x7c#64] },
    { addr := 0x80#64,
      insns := [0x71000d1f#32, 0x54000861#32],
      staticPcs := [0x80#64, 0x84#64] },
    { addr := 0x88#64,
      insns := [0xaa1303e8#32, 0xb8404500#32, 0x14000027#32],
      staticPcs := [0x88#64, 0x8c#64, 0x90#64] },
    { addr := 0x94#64,
      insns := [0x7100111f#32, 0x54000340#32],
      staticPcs := [0x94#64, 0x98#64] },
    { addr := 0x9c#64,
      insns := [0x7100251f#32, 0x54000781#32],
      staticPcs := [0x9c#64, 0xa0#64] },
    { addr := 0xa4#64,
      insns := [0xaa1f03e8#32, 0x928000ca#32, 0xaa1303e9#32, 0xaa1303eb#32],
      staticPcs := [0xa4#64, 0xa8#64, 0xac#64, 0xb0#64] },
    { addr := 0xb4#64,
      insns := [0xeb02017f#32, 0x540006c0#32],
      staticPcs := [0xb4#64, 0xb8#64] },
    { addr := 0xbc#64,
      insns := [0x3840156c#32, 0x91001d4a#32, 0x91000529#32, 0x9240198d#32, 0x9aca21ad#32, 0xaa0801a8#32, 0x373fff0c#32],
      staticPcs := [0xbc#64, 0xc0#64, 0xc4#64, 0xc8#64, 0xcc#64, 0xd0#64, 0xd4#64] },
    { addr := 0xd8#64,
      insns := [0x11001d4b#32, 0x9280000d#32, 0xf100e55f#32, 0x528007ea#32, 0x9acb21ab#32, 0xf9000029#32, 0x7a4a3180#32, 0x9a9f816a#32, 0xaa0a0100#32, 0x1400000d#32],
      staticPcs := [0xd8#64, 0xdc#64, 0xe0#64, 0xe4#64, 0xe8#64, 0xec#64, 0xf0#64, 0xf4#64, 0xf8#64, 0xfc#64] },
    { addr := 0x100#64,
      insns := [0xaa1303e8#32, 0xf8408500#32, 0x14000009#32],
      staticPcs := [0x100#64, 0x104#64, 0x108#64] },
    { addr := 0x10c#64,
      insns := [0xaa1303e8#32, 0x78402500#32, 0x14000006#32],
      staticPcs := [0x10c#64, 0x110#64, 0x114#64] },
    { addr := 0x118#64,
      insns := [0xaa1303e8#32, 0x78802500#32, 0x14000003#32],
      staticPcs := [0x118#64, 0x11c#64, 0x120#64] },
    { addr := 0x124#64,
      insns := [0xaa1303e8#32, 0xb8804500#32],
      staticPcs := [0x124#64, 0x128#64] },
    { addr := 0x12c#64,
      insns := [0xf9000028#32],
      staticPcs := [0x12c#64] },
    { addr := 0x130#64,
      insns := [0x12001c68#32, 0x53041908#32, 0x7100051f#32, 0x5400016c#32],
      staticPcs := [0x130#64, 0x134#64, 0x138#64, 0x13c#64] },
    { addr := 0x140#64,
      insns := [0x34000088#32],
      staticPcs := [0x140#64] },
    { addr := 0x144#64,
      insns := [0x7100051f#32, 0x54000241#32],
      staticPcs := [0x144#64, 0x148#64] },
    { addr := 0x14c#64,
      insns := [0x8b130000#32],
      staticPcs := [0x14c#64] },
    { addr := 0x150#64,
      insns := [0x36380043#32],
      staticPcs := [0x150#64] },
    { addr := 0x154#64,
      insns := [0xf9400000#32],
      staticPcs := [0x154#64] },
    { addr := 0x158#64,
      insns := [0xa9424ff4#32, 0xf9400bf5#32, 0xa8c37bfd#32, 0xd65f03c0#32],
      staticPcs := [0x158#64, 0x15c#64, 0x160#64, 0x164#64] },
    { addr := 0x168#64,
      insns := [0x71000d1f#32, 0x540000cc#32],
      staticPcs := [0x168#64, 0x16c#64] },
    { addr := 0x170#64,
      insns := [0x54000121#32],
      staticPcs := [0x170#64] },
    { addr := 0x174#64,
      insns := [0xb40000e4#32],
      staticPcs := [0x174#64] },
    { addr := 0x178#64,
      insns := [0x8b040000#32, 0x363ffee3#32],
      staticPcs := [0x178#64, 0x17c#64] },
    { addr := 0x180#64,
      insns := [0x17fffff5#32],
      staticPcs := [0x180#64] },
    { addr := 0x184#64,
      insns := [0x7100111f#32, 0x54000040#32],
      staticPcs := [0x184#64, 0x188#64] },
    { addr := 0x18c#64,
      insns := [0x7100151f#32],
      staticPcs := [0x18c#64] },
    { addr := 0x190#64,
      insns := [0x94000000#32],
      staticPcs := [0x190#64] },
    { addr := 0x194#64,
      insns := [0x7100091f#32, 0x94000000#32],
      staticPcs := [0x194#64, 0x198#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def encodedPtrDecode_prologue : PrologueShape := {
  spAdjusts := [{ insnOffset := 0, delta := (-48) }],
  totalFrameBytes := 48
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem encodedPtrDecode_prologue_valid :
    PrologueShape.isValidArm64 encodedPtrDecode_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `encodedPtrDecode` (`ProofLib.V4.CallConv`). -/
def encodedPtrDecode_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (1, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (2, {
    argLocs := [],
    retLocs := [],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [],
    retTys := [],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `encodedPtrDecode` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def encodedPtrDecode_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (encodedPtrDecode_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def encodedPtrDecode_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 8, align := 8 }],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (-24)) [],
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (15#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.load .w64 8,
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolXor [3, 0],
        Op.pure .boolOr [3, 0],
      ],
      term := Term.condBr 0 6 [19, 18, 17, 16, 11, 10] 1 [19, 18, 17, 16, 11, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (9#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolXor [3, 0],
        Op.pure .boolOr [3, 0],
      ],
      term := Term.condBr 0 13 [15, 14, 13, 12, 11, 10] 2 [15, 13, 12, 11, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (10#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.condBr 2 21 [12, 11, 10, 8] 3 [12, 11, 10, 9, 8] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (11#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.condBr 2 22 [12, 11, 10, 8] 4 [12, 11, 10, 9, 8] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (12#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.condBr 2 19 [12, 11, 10, 8] 5 [] },
    { params := [],
      ops := [
      ],
      term := Term.br 38 [] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
        Op.pure .boolXor [4, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 10 [17, 15, 14, 13, 12] 7 [17, 16, 15, 14, 13, 12] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 19 [8, 6, 5, 3] 8 [8, 7, 6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 38 [] 9 [14, 13, 12, 11, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 6],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [7],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 10],
        Op.call 0 1 [8, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 2],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 24 [6, 0, 4, 17] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.condBr 2 20 [12, 11, 10, 8] 11 [12, 11, 10, 9, 8] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 38 [] 12 [13, 12, 11, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w32 2,
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.condBr 2 19 [13, 11, 10, 8] 14 [13, 12, 11, 10, 9, 8] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (9#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 38 [] 15 [14, 13, 12, 11, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 (18446744073709551609#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 7],
      ],
      term := Term.br 16 [12, 11, 10, 9, 5, 8, 2, 4, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [0, 7],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [4, 11],
        Op.pure (.ovf .subS .w64) [5, 12],
      ],
      term := Term.condBr 2 38 [] 17 [14, 13, 12, 11, 10, 9, 8, 7, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w8 2,
        Op.pure (.zext .w8 .w64) [0],
        Op.pure (.const .w64 (7#64)) [],
        Op.pure (.bin .add .w64) [6, 0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [9, 0],
        Op.pure (.const .w64 (127#64)) [],
        Op.pure (.bin .and .w64) [5, 0],
        Op.pure (.bin .shl .w64) [0, 4],
        Op.pure (.bin .or .w64) [0, 15],
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [9, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 16 [24, 23, 22, 21, 4, 19, 8, 10, 14] 18 [24, 22, 21, 4, 19, 8, 10, 12] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (7#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (18446744073709551615#64)) [],
        Op.pure (.const .w64 (57#64)) [],
        Op.pure (.bin .sub .w64) [7, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [11, 4],
        Op.pure (.ovf .subS .w64) [12, 5],
        Op.pure (.const .w32 (63#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.bin .shl .w64) [9, 10],
        Op.store .w64 22 17,
        Op.pure .boolNot [4],
        Op.pure (.trunc .w64 .w32) [16],
        Op.pure (.trunc .w64 .w32) [3],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure (.constBool false) [],
        Op.pure (.constBool false) [],
        Op.pure (.constBool false) [],
        Op.pure (.constBool false) [],
        Op.pure (.select .bool) [12, 7, 3],
        Op.pure (.select .bool) [13, 7, 3],
        Op.pure (.select .bool) [14, 7, 3],
        Op.pure (.select .bool) [15, 7, 3],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.select (.int .w64)) [1, 20, 0],
        Op.pure (.bin .or .w64) [40, 0],
      ],
      term := Term.br 24 [0, 43, 42, 40] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 2,
      ],
      term := Term.br 23 [0, 8, 7, 6, 1, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w16 2,
        Op.pure (.zext .w16 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w16 2,
        Op.pure (.sext .w16 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w32 2,
        Op.pure (.sext .w32 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.store .w64 4 1,
      ],
      term := Term.br 24 [5, 3, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.bin .lshr .w32) [1, 0],
        Op.pure (.const .w32 (7#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
        Op.pure .boolXor [4, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 31 [25, 24, 23, 12] 25 [25, 24, 12, 22] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 28 [6, 5] 26 [6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
      ],
      term := Term.condBr 0 38 [] 27 [12, 11, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [2, 0],
      ],
      term := Term.br 28 [0, 2] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 30 [5] 29 [5] },
    { params := [(.int .w64)],
      ops := [
        Op.load .w64 0,
      ],
      term := Term.br 30 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
        Op.pure .boolXor [4, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 36 [12] 32 [15, 14, 13, 12, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), .bool],
      ops := [
        Op.pure .boolNot [0],
      ],
      term := Term.condBr 0 39 [2] 33 [5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 38 [] 34 [4, 3, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [3, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 30 [4] 35 [4] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.br 29 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.condBr 2 38 [] 37 [8] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (5#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.br 38 [] },
    { params := [],
      ops := [
        Op.call 1 2 [],
      ],
      term := Term.unreachable },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.call 1 2 [],
      ],
      term := Term.unreachable },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def encodedPtrDecode_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable encodedPtrDecode_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((encodedPtrDecode_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable encodedPtrDecode_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def encodedPtrDecode_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := encodedPtrDecode_l0.entry,
  blocks := encodedPtrDecode_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `encodedPtrDecode`. -/
def encodedPtrDecode_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 3 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 4 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 5 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 6 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 7 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 8 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 9 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 10 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 11 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 12 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 13 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 14 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 15 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 16 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19, Arm64Loc.x9, Arm64Loc.x10, Arm64Loc.x11]
    | 17 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19, Arm64Loc.x9, Arm64Loc.x10, Arm64Loc.x11]
    | 18 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19, Arm64Loc.x9, Arm64Loc.x10, Arm64Loc.x12]
    | 19 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 20 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 21 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 22 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 23 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.x19]
    | 24 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19]
    | 25 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x8, Arm64Loc.x19]
    | 26 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x8, Arm64Loc.x19]
    | 27 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x19]
    | 28 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3]
    | 29 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 30 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 31 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8]
    | 32 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x8, Arm64Loc.flagZ]
    | 33 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x4]
    | 34 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x3, Arm64Loc.x4]
    | 35 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 36 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x8]
    | 37 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x8]
    | 38 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 39 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x8]
    | _ => [],
  blkSpOff := fun bid =>
    match bid with
    | 0 => (0)
    | 1 => (-48)
    | 2 => (-48)
    | 3 => (-48)
    | 4 => (-48)
    | 5 => (-48)
    | 6 => (-48)
    | 7 => (-48)
    | 8 => (-48)
    | 9 => (-48)
    | 10 => (-48)
    | 11 => (-48)
    | 12 => (-48)
    | 13 => (-48)
    | 14 => (-48)
    | 15 => (-48)
    | 16 => (-48)
    | 17 => (-48)
    | 18 => (-48)
    | 19 => (-48)
    | 20 => (-48)
    | 21 => (-48)
    | 22 => (-48)
    | 23 => (-48)
    | 24 => (-48)
    | 25 => (-48)
    | 26 => (-48)
    | 27 => (-48)
    | 28 => (-48)
    | 29 => (-48)
    | 30 => (-48)
    | 31 => (-48)
    | 32 => (-48)
    | 33 => (-48)
    | 34 => (-48)
    | 35 => (-48)
    | 36 => (-48)
    | 37 => (-48)
    | 38 => (-48)
    | 39 => (-48)
    | _ => 0,
  blkSaved := fun bid =>
    match bid with
    | 0 => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 1 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 2 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 3 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 4 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 5 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 6 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 7 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 8 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 9 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 10 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 11 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 12 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 13 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 14 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 15 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 16 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 17 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 18 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 19 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 20 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 21 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 22 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 23 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 24 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 25 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 26 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 27 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 28 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 29 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 30 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 31 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 32 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 33 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 34 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 35 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 36 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 37 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 38 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 39 => [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun bid =>
    match bid with
    | 0 => .inReg
    | 1 => .spilled (-40) .w64
    | 2 => .spilled (-40) .w64
    | 3 => .spilled (-40) .w64
    | 4 => .spilled (-40) .w64
    | 5 => .spilled (-40) .w64
    | 6 => .spilled (-40) .w64
    | 7 => .spilled (-40) .w64
    | 8 => .spilled (-40) .w64
    | 9 => .spilled (-40) .w64
    | 10 => .spilled (-40) .w64
    | 11 => .spilled (-40) .w64
    | 12 => .spilled (-40) .w64
    | 13 => .spilled (-40) .w64
    | 14 => .spilled (-40) .w64
    | 15 => .spilled (-40) .w64
    | 16 => .spilled (-40) .w64
    | 17 => .spilled (-40) .w64
    | 18 => .spilled (-40) .w64
    | 19 => .spilled (-40) .w64
    | 20 => .spilled (-40) .w64
    | 21 => .spilled (-40) .w64
    | 22 => .spilled (-40) .w64
    | 23 => .spilled (-40) .w64
    | 24 => .spilled (-40) .w64
    | 25 => .spilled (-40) .w64
    | 26 => .spilled (-40) .w64
    | 27 => .spilled (-40) .w64
    | 28 => .spilled (-40) .w64
    | 29 => .spilled (-40) .w64
    | 30 => .spilled (-40) .w64
    | 31 => .spilled (-40) .w64
    | 32 => .spilled (-40) .w64
    | 33 => .spilled (-40) .w64
    | 34 => .spilled (-40) .w64
    | 35 => .spilled (-40) .w64
    | 36 => .spilled (-40) .w64
    | 37 => .spilled (-40) .w64
    | 38 => .spilled (-40) .w64
    | 39 => .spilled (-40) .w64
    | _ => .inReg,
  blkSpills := fun _ => [{ slot := 0, offsetFromEntrySp := (-24), size := 8 }]
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `encodedPtrDecode`. -/
def encodedPtrDecode_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced encodedPtrDecode_callConvs encodedPtrDecode_hints encodedPtrDecode_l0_instrs

/-! ### encodedPtrDecode_shard0 -/
theorem encodedPtrDecode_cert1_shard0_ok :
    checkL0L1Slice encodedPtrDecode_structuralCheck encodedPtrDecode_l0 encodedPtrDecode_l1 0 12 = true := by
  decide

theorem encodedPtrDecode_cert1_shard0 :
    ListForall2
      (fun p blk => encodedPtrDecode_structuralCheck.checkBlock encodedPtrDecode_l0 encodedPtrDecode_l1 p.2 p.1 blk = true)
      (((encodedPtrDecode_l0.blocks.drop 0).take 12).zipIdx 0)
      ((encodedPtrDecode_l1.blocks.drop 0).take 12) :=
  l0L1Slice_ok encodedPtrDecode_structuralCheck encodedPtrDecode_l0 encodedPtrDecode_l1 0 12 encodedPtrDecode_cert1_shard0_ok

/-! ### encodedPtrDecode_shard1 -/
theorem encodedPtrDecode_cert1_shard1_ok :
    checkL0L1Slice encodedPtrDecode_structuralCheck encodedPtrDecode_l0 encodedPtrDecode_l1 12 10 = true := by
  decide

theorem encodedPtrDecode_cert1_shard1 :
    ListForall2
      (fun p blk => encodedPtrDecode_structuralCheck.checkBlock encodedPtrDecode_l0 encodedPtrDecode_l1 p.2 p.1 blk = true)
      (((encodedPtrDecode_l0.blocks.drop 12).take 10).zipIdx 12)
      ((encodedPtrDecode_l1.blocks.drop 12).take 10) :=
  l0L1Slice_ok encodedPtrDecode_structuralCheck encodedPtrDecode_l0 encodedPtrDecode_l1 12 10 encodedPtrDecode_cert1_shard1_ok

/-! ### encodedPtrDecode_shard2 -/
theorem encodedPtrDecode_cert1_shard2_ok :
    checkL0L1Slice encodedPtrDecode_structuralCheck encodedPtrDecode_l0 encodedPtrDecode_l1 22 18 = true := by
  decide

theorem encodedPtrDecode_cert1_shard2 :
    ListForall2
      (fun p blk => encodedPtrDecode_structuralCheck.checkBlock encodedPtrDecode_l0 encodedPtrDecode_l1 p.2 p.1 blk = true)
      (((encodedPtrDecode_l0.blocks.drop 22).take 18).zipIdx 22)
      ((encodedPtrDecode_l1.blocks.drop 22).take 18) :=
  l0L1Slice_ok encodedPtrDecode_structuralCheck encodedPtrDecode_l0 encodedPtrDecode_l1 22 18 encodedPtrDecode_cert1_shard2_ok

/-! ### encodedPtrDecode_top -/
/-- Balanced `ListForall2.append_zipIdx` shard composition for `encoded_ptr_decode`. -/
theorem encodedPtrDecode_cert1_shards_ok :
    L0L1BlocksOk encodedPtrDecode_structuralCheck encodedPtrDecode_l0 encodedPtrDecode_l1 :=
  (ListForall2.append_zipIdx 12 encodedPtrDecode_cert1_shard0 (ListForall2.append_zipIdx 22 encodedPtrDecode_cert1_shard1 encodedPtrDecode_cert1_shard2))

/-- Static well-formedness check (`V4Fn.wf`) for `encodedPtrDecode_l1`. -/
theorem encodedPtrDecode_l1_wf :
    encodedPtrDecode_l1.wf arm64RawTable encodedPtrDecode_callConvs.sigOf = true := by
  decide

/-! ### encodedPtrDecode_cert2 -/
def encodedPtrDecode_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 8, align := 8 }],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (15#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.load .w64 7,
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.ovf .subS .w32) [5, 4],
        Op.pure .boolXor [2, 0],
        Op.pure .boolOr [2, 0],
      ],
      term := Term.condBr 0 6 [17, 16, 15, 14, 10, 9] 1 [17, 16, 15, 14, 10, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (9#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.ovf .subS .w32) [5, 4],
        Op.pure .boolXor [2, 0],
        Op.pure .boolOr [2, 0],
      ],
      term := Term.condBr 0 13 [14, 13, 12, 11, 10, 9] 2 [14, 12, 11, 10, 9] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (10#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 21 [9, 8, 7, 5] 3 [9, 8, 7, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (11#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 22 [9, 8, 7, 5] 4 [9, 8, 7, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (12#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 19 [9, 8, 7, 5] 5 [] },
    { params := [],
      ops := [
      ],
      term := Term.br 38 [] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .subS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 10 [15, 13, 12, 11, 10] 7 [15, 14, 13, 12, 11, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 19 [8, 6, 5, 3] 8 [8, 7, 6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 38 [] 9 [10, 9, 8, 7, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 6],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [7],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 10],
        Op.call 0 1 [8, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 2],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [6],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 24 [6, 0, 4, 17] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 20 [9, 8, 7, 5] 11 [9, 8, 7, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 38 [] 12 [9, 8, 7, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w32 2,
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 19 [10, 8, 7, 5] 14 [10, 9, 8, 7, 6, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (9#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 38 [] 15 [10, 9, 8, 7, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [1, 0],
        Op.pure (.const .w64 (18446744073709551609#64)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 7],
      ],
      term := Term.br 16 [12, 11, 10, 9, 5, 8, 2, 4, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [0, 7],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 38 [] 17 [11, 10, 9, 8, 7, 6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w8 2,
        Op.pure (.zext .w8 .w64) [0],
        Op.pure (.const .w64 (7#64)) [],
        Op.pure (.bin .add .w64) [6, 0],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [9, 0],
        Op.pure (.const .w64 (127#64)) [],
        Op.pure (.bin .and .w64) [5, 0],
        Op.pure (.bin .shl .w64) [0, 4],
        Op.pure (.bin .or .w64) [0, 15],
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [9, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 16 [24, 23, 22, 21, 4, 19, 8, 10, 14] 18 [24, 22, 21, 4, 19, 8, 10, 12] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (7#32)) [],
        Op.pure (.bin .add .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (18446744073709551615#64)) [],
        Op.pure (.const .w64 (57#64)) [],
        Op.pure (.const .w32 (63#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.bin .shl .w64) [3, 4],
        Op.store .w64 16 11,
        Op.pure (.cmp .ult .w64) [10, 3],
        Op.pure (.trunc .w64 .w32) [10],
        Op.pure (.trunc .w64 .w32) [3],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
        Op.pure (.cmp .uge .w32) [4, 3],
        Op.pure (.constBool false) [],
        Op.pure (.constBool false) [],
        Op.pure (.select .bool) [8, 3, 1],
        Op.pure (.select .bool) [9, 3, 1],
        Op.pure .boolNot [1],
        Op.pure .boolAnd [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.select (.int .w64)) [1, 14, 0],
        Op.pure (.bin .or .w64) [28, 0],
      ],
      term := Term.br 24 [0, 31, 30, 28] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w64 2,
      ],
      term := Term.br 23 [0, 8, 7, 6, 1, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w16 2,
        Op.pure (.zext .w16 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w16 2,
        Op.pure (.sext .w16 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.load .w32 2,
        Op.pure (.sext .w32 .w64) [0],
      ],
      term := Term.br 23 [0, 9, 8, 7, 2, 6] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.store .w64 4 1,
      ],
      term := Term.br 24 [5, 3, 2, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.const .w32 (255#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.bin .lshr .w32) [1, 0],
        Op.pure (.const .w32 (7#32)) [],
        Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.ovf .subS .w32) [4, 3],
        Op.pure (.cmp .ne .w32) [3, 2],
        Op.pure .boolXor [2, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 31 [23, 22, 21, 10] 25 [23, 22, 10, 20] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 28 [6, 5] 26 [6, 5, 4, 3] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 38 [] 27 [8, 7, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [2, 0],
      ],
      term := Term.br 28 [0, 2] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 30 [5] 29 [5] },
    { params := [(.int .w64)],
      ops := [
        Op.load .w64 0,
      ],
      term := Term.br 30 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.ovf .subS .w32) [5, 4],
        Op.pure (.cmp .ne .w32) [4, 3],
        Op.pure .boolXor [3, 1],
        Op.pure .boolNot [0],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 36 [11] 32 [14, 13, 12, 11, 5] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), .bool],
      ops := [
      ],
      term := Term.condBr 0 33 [4, 3, 2] 39 [1] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 38 [] 34 [4, 3, 2] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [3, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 30 [4] 35 [4] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.br 29 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .eq .w32) [1, 0],
      ],
      term := Term.condBr 0 38 [] 37 [5] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.br 38 [] },
    { params := [],
      ops := [
        Op.call 1 2 [],
      ],
      term := Term.unreachable },
    { params := [(.int .w64)],
      ops := [
        Op.call 1 2 [],
      ],
      term := Term.unreachable },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def encodedPtrDecode_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def encodedPtrDecode_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 9), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 74)]

/-- Legible `OriginMem` hints for `encodedPtrDecode` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #1 `arg1` (.mut, len=symbolic, publicBase=true)
  - origin #5 `stack_0` (.immut q, len=8B, publicBase=true)
Memory accesses (10):
  - b0.s4 load .w64 via v1 -> arg1 (8B)
  - b12.s4 load .w32 via v172 -> <flat-fallback> [flat]
  - b17.s2 load .w8 via v242 -> <flat-fallback> [flat]
  - b18.s9 store .w64 via v259 -> arg1 (8B)
  - b19.s4 load .w64 via v309 -> <flat-fallback> [flat]
  - b20.s4 load .w16 via v318 -> <flat-fallback> [flat]
  - b21.s4 load .w16 via v328 -> <flat-fallback> [flat]
  - b22.s4 load .w32 via v338 -> <flat-fallback> [flat]
  - b23.s0 store .w64 via v344 -> arg1 (8B)
  - b29.s0 load .w64 via v405 -> <flat-fallback> [flat]
-/
def encodedPtrDecode_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (1, "arg1", Kind.mut, none, true),
  (5, "stack_0", Kind.immut .discarded, some 8, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `encodedPtrDecode_l2`. -/
theorem encodedPtrDecode_l2_wf :
    encodedPtrDecode_l2.wf arm64RawTable encodedPtrDecode_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def encodedPtrDecode_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers encodedPtrDecode_l2 encodedPtrDecode_l1

/-! ### fieldSqrKernel_cert1 -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def fieldSqrKernel_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def fieldSqrKernel_l0 : MachCFG (BitVec 32) := {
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
def fieldSqrKernel_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem fieldSqrKernel_prologue_valid :
    PrologueShape.isValidArm64 fieldSqrKernel_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `fieldSqrKernel` (`ProofLib.V4.CallConv`). -/
def fieldSqrKernel_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `fieldSqrKernel` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def fieldSqrKernel_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (fieldSqrKernel_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def fieldSqrKernel_l1 : V4Fn := {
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
        Op.pure (.bin .mulhU .w64) [9, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [11, 8],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [13, 10],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [15, 13],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [17, 15],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [18, 17],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [20, 19],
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
        Op.pure (.bin .mulhU .w64) [37, 36],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [40, 38],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [42, 40],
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
        Op.pure (.bin .mulhU .w64) [75, 75],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [76, 76],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [78, 78],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [79, 79],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [81, 81],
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
        Op.pure (.bin .mulhU .w64) [138, 138],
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
        Op.pure (.bin .mulhU .w64) [165, 21],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [167, 17],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [169, 19],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [171, 15],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [173, 17],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [175, 13],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [177, 15],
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
def fieldSqrKernel_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable fieldSqrKernel_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((fieldSqrKernel_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable fieldSqrKernel_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def fieldSqrKernel_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := fieldSqrKernel_l0.entry,
  blocks := fieldSqrKernel_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `fieldSqrKernel`. -/
def fieldSqrKernel_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x19, Arm64Loc.x20]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `fieldSqrKernel`. -/
def fieldSqrKernel_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced fieldSqrKernel_callConvs fieldSqrKernel_hints fieldSqrKernel_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `fieldSqrKernel_l1`. -/
theorem fieldSqrKernel_l1_wf :
    fieldSqrKernel_l1.wf arm64RawTable fieldSqrKernel_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `field_sqr_kernel` under `LeakModel .traced`. -/
theorem fieldSqrKernel_cert1_structural_ok :
    checkL0L1 fieldSqrKernel_structuralCheck fieldSqrKernel_l0 fieldSqrKernel_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `field_sqr_kernel` (plugs into `l0ToL1_sound_of_blocks_*`). -/
theorem fieldSqrKernel_cert1_blocks_ok :
    L0L1BlocksOk fieldSqrKernel_structuralCheck fieldSqrKernel_l0 fieldSqrKernel_l1 :=
  l0L1BlocksOk_of_check fieldSqrKernel_structuralCheck fieldSqrKernel_l0 fieldSqrKernel_l1 fieldSqrKernel_cert1_structural_ok

/-! ### fieldSqrKernel_cert2 -/
def fieldSqrKernel_l2 : V4Fn := {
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
        Op.pure (.bin .mulhU .w64) [9, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [11, 8],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [13, 10],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [15, 13],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [17, 15],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [18, 17],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [20, 19],
        Op.pure (.bin .add .w64) [12, 5],
        Op.pure (.ovf .addU .w64) [13, 6],
        Op.pure (.adc .w64) [11, 6, 0],
        Op.pure (.adcCarry .w64) [12, 7, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.adc .w64) [5, 0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [27, 26],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [29, 28],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [32, 30],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [34, 32],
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
        Op.pure (.bin .mulhU .w64) [51, 51],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [52, 52],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [54, 54],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [55, 55],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [57, 57],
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
        Op.pure (.bin .mulhU .w64) [82, 82],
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
        Op.pure (.bin .mulhU .w64) [93, 9],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [95, 9],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [97, 11],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [99, 11],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [101, 13],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .mul .w64) [103, 13],
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .mulhU .w64) [105, 15],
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
def fieldSqrKernel_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def fieldSqrKernel_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 1), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 113)]

/-- Legible `OriginMem` hints for `fieldSqrKernel` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
def fieldSqrKernel_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `fieldSqrKernel_l2`. -/
theorem fieldSqrKernel_l2_wf :
    fieldSqrKernel_l2.wf arm64RawTable fieldSqrKernel_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def fieldSqrKernel_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers fieldSqrKernel_l2 fieldSqrKernel_l1

/-! ### errnoSwitch_meta -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def errnoSwitch_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def errnoSwitch_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0x51000408#32, 0x7101e51f#32, 0x54000a48#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64] },
    { addr := 0xc#64,
      insns := [0x90000009#32, 0x91000129#32, 0x52800440#32, 0x1000008a#32, 0x3868692b#32, 0x8b0b094a#32, 0xd61f0140#32],
      staticPcs := [0xc#64, 0x10#64, 0x14#64, 0x18#64, 0x1c#64, 0x20#64, 0x24#64] },
    { addr := 0x28#64,
      insns := [0x52800020#32],
      staticPcs := [0x28#64] },
    { addr := 0x2c#64,
      insns := [0xd65f03c0#32],
      staticPcs := [0x2c#64] },
    { addr := 0x30#64,
      insns := [0x52800480#32, 0xd65f03c0#32],
      staticPcs := [0x30#64, 0x34#64] },
    { addr := 0x38#64,
      insns := [0x52800500#32, 0xd65f03c0#32],
      staticPcs := [0x38#64, 0x3c#64] },
    { addr := 0x40#64,
      insns := [0x528000c0#32, 0xd65f03c0#32],
      staticPcs := [0x40#64, 0x44#64] },
    { addr := 0x48#64,
      insns := [0x52800260#32, 0xd65f03c0#32],
      staticPcs := [0x48#64, 0x4c#64] },
    { addr := 0x50#64,
      insns := [0x528004e0#32, 0xd65f03c0#32],
      staticPcs := [0x50#64, 0x54#64] },
    { addr := 0x58#64,
      insns := [0x52800040#32, 0xd65f03c0#32],
      staticPcs := [0x58#64, 0x5c#64] },
    { addr := 0x60#64,
      insns := [0x52800200#32, 0xd65f03c0#32],
      staticPcs := [0x60#64, 0x64#64] },
    { addr := 0x68#64,
      insns := [0x52800320#32, 0xd65f03c0#32],
      staticPcs := [0x68#64, 0x6c#64] },
    { addr := 0x70#64,
      insns := [0x52800060#32, 0xd65f03c0#32],
      staticPcs := [0x70#64, 0x74#64] },
    { addr := 0x78#64,
      insns := [0x52800160#32, 0xd65f03c0#32],
      staticPcs := [0x78#64, 0x7c#64] },
    { addr := 0x80#64,
      insns := [0x528003e0#32, 0xd65f03c0#32],
      staticPcs := [0x80#64, 0x84#64] },
    { addr := 0x88#64,
      insns := [0x52800340#32, 0xd65f03c0#32],
      staticPcs := [0x88#64, 0x8c#64] },
    { addr := 0x90#64,
      insns := [0x52800420#32, 0xd65f03c0#32],
      staticPcs := [0x90#64, 0x94#64] },
    { addr := 0x98#64,
      insns := [0x52800100#32, 0xd65f03c0#32],
      staticPcs := [0x98#64, 0x9c#64] },
    { addr := 0xa0#64,
      insns := [0x52800380#32, 0xd65f03c0#32],
      staticPcs := [0xa0#64, 0xa4#64] },
    { addr := 0xa8#64,
      insns := [0x528001c0#32, 0xd65f03c0#32],
      staticPcs := [0xa8#64, 0xac#64] },
    { addr := 0xb0#64,
      insns := [0x52800180#32, 0xd65f03c0#32],
      staticPcs := [0xb0#64, 0xb4#64] },
    { addr := 0xb8#64,
      insns := [0x528001a0#32, 0xd65f03c0#32],
      staticPcs := [0xb8#64, 0xbc#64] },
    { addr := 0xc0#64,
      insns := [0x52800120#32, 0xd65f03c0#32],
      staticPcs := [0xc0#64, 0xc4#64] },
    { addr := 0xc8#64,
      insns := [0x528000a0#32, 0xd65f03c0#32],
      staticPcs := [0xc8#64, 0xcc#64] },
    { addr := 0xd0#64,
      insns := [0x528004c0#32, 0xd65f03c0#32],
      staticPcs := [0xd0#64, 0xd4#64] },
    { addr := 0xd8#64,
      insns := [0x528003c0#32, 0xd65f03c0#32],
      staticPcs := [0xd8#64, 0xdc#64] },
    { addr := 0xe0#64,
      insns := [0x52800460#32, 0xd65f03c0#32],
      staticPcs := [0xe0#64, 0xe4#64] },
    { addr := 0xe8#64,
      insns := [0x52800220#32, 0xd65f03c0#32],
      staticPcs := [0xe8#64, 0xec#64] },
    { addr := 0xf0#64,
      insns := [0x52800280#32, 0xd65f03c0#32],
      staticPcs := [0xf0#64, 0xf4#64] },
    { addr := 0xf8#64,
      insns := [0x528001e0#32, 0xd65f03c0#32],
      staticPcs := [0xf8#64, 0xfc#64] },
    { addr := 0x100#64,
      insns := [0x52800080#32, 0xd65f03c0#32],
      staticPcs := [0x100#64, 0x104#64] },
    { addr := 0x108#64,
      insns := [0x52800140#32, 0xd65f03c0#32],
      staticPcs := [0x108#64, 0x10c#64] },
    { addr := 0x110#64,
      insns := [0x2a1f03e0#32, 0xd65f03c0#32],
      staticPcs := [0x110#64, 0x114#64] },
    { addr := 0x118#64,
      insns := [0x528003a0#32, 0xd65f03c0#32],
      staticPcs := [0x118#64, 0x11c#64] },
    { addr := 0x120#64,
      insns := [0x528000e0#32, 0xd65f03c0#32],
      staticPcs := [0x120#64, 0x124#64] },
    { addr := 0x128#64,
      insns := [0x52800300#32, 0xd65f03c0#32],
      staticPcs := [0x128#64, 0x12c#64] },
    { addr := 0x130#64,
      insns := [0x52800360#32, 0xd65f03c0#32],
      staticPcs := [0x130#64, 0x134#64] },
    { addr := 0x138#64,
      insns := [0x52800400#32, 0xd65f03c0#32],
      staticPcs := [0x138#64, 0x13c#64] },
    { addr := 0x140#64,
      insns := [0x52800240#32, 0xd65f03c0#32],
      staticPcs := [0x140#64, 0x144#64] },
    { addr := 0x148#64,
      insns := [0x528002c0#32, 0xd65f03c0#32],
      staticPcs := [0x148#64, 0x14c#64] },
    { addr := 0x150#64,
      insns := [0x52800540#32, 0xd65f03c0#32],
      staticPcs := [0x150#64, 0x154#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def errnoSwitch_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem errnoSwitch_prologue_valid :
    PrologueShape.isValidArm64 errnoSwitch_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `errnoSwitch` (`ProofLib.V4.CallConv`). -/
def errnoSwitch_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `errnoSwitch` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def errnoSwitch_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (errnoSwitch_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def errnoSwitch_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (121#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
      ],
      term := Term.condBr 0 40 [] 1 [10] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.pure (.const .w32 (34#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (40#64)) [],
        Op.pure (.bin .add .w64) [3, 4],
        Op.load .w8 0,
        Op.pure (.zext .w8 .w64) [0],
        Op.pure (.const .w64 (2#64)) [],
        Op.pure (.bin .shl .w64) [1, 0],
        Op.pure (.bin .add .w64) [5, 0],
      ],
      term := Term.switch 10 [(2, []), (32, []), (40, []), (26, []), (40, []), (40, []), (3, [7]), (40, []), (40, []), (40, []), (21, []), (24, []), (2, []), (40, []), (40, []), (18, []), (20, []), (14, []), (40, []), (19, []), (29, []), (28, []), (5, []), (5, []), (40, []), (33, []), (36, []), (35, []), (11, []), (27, []), (37, []), (13, []), (40, []), (40, []), (25, []), (16, []), (40, []), (4, []), (10, []), (38, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (4, []), (40, []), (40, []), (17, []), (22, []), (31, []), (23, []), (40, []), (6, []), (12, []), (40, []), (40, []), (34, []), (40, []), (40, []), (39, []), (9, []), (40, []), (30, []), (40, []), (8, []), (7, []), (40, []), (40, []), (40, []), (40, []), (40, []), (15, [])] none },
    { params := [],
      ops := [
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (36#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (40#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (6#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (19#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (39#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (16#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (25#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (11#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (31#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (26#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (33#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (8#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (28#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (14#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (12#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (13#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (9#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (5#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (38#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (30#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (35#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (17#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (20#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (15#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (10#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (29#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (7#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (24#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (27#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (32#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (18#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (22#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (42#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def errnoSwitch_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable errnoSwitch_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((errnoSwitch_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable errnoSwitch_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def errnoSwitch_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := errnoSwitch_l0.entry,
  blocks := errnoSwitch_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `errnoSwitch`. -/
def errnoSwitch_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x8]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 3 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 4 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 5 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 6 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 7 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 8 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 9 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 10 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 11 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 12 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 13 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 14 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 15 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 16 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 17 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 18 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 19 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 20 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 21 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 22 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 23 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 24 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 25 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 26 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 27 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 28 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 29 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 30 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 31 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 32 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 33 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 34 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 35 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 36 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 37 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 38 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 39 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | 40 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `errnoSwitch`. -/
def errnoSwitch_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased errnoSwitch_callConvs errnoSwitch_hints errnoSwitch_l0_instrs

/-! ### errnoSwitch_shard0 -/
theorem errnoSwitch_cert1_shard0_ok :
    checkL0L1Slice errnoSwitch_structuralCheck errnoSwitch_l0 errnoSwitch_l1 0 20 = true := by
  decide

theorem errnoSwitch_cert1_shard0 :
    ListForall2
      (fun p blk => errnoSwitch_structuralCheck.checkBlock errnoSwitch_l0 errnoSwitch_l1 p.2 p.1 blk = true)
      (((errnoSwitch_l0.blocks.drop 0).take 20).zipIdx 0)
      ((errnoSwitch_l1.blocks.drop 0).take 20) :=
  l0L1Slice_ok errnoSwitch_structuralCheck errnoSwitch_l0 errnoSwitch_l1 0 20 errnoSwitch_cert1_shard0_ok

/-! ### errnoSwitch_shard1 -/
theorem errnoSwitch_cert1_shard1_ok :
    checkL0L1Slice errnoSwitch_structuralCheck errnoSwitch_l0 errnoSwitch_l1 20 21 = true := by
  decide

theorem errnoSwitch_cert1_shard1 :
    ListForall2
      (fun p blk => errnoSwitch_structuralCheck.checkBlock errnoSwitch_l0 errnoSwitch_l1 p.2 p.1 blk = true)
      (((errnoSwitch_l0.blocks.drop 20).take 21).zipIdx 20)
      ((errnoSwitch_l1.blocks.drop 20).take 21) :=
  l0L1Slice_ok errnoSwitch_structuralCheck errnoSwitch_l0 errnoSwitch_l1 20 21 errnoSwitch_cert1_shard1_ok

/-! ### errnoSwitch_top -/
/-- Balanced `ListForall2.append_zipIdx` shard composition for `errno_switch`. -/
theorem errnoSwitch_cert1_shards_ok :
    L0L1BlocksOk errnoSwitch_structuralCheck errnoSwitch_l0 errnoSwitch_l1 :=
  (ListForall2.append_zipIdx 20 errnoSwitch_cert1_shard0 errnoSwitch_cert1_shard1)

/-- Static well-formedness check (`V4Fn.wf`) for `errnoSwitch_l1`. -/
theorem errnoSwitch_l1_wf :
    errnoSwitch_l1.wf arm64RawTable errnoSwitch_callConvs.sigOf = true := by
  decide

/-! ### errnoSwitch_cert2 -/
def errnoSwitch_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (121#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .uge .w32) [3, 2],
        Op.pure (.cmp .ne .w32) [2, 1],
        Op.pure .boolAnd [1, 0],
      ],
      term := Term.condBr 0 40 [] 1 [7] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.pure (.const .w32 (34#32)) [],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.bin .add .w64) [2, 3],
        Op.load .w8 0,
      ],
      term := Term.switch 5 [(2, []), (32, []), (40, []), (26, []), (40, []), (40, []), (3, [2]), (40, []), (40, []), (40, []), (21, []), (24, []), (2, []), (40, []), (40, []), (18, []), (20, []), (14, []), (40, []), (19, []), (29, []), (28, []), (5, []), (5, []), (40, []), (33, []), (36, []), (35, []), (11, []), (27, []), (37, []), (13, []), (40, []), (40, []), (25, []), (16, []), (40, []), (4, []), (10, []), (38, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (40, []), (4, []), (40, []), (40, []), (17, []), (22, []), (31, []), (23, []), (40, []), (6, []), (12, []), (40, []), (40, []), (34, []), (40, []), (40, []), (39, []), (9, []), (40, []), (30, []), (40, []), (8, []), (7, []), (40, []), (40, []), (40, []), (40, []), (40, []), (15, [])] none },
    { params := [],
      ops := [
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (36#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (40#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (6#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (19#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (39#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (16#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (25#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (3#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (11#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (31#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (26#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (33#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (8#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (28#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (14#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (12#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (13#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (9#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (5#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (38#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (30#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (35#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (17#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (20#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (15#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (4#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (10#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (29#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (7#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (24#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (27#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (32#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (18#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (22#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
        Op.pure (.const .w32 (42#32)) [],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def errnoSwitch_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def errnoSwitch_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 1), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 8)]

/-- Legible `OriginMem` hints for `errnoSwitch` (untrusted; checked against `Resolves`/`InstOk`).
Origins (1):
  - origin #1 `sym_switch_rodata` (.immut q, len=symbolic, publicBase=true)
Memory accesses (1):
  - b1.s4 load .w8 via v20 -> sym_switch_rodata + v15 (1B)
-/
def errnoSwitch_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (1, "sym_switch_rodata", Kind.immut .discarded, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `errnoSwitch_l2`. -/
theorem errnoSwitch_l2_wf :
    errnoSwitch_l2.wf arm64RawTable errnoSwitch_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def errnoSwitch_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers errnoSwitch_l2 errnoSwitch_l1

/-! ### aesGcmDitRound_cert1 -/
/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
def aesGcmDitRound_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
def aesGcmDitRound_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xad400400#32, 0x4e284820#32, 0x4e286800#32, 0x0ee1e002#32, 0x5e014002#32, 0xad000820#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
def aesGcmDitRound_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
theorem aesGcmDitRound_prologue_valid :
    PrologueShape.isValidArm64 aesGcmDitRound_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `aesGcmDitRound` (`ProofLib.V4.CallConv`). -/
def aesGcmDitRound_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `aesGcmDitRound` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
def aesGcmDitRound_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (aesGcmDitRound_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

def aesGcmDitRound_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.load .w128 1,
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w128 0,
        Op.isaRaw 0 [3, 0],
        Op.isaRaw 2 [0],
        Op.isaRaw 4 [0, 2],
        Op.isaRaw 5 [0, 1, 3],
        Op.store .w128 8 2,
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [9, 0],
        Op.store .w128 0 2,
      ],
      term := Term.ret [] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
def aesGcmDitRound_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable aesGcmDitRound_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((aesGcmDitRound_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable aesGcmDitRound_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
def aesGcmDitRound_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := aesGcmDitRound_l0.entry,
  blocks := aesGcmDitRound_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `aesGcmDitRound`. -/
def aesGcmDitRound_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `aesGcmDitRound`. -/
def aesGcmDitRound_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced aesGcmDitRound_callConvs aesGcmDitRound_hints aesGcmDitRound_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `aesGcmDitRound_l1`. -/
theorem aesGcmDitRound_l1_wf :
    aesGcmDitRound_l1.wf arm64RawTable aesGcmDitRound_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `aes_gcm_dit_round` under `LeakModel .traced`. -/
theorem aesGcmDitRound_cert1_structural_ok :
    checkL0L1 aesGcmDitRound_structuralCheck aesGcmDitRound_l0 aesGcmDitRound_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `aes_gcm_dit_round` (plugs into `l0ToL1_sound_of_blocks_*`). -/
theorem aesGcmDitRound_cert1_blocks_ok :
    L0L1BlocksOk aesGcmDitRound_structuralCheck aesGcmDitRound_l0 aesGcmDitRound_l1 :=
  l0L1BlocksOk_of_check aesGcmDitRound_structuralCheck aesGcmDitRound_l0 aesGcmDitRound_l1 aesGcmDitRound_cert1_structural_ok

/-! ### aesGcmDitRound_cert2 -/
def aesGcmDitRound_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.load .w128 1,
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [3, 0],
        Op.load .w128 0,
        Op.isaRaw 0 [3, 0],
        Op.isaRaw 2 [0],
        Op.isaRaw 4 [0, 2],
        Op.isaRaw 5 [0, 1, 3],
        Op.store .w128 8 2,
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [9, 0],
        Op.store .w128 0 2,
      ],
      term := Term.ret [] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
def aesGcmDitRound_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
def aesGcmDitRound_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `aesGcmDitRound` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #0 `arg0` (.immut q, len=symbolic, publicBase=true)
  - origin #1 `arg1` (.mut, len=symbolic, publicBase=true)
Memory accesses (4):
  - b0.s0 load .w128 via v0 -> arg0 (16B)
  - b0.s3 load .w128 via v4 -> arg0 + 16 (16B)
  - b0.s8 store .w128 via v1 -> arg1 (16B)
  - b0.s11 store .w128 via v11 -> arg1 + 16 (16B)
-/
def aesGcmDitRound_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.immut .discarded, none, true),
  (1, "arg1", Kind.mut, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `aesGcmDitRound_l2`. -/
theorem aesGcmDitRound_l2_wf :
    aesGcmDitRound_l2.wf arm64RawTable aesGcmDitRound_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
def aesGcmDitRound_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers aesGcmDitRound_l2 aesGcmDitRound_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
theorem aesGcmDitRound_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    aesGcmDitRound_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .traced ctx hPers aesGcmDitRound_l1

/-! ### Full `arm64RawTable` Consistency for Composed `L2` Raising -/

def arm64RawTableEntries : List RawTableEntry := [
  { id := Arm64RawId.aese.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },
  { id := Arm64RawId.aesd.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },
  { id := Arm64RawId.aesmc.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },
  { id := Arm64RawId.aesimc.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },
  { id := Arm64RawId.pmull64.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },
  { id := Arm64RawId.sha256h.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },
  { id := Arm64RawId.simdCnt16B.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },
  { id := Arm64RawId.fdivF64.toRawId, eff := .pureDet, timing := .varTime, retTys := [.v128] },
  { id := Arm64RawId.fsqrtF64.toRawId, eff := .pureDet, timing := .varTime, retTys := [.v128] },
  { id := Arm64RawId.smulh.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.int .w64] },
  { id := Arm64RawId.umulh.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.int .w64] },
  { id := Arm64RawId.simdSqadd16B.toRawId, eff := .pureDet, timing := .leakInputs, retTys := [.v128] }
]

theorem arm64RawTableEntries_consistent :
    RawTableConsistent arm64V4Arch (rawTableLookup arm64RawTableEntries) := by
  intro id entry hLookup
  rw [arm64V4Arch_rawTable]
  match id with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simpa [rawTableLookup, arm64RawTableEntries, arm64RawTable, Arm64RawId.toRawId,
      Arm64RawId.ofRawId?] using hLookup
  | n + 12 =>
    simp [rawTableLookup, arm64RawTableEntries, Arm64RawId.toRawId] at hLookup

def arm64L2Hints (lm : LeakModel) : L2Hints :=
  L2Hints.canonical lm [] arm64RawTableEntries

def fnOpCount (fn : V4Fn) : Nat :=
  fn.blocks.foldl (fun acc b => acc + b.ops.length) 0

/-! ### Composed `L2` Raising Refinement (`ProofLib.V4.L2.raiseFn_refines`) -/

theorem boundCalc_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .erased ctx hPers
      (raiseFn .erased boundCalc_l1 (arm64L2Hints .erased)) boundCalc_l1 :=
  raiseFn_refines arm64V4Arch .erased ctx hPers boundCalc_l1 (arm64L2Hints .erased)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem windowSlide_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .traced ctx hPers
      (raiseFn .traced windowSlide_l1 (arm64L2Hints .traced)) windowSlide_l1 :=
  raiseFn_refines arm64V4Arch .traced ctx hPers windowSlide_l1 (arm64L2Hints .traced)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem windowSlide_l2_raise_wf :
    (raiseFn .traced windowSlide_l1 (arm64L2Hints .traced)).wf arm64RawTable windowSlide_callConvs.sigOf = true := by
  decide

theorem windowSlide_l2_raise_shrinks :
    fnOpCount (raiseFn .traced windowSlide_l1 (arm64L2Hints .traced)) < fnOpCount windowSlide_l1 := by
  decide

theorem tableZero_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .erased ctx hPers
      (raiseFn .erased tableZero_l1 (arm64L2Hints .erased)) tableZero_l1 :=
  raiseFn_refines arm64V4Arch .erased ctx hPers tableZero_l1 (arm64L2Hints .erased)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem streamEncode_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .erased ctx hPers
      (raiseFn .erased streamEncode_l1 (arm64L2Hints .erased)) streamEncode_l1 :=
  raiseFn_refines arm64V4Arch .erased ctx hPers streamEncode_l1 (arm64L2Hints .erased)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem frameResume_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .traced ctx hPers
      (raiseFn .traced frameResume_l1 (arm64L2Hints .traced)) frameResume_l1 :=
  raiseFn_refines arm64V4Arch .traced ctx hPers frameResume_l1 (arm64L2Hints .traced)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem encodedPtrDecode_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .traced ctx hPers
      (raiseFn .traced encodedPtrDecode_l1 (arm64L2Hints .traced)) encodedPtrDecode_l1 :=
  raiseFn_refines arm64V4Arch .traced ctx hPers encodedPtrDecode_l1 (arm64L2Hints .traced)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem encodedPtrDecode_l2_raise_shrinks :
    fnOpCount (raiseFn .traced encodedPtrDecode_l1 (arm64L2Hints .traced)) < fnOpCount encodedPtrDecode_l1 := by
  decide

theorem fieldSqrKernel_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .traced ctx hPers
      (raiseFn .traced fieldSqrKernel_l1 (arm64L2Hints .traced)) fieldSqrKernel_l1 :=
  raiseFn_refines arm64V4Arch .traced ctx hPers fieldSqrKernel_l1 (arm64L2Hints .traced)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem fieldSqrKernel_l2_raise_wf :
    (raiseFn .traced fieldSqrKernel_l1 (arm64L2Hints .traced)).wf arm64RawTable fieldSqrKernel_callConvs.sigOf = true := by
  decide

theorem errnoSwitch_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .erased ctx hPers
      (raiseFn .erased errnoSwitch_l1 (arm64L2Hints .erased)) errnoSwitch_l1 :=
  raiseFn_refines arm64V4Arch .erased ctx hPers errnoSwitch_l1 (arm64L2Hints .erased)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem aesGcmDitRound_l2_raise_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .traced ctx hPers
      (raiseFn .traced aesGcmDitRound_l1 (arm64L2Hints .traced)) aesGcmDitRound_l1 :=
  raiseFn_refines arm64V4Arch .traced ctx hPers aesGcmDitRound_l1 (arm64L2Hints .traced)
    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent

theorem aesGcmDitRound_l2_raise_wf :
    (raiseFn .traced aesGcmDitRound_l1 (arm64L2Hints .traced)).wf arm64RawTable aesGcmDitRound_callConvs.sigOf = true := by
  decide

/-! ### `LeakModel.traced` CT Invariants & `FEAT_DIT` Island Checks -/

theorem traced_storeCoalesce_noop_real_atoms :
    runL2Pass .traced (arm64L2Hints .traced) .storeCoalesce fieldSqrKernel_l1 = fieldSqrKernel_l1 ∧
    runL2Pass .traced (arm64L2Hints .traced) .storeCoalesce aesGcmDitRound_l1 = aesGcmDitRound_l1 :=
  ⟨runL2Pass_traced_storeCoalesce _ _, runL2Pass_traced_storeCoalesce _ _⟩

theorem traced_rodata_noop_real_atoms :
    runL2Pass .traced (arm64L2Hints .traced) .rodataConstFold encodedPtrDecode_l1 = encodedPtrDecode_l1 ∧
    runL2Pass .traced (arm64L2Hints .traced) .rodataConstFold frameResume_l1 = frameResume_l1 :=
  ⟨runL2Pass_traced_rodata _ _, runL2Pass_traced_rodata _ _⟩

theorem ditSafe_crypto_islands_ctTrace_clean
    {cfg : Arm64CallCfg} {insn : Arm64.Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    {s s' : Arm64.State} {effs : List (AsmCore.Effect Arm64.RegWidth)}
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hStep : arm64RawStep cfg insn s s' effs)
    (hId : r = Arm64RawId.umulh.toRawId ∨ r = Arm64RawId.aese.toRawId ∨
           r = Arm64RawId.aesmc.toRawId ∨ r = Arm64RawId.pmull64.toRawId ∨
           r = Arm64RawId.sha256h.toRawId) :
    AsmCore.ctTrace? effs = some effs := by
  apply arm64IslandSpec_ditSafe_ctTrace? hCls hStep
  rcases hId with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem traced_arch_dit_and_failClosed_varTime :
    arm64V4Arch.ditInv .traced = AtomSep.ditOwn .discarded true ∧
    arm64V4Arch.emitLeak .traced (.rawVarTime Arm64RawId.fdivF64.toRawId) = AtomSep.pure False ∧
    arm64V4Arch.emitLeak .traced (.rawVarTime Arm64RawId.fsqrtF64.toRawId) = AtomSep.pure False :=
  ⟨arm64V4Arch_ditInv_traced, arm64V4Arch_emitLeak_traced_rawVarTime _,
   arm64V4Arch_emitLeak_traced_rawVarTime _⟩

end ProofLib.Arm64.Testing.V4.RealAtomV4Tests
