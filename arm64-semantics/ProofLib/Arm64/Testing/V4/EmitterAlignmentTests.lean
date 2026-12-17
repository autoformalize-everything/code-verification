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
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Arm64.V4

/-!
# End-to-End `vdec-arm64` Emitter Alignment Tests (`ProofLib.Arm64.Testing.V4.EmitterAlignmentTests`)

- **Layer / Role**: Untrusted end-to-end emitter-alignment test suite (`Role::Proof`, `0` TCB).
- **Provenance**: Every `*_l0`, `*_prologue`, `*_callConvs`, `*_l1`, `*_l2`, `*_structuralCheck`,
  `*_originHints`, sharded `*_cert1_shard*`, and `*_L1ToL2Refines` declaration below is emitted
  verbatim by `tools/vdec/vdec-arm64` (`emit_arm64_v4_certs`) and drift-checked by
  `tools/vdec/vdec-arm64/tests/v4_emitter_alignment.rs`.
- **Coverage**:
  1. ALU & bitfields (`add`, `eor`, `ror`, `ubfx`, `movk`, `rev32`, `clz`, `rbit`) against
     `arm64DefaultCallConvTable`.
  2. Exploded flags + `SBCS` + branchless `CSEL` under both `LeakModel.erased` and `.traced`.
  3. Loads/stores with legible `ProofLib.V4.Shallow` `OriginMem` hints (`.mut` vs `.immut`).
  4. Multi-SP-adjust prologue (`PrologueShape.isValidArm64`) + LL/SC `Op.storeExcl` loop +
     2-shard balanced `ListForall2.append_zipIdx` Cert 1 composition.
  5. `FEAT_DIT` pure `Arm64Raw` islands (`.ditSafe`, `.leakInputs`, `.varTime`).
  6. `SVC #0` syscall (`arm64SyscallContract`) + `MRS TPIDR_EL0` (`tlsBase`) + `UDF` trap.
  7. 4-block diamond CFG with 3-shard recursive balanced `ListForall2.append_zipIdx` composition.
  8. `CASAL` atomic compare-and-swap (`ordSucc := .acqRel`, `ordFail := .acquire`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.EmitterAlignment

open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.Shallow
open ProofLib.Arm64.V4

/-! ## Emitted Section: `aluBitfield_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def aluBitfield_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def aluBitfield_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0x8b010002#32, 0xca010042#32, 0x9ac12c42#32, 0xd3443c43#32, 0xf2a24683#32, 0xdac00863#32, 0xdac01060#32, 0xdac00000#32, 0x8b030000#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64, 0x1c#64, 0x20#64, 0x24#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def aluBitfield_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem aluBitfield_prologue_valid :
    PrologueShape.isValidArm64 aluBitfield_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `aluBitfield` (`ProofLib.V4.CallConv`). -/
@[expose] public def aluBitfield_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `aluBitfield` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def aluBitfield_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (aluBitfield_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def aluBitfield_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .xor .w64) [0, 1],
        Op.pure (.bin .ror .w64) [0, 2],
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .lshr .w64) [1, 0],
        Op.pure (.const .w64 (4095#64)) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.const .w64 (4660#64)) [],
        Op.pure (.insertBits .w64 16 16) [1, 0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.un .bswap .w32) [0],
        Op.pure (.const .w64 (32#64)) [],
        Op.pure (.bin .lshr .w64) [3, 0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.un .bswap .w32) [0],
        Op.pure (.zext .w32 .w64) [4],
        Op.pure (.zext .w32 .w64) [1],
        Op.pure (.insertBits .w64 32 32) [1, 0],
        Op.pure (.un .clz .w64) [0],
        Op.pure (.un .rbit .w64) [0],
        Op.pure (.bin .add .w64) [0, 2],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def aluBitfield_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable aluBitfield_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((aluBitfield_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable aluBitfield_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def aluBitfield_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := aluBitfield_l0.entry,
  blocks := aluBitfield_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `aluBitfield`. -/
@[expose] public def aluBitfield_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `aluBitfield`. -/
@[expose] public def aluBitfield_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased aluBitfield_callConvs aluBitfield_hints aluBitfield_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `aluBitfield_l1`. -/
public theorem aluBitfield_l1_wf :
    aluBitfield_l1.wf arm64RawTable aluBitfield_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `alu_bitfield` under `LeakModel .erased`. -/
public theorem aluBitfield_cert1_structural_ok :
    checkL0L1 aluBitfield_structuralCheck aluBitfield_l0 aluBitfield_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `alu_bitfield` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem aluBitfield_cert1_blocks_ok :
    L0L1BlocksOk aluBitfield_structuralCheck aluBitfield_l0 aluBitfield_l1 :=
  l0L1BlocksOk_of_check aluBitfield_structuralCheck aluBitfield_l0 aluBitfield_l1 aluBitfield_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `alu_bitfield` under `LeakModel .erased`. -/
public theorem aluBitfield_cert1_arm64_ok :
    checkL0L1 aluBitfield_arm64Check aluBitfield_l0_instrs aluBitfield_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `alu_bitfield` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
public theorem aluBitfield_cert1_arm64_blocks_ok :
    L0L1BlocksOk aluBitfield_arm64Check aluBitfield_l0_instrs aluBitfield_l1 :=
  l0L1BlocksOk_of_check aluBitfield_arm64Check aluBitfield_l0_instrs aluBitfield_l1 aluBitfield_cert1_arm64_ok

/-! ## Emitted Section: `aluBitfield_cert2` -/

@[expose] public def aluBitfield_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.bin .xor .w64) [0, 1],
        Op.pure (.bin .ror .w64) [0, 2],
        Op.pure (.const .w64 (4#64)) [],
        Op.pure (.bin .lshr .w64) [1, 0],
        Op.pure (.const .w64 (4095#64)) [],
        Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.const .w64 (4660#64)) [],
        Op.pure (.insertBits .w64 16 16) [1, 0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.un .bswap .w32) [0],
        Op.pure (.const .w64 (32#64)) [],
        Op.pure (.bin .lshr .w64) [3, 0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.un .bswap .w32) [0],
        Op.pure (.zext .w32 .w64) [4],
        Op.pure (.zext .w32 .w64) [1],
        Op.pure (.insertBits .w64 32 32) [1, 0],
        Op.pure (.un .clz .w64) [0],
        Op.pure (.un .rbit .w64) [0],
        Op.pure (.bin .add .w64) [0, 2],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def aluBitfield_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def aluBitfield_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `aluBitfield` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def aluBitfield_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `aluBitfield_l2`. -/
public theorem aluBitfield_l2_wf :
    aluBitfield_l2.wf arm64RawTable aluBitfield_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def aluBitfield_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers aluBitfield_l2 aluBitfield_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem aluBitfield_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    aluBitfield_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .erased ctx hPers aluBitfield_l1

/-! ## Emitted Section: `sbcsCselErased_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def sbcsCselErased_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def sbcsCselErased_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xeb010002#32, 0xfa010040#32, 0x9a81b000#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def sbcsCselErased_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem sbcsCselErased_prologue_valid :
    PrologueShape.isValidArm64 sbcsCselErased_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `sbcsCselErased` (`ProofLib.V4.CallConv`). -/
@[expose] public def sbcsCselErased_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `sbcsCselErased` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def sbcsCselErased_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (sbcsCselErased_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def sbcsCselErased_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolNot [1],
        Op.pure (.sbb .w64) [6, 7, 0],
        Op.pure (.sbbBorrow .w64) [7, 8, 1],
        Op.pure .boolNot [0],
        Op.pure (.sbbOvf .w64) [9, 10, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [4, 0],
        Op.pure (.cmp .eq .w64) [5, 1],
        Op.pure .boolXor [1, 3],
        Op.pure (.select (.int .w64)) [0, 7, 15],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def sbcsCselErased_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable sbcsCselErased_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((sbcsCselErased_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable sbcsCselErased_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def sbcsCselErased_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := sbcsCselErased_l0.entry,
  blocks := sbcsCselErased_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `sbcsCselErased`. -/
@[expose] public def sbcsCselErased_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `sbcsCselErased`. -/
@[expose] public def sbcsCselErased_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased sbcsCselErased_callConvs sbcsCselErased_hints sbcsCselErased_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `sbcsCselErased_l1`. -/
public theorem sbcsCselErased_l1_wf :
    sbcsCselErased_l1.wf arm64RawTable sbcsCselErased_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `sbcsCselErased` under `LeakModel .erased`. -/
public theorem sbcsCselErased_cert1_structural_ok :
    checkL0L1 sbcsCselErased_structuralCheck sbcsCselErased_l0 sbcsCselErased_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `sbcsCselErased` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem sbcsCselErased_cert1_blocks_ok :
    L0L1BlocksOk sbcsCselErased_structuralCheck sbcsCselErased_l0 sbcsCselErased_l1 :=
  l0L1BlocksOk_of_check sbcsCselErased_structuralCheck sbcsCselErased_l0 sbcsCselErased_l1 sbcsCselErased_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `sbcsCselErased` under `LeakModel .erased`. -/
public theorem sbcsCselErased_cert1_arm64_ok :
    checkL0L1 sbcsCselErased_arm64Check sbcsCselErased_l0_instrs sbcsCselErased_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `sbcsCselErased` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
public theorem sbcsCselErased_cert1_arm64_blocks_ok :
    L0L1BlocksOk sbcsCselErased_arm64Check sbcsCselErased_l0_instrs sbcsCselErased_l1 :=
  l0L1BlocksOk_of_check sbcsCselErased_arm64Check sbcsCselErased_l0_instrs sbcsCselErased_l1 sbcsCselErased_cert1_arm64_ok

/-! ## Emitted Section: `sbcsCselErased_cert2` -/

@[expose] public def sbcsCselErased_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.cmp .ult .w64) [2, 1],
        Op.pure (.sbb .w64) [1, 2, 0],
        Op.pure (.sbbOvf .w64) [2, 3, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [2, 0],
        Op.pure .boolXor [0, 2],
        Op.pure (.select (.int .w64)) [0, 4, 7],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def sbcsCselErased_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def sbcsCselErased_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 1), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 8)]

/-- Legible `OriginMem` hints for `sbcsCselErased` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def sbcsCselErased_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `sbcsCselErased_l2`. -/
public theorem sbcsCselErased_l2_wf :
    sbcsCselErased_l2.wf arm64RawTable sbcsCselErased_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def sbcsCselErased_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers sbcsCselErased_l2 sbcsCselErased_l1

/-! ## Emitted Section: `sbcsCselTraced_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def sbcsCselTraced_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def sbcsCselTraced_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xeb010002#32, 0xfa010040#32, 0x9a81b000#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def sbcsCselTraced_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem sbcsCselTraced_prologue_valid :
    PrologueShape.isValidArm64 sbcsCselTraced_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `sbcsCselTraced` (`ProofLib.V4.CallConv`). -/
@[expose] public def sbcsCselTraced_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `sbcsCselTraced` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def sbcsCselTraced_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (sbcsCselTraced_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def sbcsCselTraced_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolNot [1],
        Op.pure (.sbb .w64) [6, 7, 0],
        Op.pure (.sbbBorrow .w64) [7, 8, 1],
        Op.pure .boolNot [0],
        Op.pure (.sbbOvf .w64) [9, 10, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [4, 0],
        Op.pure (.cmp .eq .w64) [5, 1],
        Op.pure .boolXor [1, 3],
        Op.pure (.select (.int .w64)) [0, 7, 15],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def sbcsCselTraced_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable sbcsCselTraced_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((sbcsCselTraced_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable sbcsCselTraced_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def sbcsCselTraced_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := sbcsCselTraced_l0.entry,
  blocks := sbcsCselTraced_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `sbcsCselTraced`. -/
@[expose] public def sbcsCselTraced_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `sbcsCselTraced`. -/
@[expose] public def sbcsCselTraced_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced sbcsCselTraced_callConvs sbcsCselTraced_hints sbcsCselTraced_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `sbcsCselTraced_l1`. -/
public theorem sbcsCselTraced_l1_wf :
    sbcsCselTraced_l1.wf arm64RawTable sbcsCselTraced_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `sbcsCselTraced` under `LeakModel .traced`. -/
public theorem sbcsCselTraced_cert1_structural_ok :
    checkL0L1 sbcsCselTraced_structuralCheck sbcsCselTraced_l0 sbcsCselTraced_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `sbcsCselTraced` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem sbcsCselTraced_cert1_blocks_ok :
    L0L1BlocksOk sbcsCselTraced_structuralCheck sbcsCselTraced_l0 sbcsCselTraced_l1 :=
  l0L1BlocksOk_of_check sbcsCselTraced_structuralCheck sbcsCselTraced_l0 sbcsCselTraced_l1 sbcsCselTraced_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `sbcsCselTraced` under `LeakModel .traced`. -/
public theorem sbcsCselTraced_cert1_arm64_ok :
    checkL0L1 sbcsCselTraced_arm64Check sbcsCselTraced_l0_instrs sbcsCselTraced_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `sbcsCselTraced` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
public theorem sbcsCselTraced_cert1_arm64_blocks_ok :
    L0L1BlocksOk sbcsCselTraced_arm64Check sbcsCselTraced_l0_instrs sbcsCselTraced_l1 :=
  l0L1BlocksOk_of_check sbcsCselTraced_arm64Check sbcsCselTraced_l0_instrs sbcsCselTraced_l1 sbcsCselTraced_cert1_arm64_ok

/-! ## Emitted Section: `sbcsCselTraced_cert2` -/

@[expose] public def sbcsCselTraced_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.cmp .ult .w64) [2, 1],
        Op.pure (.sbb .w64) [1, 2, 0],
        Op.pure (.sbbOvf .w64) [2, 3, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [2, 0],
        Op.pure .boolXor [0, 2],
        Op.pure (.select (.int .w64)) [0, 4, 7],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def sbcsCselTraced_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def sbcsCselTraced_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 1), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 8)]

/-- Legible `OriginMem` hints for `sbcsCselTraced` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def sbcsCselTraced_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `sbcsCselTraced_l2`. -/
public theorem sbcsCselTraced_l2_wf :
    sbcsCselTraced_l2.wf arm64RawTable sbcsCselTraced_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def sbcsCselTraced_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers sbcsCselTraced_l2 sbcsCselTraced_l1

/-! ## Emitted Section: `loadStoreOrigins_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def loadStoreOrigins_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def loadStoreOrigins_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xf9400402#32, 0xf9400023#32, 0x8b030042#32, 0xf9000402#32, 0xaa0203e0#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def loadStoreOrigins_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem loadStoreOrigins_prologue_valid :
    PrologueShape.isValidArm64 loadStoreOrigins_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `loadStoreOrigins` (`ProofLib.V4.CallConv`). -/
@[expose] public def loadStoreOrigins_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `loadStoreOrigins` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def loadStoreOrigins_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (loadStoreOrigins_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def loadStoreOrigins_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [2, 0],
        Op.load .w64 0,
        Op.load .w64 3,
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [7, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def loadStoreOrigins_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable loadStoreOrigins_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((loadStoreOrigins_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable loadStoreOrigins_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def loadStoreOrigins_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := loadStoreOrigins_l0.entry,
  blocks := loadStoreOrigins_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `loadStoreOrigins`. -/
@[expose] public def loadStoreOrigins_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `loadStoreOrigins`. -/
@[expose] public def loadStoreOrigins_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced loadStoreOrigins_callConvs loadStoreOrigins_hints loadStoreOrigins_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `loadStoreOrigins_l1`. -/
public theorem loadStoreOrigins_l1_wf :
    loadStoreOrigins_l1.wf arm64RawTable loadStoreOrigins_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `load_store_origins` under `LeakModel .traced`. -/
public theorem loadStoreOrigins_cert1_structural_ok :
    checkL0L1 loadStoreOrigins_structuralCheck loadStoreOrigins_l0 loadStoreOrigins_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `load_store_origins` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem loadStoreOrigins_cert1_blocks_ok :
    L0L1BlocksOk loadStoreOrigins_structuralCheck loadStoreOrigins_l0 loadStoreOrigins_l1 :=
  l0L1BlocksOk_of_check loadStoreOrigins_structuralCheck loadStoreOrigins_l0 loadStoreOrigins_l1 loadStoreOrigins_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `load_store_origins` under `LeakModel .traced`. -/
public theorem loadStoreOrigins_cert1_arm64_ok :
    checkL0L1 loadStoreOrigins_arm64Check loadStoreOrigins_l0_instrs loadStoreOrigins_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `load_store_origins` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
public theorem loadStoreOrigins_cert1_arm64_blocks_ok :
    L0L1BlocksOk loadStoreOrigins_arm64Check loadStoreOrigins_l0_instrs loadStoreOrigins_l1 :=
  l0L1BlocksOk_of_check loadStoreOrigins_arm64Check loadStoreOrigins_l0_instrs loadStoreOrigins_l1 loadStoreOrigins_cert1_arm64_ok

/-! ## Emitted Section: `loadStoreOrigins_cert2` -/

@[expose] public def loadStoreOrigins_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [2, 0],
        Op.load .w64 0,
        Op.load .w64 3,
        Op.pure (.bin .add .w64) [1, 0],
        Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .add .w64) [7, 0],
        Op.store .w64 0 2,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def loadStoreOrigins_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def loadStoreOrigins_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `loadStoreOrigins` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #0 `dst_buf` (.mut, len=symbolic, publicBase=true)
  - origin #1 `src_buf` (.immut q, len=symbolic, publicBase=true)
Memory accesses (3):
  - b0.s2 load .w64 via v3 -> dst_buf + 8 (8B)
  - b0.s3 load .w64 via v1 -> src_buf (8B)
  - b0.s7 store .w64 via v8 -> dst_buf + 8 (8B)
-/
@[expose] public def loadStoreOrigins_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "dst_buf", Kind.mut, none, true),
  (1, "src_buf", Kind.immut .discarded, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `loadStoreOrigins_l2`. -/
public theorem loadStoreOrigins_l2_wf :
    loadStoreOrigins_l2.wf arm64RawTable loadStoreOrigins_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def loadStoreOrigins_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers loadStoreOrigins_l2 loadStoreOrigins_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem loadStoreOrigins_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    loadStoreOrigins_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .traced ctx hPers loadStoreOrigins_l1

/-! ## Emitted Section: `multiSpLlsc_meta` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def multiSpLlsc_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def multiSpLlsc_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xa9bf7bfd#32, 0xa9bf53f3#32, 0xd10083ff#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64] },
    { addr := 0xc#64,
      insns := [0xc85f7c02#32, 0x91000442#32, 0xc8037c02#32, 0x35ffffa3#32],
      staticPcs := [0xc#64, 0x10#64, 0x14#64, 0x18#64] },
    { addr := 0x1c#64,
      insns := [0x910083ff#32, 0xa8c153f3#32, 0xa8c17bfd#32, 0xaa0203e0#32, 0xd65f03c0#32],
      staticPcs := [0x1c#64, 0x20#64, 0x24#64, 0x28#64, 0x2c#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def multiSpLlsc_prologue : PrologueShape := {
  spAdjusts := [{ insnOffset := 0, delta := (-16) }, { insnOffset := 1, delta := (-16) }, { insnOffset := 2, delta := (-32) }],
  totalFrameBytes := 64
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem multiSpLlsc_prologue_valid :
    PrologueShape.isValidArm64 multiSpLlsc_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `multiSpLlsc` (`ProofLib.V4.CallConv`). -/
@[expose] public def multiSpLlsc_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `multiSpLlsc` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def multiSpLlsc_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (multiSpLlsc_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def multiSpLlsc_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 32, align := 16 }],
  blocks := [
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.br 1 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.loadAtm .w64 .relaxed 0,
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.storeExcl .w64 .relaxed 3 0,
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.select (.int .w32)) [2, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 1 [11] 2 [8] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def multiSpLlsc_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable multiSpLlsc_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((multiSpLlsc_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable multiSpLlsc_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def multiSpLlsc_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := multiSpLlsc_l0.entry,
  blocks := multiSpLlsc_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `multiSpLlsc`. -/
@[expose] public def multiSpLlsc_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x2]
    | _ => [],
  blkSpOff := fun bid =>
    match bid with
    | 0 => (0)
    | 1 => (-64)
    | 2 => (-64)
    | _ => 0,
  blkSaved := fun bid =>
    match bid with
    | 0 => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 1 => [(Arm64Loc.x19, .spilled (-32) .w64), (Arm64Loc.x20, .spilled (-24) .w64), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | 2 => [(Arm64Loc.x19, .spilled (-32) .w64), (Arm64Loc.x20, .spilled (-24) .w64), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]
    | _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun bid =>
    match bid with
    | 0 => .inReg
    | 1 => .spilled (-8) .w64
    | 2 => .spilled (-8) .w64
    | _ => .inReg,
  blkSpills := fun _ => [{ slot := 0, offsetFromEntrySp := (-64), size := 32 }]
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `multiSpLlsc`. -/
@[expose] public def multiSpLlsc_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased multiSpLlsc_callConvs multiSpLlsc_hints multiSpLlsc_l0_instrs

/-! ## Emitted Section: `multiSpLlsc_shard0` -/

public theorem multiSpLlsc_cert1_shard0_ok :
    checkL0L1Slice multiSpLlsc_structuralCheck multiSpLlsc_l0 multiSpLlsc_l1 0 2 = true := by
  decide

public theorem multiSpLlsc_cert1_shard0 :
    ListForall2
      (fun p blk => multiSpLlsc_structuralCheck.checkBlock multiSpLlsc_l0 multiSpLlsc_l1 p.2 p.1 blk = true)
      (((multiSpLlsc_l0.blocks.drop 0).take 2).zipIdx 0)
      ((multiSpLlsc_l1.blocks.drop 0).take 2) :=
  l0L1Slice_ok multiSpLlsc_structuralCheck multiSpLlsc_l0 multiSpLlsc_l1 0 2 multiSpLlsc_cert1_shard0_ok

/-! ## Emitted Section: `multiSpLlsc_shard1` -/

public theorem multiSpLlsc_cert1_shard1_ok :
    checkL0L1Slice multiSpLlsc_structuralCheck multiSpLlsc_l0 multiSpLlsc_l1 2 1 = true := by
  decide

public theorem multiSpLlsc_cert1_shard1 :
    ListForall2
      (fun p blk => multiSpLlsc_structuralCheck.checkBlock multiSpLlsc_l0 multiSpLlsc_l1 p.2 p.1 blk = true)
      (((multiSpLlsc_l0.blocks.drop 2).take 1).zipIdx 2)
      ((multiSpLlsc_l1.blocks.drop 2).take 1) :=
  l0L1Slice_ok multiSpLlsc_structuralCheck multiSpLlsc_l0 multiSpLlsc_l1 2 1 multiSpLlsc_cert1_shard1_ok

/-! ## Emitted Section: `multiSpLlsc_top` -/

/-- Balanced `ListForall2.append_zipIdx` shard composition for `multi_sp_llsc`. -/
public theorem multiSpLlsc_cert1_shards_ok :
    L0L1BlocksOk multiSpLlsc_structuralCheck multiSpLlsc_l0 multiSpLlsc_l1 :=
  (ListForall2.append_zipIdx 2 multiSpLlsc_cert1_shard0 multiSpLlsc_cert1_shard1)

/-- Static well-formedness check (`V4Fn.wf`) for `multiSpLlsc_l1`. -/
public theorem multiSpLlsc_l1_wf :
    multiSpLlsc_l1.wf arm64RawTable multiSpLlsc_callConvs.sigOf = true := by
  decide

/-! ## Emitted Section: `multiSpLlsc_cert2` -/

@[expose] public def multiSpLlsc_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 32, align := 16 }],
  blocks := [
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.br 1 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.loadAtm .w64 .relaxed 0,
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
        Op.storeExcl .w64 .relaxed 3 0,
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.select (.int .w32)) [2, 1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .ne .w32) [1, 0],
      ],
      term := Term.condBr 0 1 [11] 2 [8] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def multiSpLlsc_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def multiSpLlsc_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `multiSpLlsc` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #0 `counter_ptr` (.mut, len=symbolic, publicBase=true)
  - origin #1 `stack_0` (.immut q, len=32B, publicBase=true)
Memory accesses (2):
  - b1.s0 load .w64 via v1 -> counter_ptr (8B)
  - b1.s3 store .w64 via v1 -> counter_ptr (8B)
-/
@[expose] public def multiSpLlsc_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "counter_ptr", Kind.mut, none, true),
  (1, "stack_0", Kind.immut .discarded, some 32, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `multiSpLlsc_l2`. -/
public theorem multiSpLlsc_l2_wf :
    multiSpLlsc_l2.wf arm64RawTable multiSpLlsc_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def multiSpLlsc_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers multiSpLlsc_l2 multiSpLlsc_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem multiSpLlsc_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    multiSpLlsc_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .erased ctx hPers multiSpLlsc_l1

/-! ## Emitted Section: `ditSafeIslands_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def ditSafeIslands_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def ditSafeIslands_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0x4e284820#32, 0x4e286800#32, 0x0ee1e000#32, 0x4e205800#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def ditSafeIslands_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem ditSafeIslands_prologue_valid :
    PrologueShape.isValidArm64 ditSafeIslands_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `ditSafeIslands` (`ProofLib.V4.CallConv`). -/
@[expose] public def ditSafeIslands_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.v0, Arm64Loc.v1],
    retLocs := [Arm64Loc.v0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [.v128, .v128],
    retTys := [.v128],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `ditSafeIslands` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def ditSafeIslands_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (ditSafeIslands_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def ditSafeIslands_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [.v128, .v128],
      ops := [
        Op.isaRaw 0 [1, 0],
        Op.isaRaw 2 [0],
        Op.isaRaw 4 [0, 2],
        Op.isaRaw 6 [0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def ditSafeIslands_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable ditSafeIslands_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((ditSafeIslands_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable ditSafeIslands_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def ditSafeIslands_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := ditSafeIslands_l0.entry,
  blocks := ditSafeIslands_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `ditSafeIslands`. -/
@[expose] public def ditSafeIslands_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.v0, Arm64Loc.v1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `ditSafeIslands`. -/
@[expose] public def ditSafeIslands_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced ditSafeIslands_callConvs ditSafeIslands_hints ditSafeIslands_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `ditSafeIslands_l1`. -/
public theorem ditSafeIslands_l1_wf :
    ditSafeIslands_l1.wf arm64RawTable ditSafeIslands_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `dit_safe_islands` under `LeakModel .traced`. -/
public theorem ditSafeIslands_cert1_structural_ok :
    checkL0L1 ditSafeIslands_structuralCheck ditSafeIslands_l0 ditSafeIslands_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `dit_safe_islands` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem ditSafeIslands_cert1_blocks_ok :
    L0L1BlocksOk ditSafeIslands_structuralCheck ditSafeIslands_l0 ditSafeIslands_l1 :=
  l0L1BlocksOk_of_check ditSafeIslands_structuralCheck ditSafeIslands_l0 ditSafeIslands_l1 ditSafeIslands_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `dit_safe_islands` under `LeakModel .traced`. -/
public theorem ditSafeIslands_cert1_arm64_ok :
    checkL0L1 ditSafeIslands_arm64Check ditSafeIslands_l0_instrs ditSafeIslands_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `dit_safe_islands` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
public theorem ditSafeIslands_cert1_arm64_blocks_ok :
    L0L1BlocksOk ditSafeIslands_arm64Check ditSafeIslands_l0_instrs ditSafeIslands_l1 :=
  l0L1BlocksOk_of_check ditSafeIslands_arm64Check ditSafeIslands_l0_instrs ditSafeIslands_l1 ditSafeIslands_cert1_arm64_ok

/-! ## Emitted Section: `ditSafeIslands_cert2` -/

@[expose] public def ditSafeIslands_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [.v128, .v128],
      ops := [
        Op.isaRaw 0 [1, 0],
        Op.isaRaw 2 [0],
        Op.isaRaw 4 [0, 2],
        Op.isaRaw 6 [0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def ditSafeIslands_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def ditSafeIslands_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `ditSafeIslands` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def ditSafeIslands_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `ditSafeIslands_l2`. -/
public theorem ditSafeIslands_l2_wf :
    ditSafeIslands_l2.wf arm64RawTable ditSafeIslands_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def ditSafeIslands_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers ditSafeIslands_l2 ditSafeIslands_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem ditSafeIslands_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    ditSafeIslands_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .traced ctx hPers ditSafeIslands_l1

/-! ## Emitted Section: `rawMiscIslands_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def rawMiscIslands_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def rawMiscIslands_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0x4e210c00#32, 0x1e611800#32, 0x1e61c000#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def rawMiscIslands_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem rawMiscIslands_prologue_valid :
    PrologueShape.isValidArm64 rawMiscIslands_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `rawMiscIslands` (`ProofLib.V4.CallConv`). -/
@[expose] public def rawMiscIslands_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.v0, Arm64Loc.v1],
    retLocs := [Arm64Loc.v0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [.v128, .v128],
    retTys := [.v128],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `rawMiscIslands` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def rawMiscIslands_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (rawMiscIslands_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def rawMiscIslands_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [.v128, .v128],
      ops := [
        Op.isaRaw 11 [1, 0],
        Op.isaRaw 7 [0, 1],
        Op.isaRaw 8 [0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def rawMiscIslands_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable rawMiscIslands_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((rawMiscIslands_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable rawMiscIslands_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def rawMiscIslands_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := rawMiscIslands_l0.entry,
  blocks := rawMiscIslands_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `rawMiscIslands`. -/
@[expose] public def rawMiscIslands_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.v0, Arm64Loc.v1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `rawMiscIslands`. -/
@[expose] public def rawMiscIslands_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased rawMiscIslands_callConvs rawMiscIslands_hints rawMiscIslands_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `rawMiscIslands_l1`. -/
public theorem rawMiscIslands_l1_wf :
    rawMiscIslands_l1.wf arm64RawTable rawMiscIslands_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `raw_misc_islands` under `LeakModel .erased`. -/
public theorem rawMiscIslands_cert1_structural_ok :
    checkL0L1 rawMiscIslands_structuralCheck rawMiscIslands_l0 rawMiscIslands_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `raw_misc_islands` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem rawMiscIslands_cert1_blocks_ok :
    L0L1BlocksOk rawMiscIslands_structuralCheck rawMiscIslands_l0 rawMiscIslands_l1 :=
  l0L1BlocksOk_of_check rawMiscIslands_structuralCheck rawMiscIslands_l0 rawMiscIslands_l1 rawMiscIslands_cert1_structural_ok

/-! ## Emitted Section: `rawMiscIslands_cert2` -/

@[expose] public def rawMiscIslands_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [.v128, .v128],
      ops := [
        Op.isaRaw 11 [1, 0],
        Op.isaRaw 7 [0, 1],
        Op.isaRaw 8 [0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def rawMiscIslands_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def rawMiscIslands_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `rawMiscIslands` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def rawMiscIslands_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `rawMiscIslands_l2`. -/
public theorem rawMiscIslands_l2_wf :
    rawMiscIslands_l2.wf arm64RawTable rawMiscIslands_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def rawMiscIslands_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers rawMiscIslands_l2 rawMiscIslands_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem rawMiscIslands_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    rawMiscIslands_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .erased ctx hPers rawMiscIslands_l1

/-! ## Emitted Section: `svcTlsTrap_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def svcTlsTrap_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def svcTlsTrap_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xd53bd040#32, 0xd2800808#32, 0xd4000001#32, 0xb4000040#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64] },
    { addr := 0x10#64,
      insns := [0xd65f03c0#32],
      staticPcs := [0x10#64] },
    { addr := 0x14#64,
      insns := [0x00000001#32],
      staticPcs := [0x14#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def svcTlsTrap_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem svcTlsTrap_prologue_valid :
    PrologueShape.isValidArm64 svcTlsTrap_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `svcTlsTrap` (`ProofLib.V4.CallConv`). -/
@[expose] public def svcTlsTrap_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `svcTlsTrap` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def svcTlsTrap_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (svcTlsTrap_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def svcTlsTrap_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure .tlsBase [],
        Op.pure (.const .w64 (64#64)) [],
        Op.syscall 0 [1, 6, 5, 4, 3, 2],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 2 [] 1 [2] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
      ],
      term := Term.unreachable },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def svcTlsTrap_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable svcTlsTrap_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((svcTlsTrap_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable svcTlsTrap_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def svcTlsTrap_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := svcTlsTrap_l0.entry,
  blocks := svcTlsTrap_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `svcTlsTrap`. -/
@[expose] public def svcTlsTrap_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq []
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `svcTlsTrap`. -/
@[expose] public def svcTlsTrap_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased svcTlsTrap_callConvs svcTlsTrap_hints svcTlsTrap_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `svcTlsTrap_l1`. -/
public theorem svcTlsTrap_l1_wf :
    svcTlsTrap_l1.wf arm64RawTable svcTlsTrap_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `svc_tls_trap` under `LeakModel .erased`. -/
public theorem svcTlsTrap_cert1_structural_ok :
    checkL0L1 svcTlsTrap_structuralCheck svcTlsTrap_l0 svcTlsTrap_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `svc_tls_trap` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem svcTlsTrap_cert1_blocks_ok :
    L0L1BlocksOk svcTlsTrap_structuralCheck svcTlsTrap_l0 svcTlsTrap_l1 :=
  l0L1BlocksOk_of_check svcTlsTrap_structuralCheck svcTlsTrap_l0 svcTlsTrap_l1 svcTlsTrap_cert1_structural_ok

/-! ## Emitted Section: `svcTlsTrap_cert2` -/

@[expose] public def svcTlsTrap_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure .tlsBase [],
        Op.pure (.const .w64 (64#64)) [],
        Op.syscall 0 [1, 6, 5, 4, 3, 2],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 2 [] 1 [2] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
    { params := [],
      ops := [
      ],
      term := Term.unreachable },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def svcTlsTrap_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def svcTlsTrap_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `svcTlsTrap` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def svcTlsTrap_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `svcTlsTrap_l2`. -/
public theorem svcTlsTrap_l2_wf :
    svcTlsTrap_l2.wf arm64RawTable svcTlsTrap_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def svcTlsTrap_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers svcTlsTrap_l2 svcTlsTrap_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem svcTlsTrap_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    svcTlsTrap_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .erased ctx hPers svcTlsTrap_l1

/-! ## Emitted Section: `branchDiamond_meta` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def branchDiamond_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def branchDiamond_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xeb01001f#32, 0x5400006b#32],
      staticPcs := [0x0#64, 0x4#64] },
    { addr := 0x8#64,
      insns := [0x8b010000#32, 0x14000002#32],
      staticPcs := [0x8#64, 0xc#64] },
    { addr := 0x10#64,
      insns := [0xcb000020#32],
      staticPcs := [0x10#64] },
    { addr := 0x14#64,
      insns := [0x91000400#32, 0xd65f03c0#32],
      staticPcs := [0x14#64, 0x18#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def branchDiamond_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem branchDiamond_prologue_valid :
    PrologueShape.isValidArm64 branchDiamond_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `branchDiamond` (`ProofLib.V4.CallConv`). -/
@[expose] public def branchDiamond_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `branchDiamond` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def branchDiamond_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (branchDiamond_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def branchDiamond_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .uge .w64) [5, 4],
        Op.pure (.ovf .subS .w64) [6, 5],
        Op.pure .boolXor [3, 0],
      ],
      term := Term.condBr 0 2 [8, 7] 1 [8, 7] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [0, 1],
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def branchDiamond_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable branchDiamond_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((branchDiamond_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable branchDiamond_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def branchDiamond_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := branchDiamond_l0.entry,
  blocks := branchDiamond_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `branchDiamond`. -/
@[expose] public def branchDiamond_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | 3 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `branchDiamond`. -/
@[expose] public def branchDiamond_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced branchDiamond_callConvs branchDiamond_hints branchDiamond_l0_instrs

/-! ## Emitted Section: `branchDiamond_shard0` -/

public theorem branchDiamond_cert1_shard0_ok :
    checkL0L1Slice branchDiamond_structuralCheck branchDiamond_l0 branchDiamond_l1 0 1 = true := by
  decide

public theorem branchDiamond_cert1_shard0 :
    ListForall2
      (fun p blk => branchDiamond_structuralCheck.checkBlock branchDiamond_l0 branchDiamond_l1 p.2 p.1 blk = true)
      (((branchDiamond_l0.blocks.drop 0).take 1).zipIdx 0)
      ((branchDiamond_l1.blocks.drop 0).take 1) :=
  l0L1Slice_ok branchDiamond_structuralCheck branchDiamond_l0 branchDiamond_l1 0 1 branchDiamond_cert1_shard0_ok

public theorem branchDiamond_cert1_arm64_shard0_ok :
    checkL0L1Slice branchDiamond_arm64Check branchDiamond_l0_instrs branchDiamond_l1 0 1 = true := by
  decide

public theorem branchDiamond_cert1_arm64_shard0 :
    ListForall2
      (fun p blk => branchDiamond_arm64Check.checkBlock branchDiamond_l0_instrs branchDiamond_l1 p.2 p.1 blk = true)
      (((branchDiamond_l0_instrs.blocks.drop 0).take 1).zipIdx 0)
      ((branchDiamond_l1.blocks.drop 0).take 1) :=
  l0L1Slice_ok branchDiamond_arm64Check branchDiamond_l0_instrs branchDiamond_l1 0 1 branchDiamond_cert1_arm64_shard0_ok

/-! ## Emitted Section: `branchDiamond_shard1` -/

public theorem branchDiamond_cert1_shard1_ok :
    checkL0L1Slice branchDiamond_structuralCheck branchDiamond_l0 branchDiamond_l1 1 2 = true := by
  decide

public theorem branchDiamond_cert1_shard1 :
    ListForall2
      (fun p blk => branchDiamond_structuralCheck.checkBlock branchDiamond_l0 branchDiamond_l1 p.2 p.1 blk = true)
      (((branchDiamond_l0.blocks.drop 1).take 2).zipIdx 1)
      ((branchDiamond_l1.blocks.drop 1).take 2) :=
  l0L1Slice_ok branchDiamond_structuralCheck branchDiamond_l0 branchDiamond_l1 1 2 branchDiamond_cert1_shard1_ok

public theorem branchDiamond_cert1_arm64_shard1_ok :
    checkL0L1Slice branchDiamond_arm64Check branchDiamond_l0_instrs branchDiamond_l1 1 2 = true := by
  decide

public theorem branchDiamond_cert1_arm64_shard1 :
    ListForall2
      (fun p blk => branchDiamond_arm64Check.checkBlock branchDiamond_l0_instrs branchDiamond_l1 p.2 p.1 blk = true)
      (((branchDiamond_l0_instrs.blocks.drop 1).take 2).zipIdx 1)
      ((branchDiamond_l1.blocks.drop 1).take 2) :=
  l0L1Slice_ok branchDiamond_arm64Check branchDiamond_l0_instrs branchDiamond_l1 1 2 branchDiamond_cert1_arm64_shard1_ok

/-! ## Emitted Section: `branchDiamond_shard2` -/

public theorem branchDiamond_cert1_shard2_ok :
    checkL0L1Slice branchDiamond_structuralCheck branchDiamond_l0 branchDiamond_l1 3 1 = true := by
  decide

public theorem branchDiamond_cert1_shard2 :
    ListForall2
      (fun p blk => branchDiamond_structuralCheck.checkBlock branchDiamond_l0 branchDiamond_l1 p.2 p.1 blk = true)
      (((branchDiamond_l0.blocks.drop 3).take 1).zipIdx 3)
      ((branchDiamond_l1.blocks.drop 3).take 1) :=
  l0L1Slice_ok branchDiamond_structuralCheck branchDiamond_l0 branchDiamond_l1 3 1 branchDiamond_cert1_shard2_ok

public theorem branchDiamond_cert1_arm64_shard2_ok :
    checkL0L1Slice branchDiamond_arm64Check branchDiamond_l0_instrs branchDiamond_l1 3 1 = true := by
  decide

public theorem branchDiamond_cert1_arm64_shard2 :
    ListForall2
      (fun p blk => branchDiamond_arm64Check.checkBlock branchDiamond_l0_instrs branchDiamond_l1 p.2 p.1 blk = true)
      (((branchDiamond_l0_instrs.blocks.drop 3).take 1).zipIdx 3)
      ((branchDiamond_l1.blocks.drop 3).take 1) :=
  l0L1Slice_ok branchDiamond_arm64Check branchDiamond_l0_instrs branchDiamond_l1 3 1 branchDiamond_cert1_arm64_shard2_ok

/-! ## Emitted Section: `branchDiamond_top` -/

/-- Balanced `ListForall2.append_zipIdx` shard composition for `branch_diamond`. -/
public theorem branchDiamond_cert1_shards_ok :
    L0L1BlocksOk branchDiamond_structuralCheck branchDiamond_l0 branchDiamond_l1 :=
  (ListForall2.append_zipIdx 1 branchDiamond_cert1_shard0 (ListForall2.append_zipIdx 3 branchDiamond_cert1_shard1 branchDiamond_cert1_shard2))

/-- Balanced semantic `Arm64Cert1` `ListForall2.append_zipIdx` shard composition for `branch_diamond`. -/
public theorem branchDiamond_cert1_arm64_shards_ok :
    L0L1BlocksOk branchDiamond_arm64Check branchDiamond_l0_instrs branchDiamond_l1 :=
  (ListForall2.append_zipIdx 1 branchDiamond_cert1_arm64_shard0 (ListForall2.append_zipIdx 3 branchDiamond_cert1_arm64_shard1 branchDiamond_cert1_arm64_shard2))

/-- Static well-formedness check (`V4Fn.wf`) for `branchDiamond_l1`. -/
public theorem branchDiamond_l1_wf :
    branchDiamond_l1.wf arm64RawTable branchDiamond_callConvs.sigOf = true := by
  decide

/-! ## Emitted Section: `branchDiamond_cert2` -/

@[expose] public def branchDiamond_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.ovf .subS .w64) [4, 3],
        Op.pure .boolXor [1, 0],
      ],
      term := Term.condBr 0 2 [6, 5] 1 [6, 5] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .sub .w64) [0, 1],
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .add .w64) [1, 0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def branchDiamond_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def branchDiamond_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 2)]

/-- Legible `OriginMem` hints for `branchDiamond` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def branchDiamond_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `branchDiamond_l2`. -/
public theorem branchDiamond_l2_wf :
    branchDiamond_l2.wf arm64RawTable branchDiamond_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def branchDiamond_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers branchDiamond_l2 branchDiamond_l1

/-! ## Emitted Section: `casAcqRel_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def casAcqRel_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def casAcqRel_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xc8e0fc41#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def casAcqRel_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem casAcqRel_prologue_valid :
    PrologueShape.isValidArm64 casAcqRel_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `casAcqRel` (`ProofLib.V4.CallConv`). -/
@[expose] public def casAcqRel_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
    retLocs := [Arm64Loc.x0],
    preservedLocs := [Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28, Arm64Loc.x29, Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.sp],
    argTys := [(.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `casAcqRel` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def casAcqRel_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (casAcqRel_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def casAcqRel_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.casAtm .w64 .acqRel .acquire 0 2 1,
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def casAcqRel_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable casAcqRel_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((casAcqRel_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable casAcqRel_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def casAcqRel_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := casAcqRel_l0.entry,
  blocks := casAcqRel_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `casAcqRel`. -/
@[expose] public def casAcqRel_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `casAcqRel`. -/
@[expose] public def casAcqRel_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased casAcqRel_callConvs casAcqRel_hints casAcqRel_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `casAcqRel_l1`. -/
public theorem casAcqRel_l1_wf :
    casAcqRel_l1.wf arm64RawTable casAcqRel_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `cas_acq_rel` under `LeakModel .erased`. -/
public theorem casAcqRel_cert1_structural_ok :
    checkL0L1 casAcqRel_structuralCheck casAcqRel_l0 casAcqRel_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `cas_acq_rel` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem casAcqRel_cert1_blocks_ok :
    L0L1BlocksOk casAcqRel_structuralCheck casAcqRel_l0 casAcqRel_l1 :=
  l0L1BlocksOk_of_check casAcqRel_structuralCheck casAcqRel_l0 casAcqRel_l1 casAcqRel_cert1_structural_ok

/-! ## Emitted Section: `casAcqRel_cert2` -/

@[expose] public def casAcqRel_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.casAtm .w64 .acqRel .acquire 0 2 1,
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def casAcqRel_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def casAcqRel_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `casAcqRel` (untrusted; checked against `Resolves`/`InstOk`).
Origins (1):
  - origin #2 `arg2` (.mut, len=symbolic, publicBase=true)
Memory accesses (1):
  - b0.s0 store .w64 via v2 -> arg2 (8B)
-/
@[expose] public def casAcqRel_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (2, "arg2", Kind.mut, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `casAcqRel_l2`. -/
public theorem casAcqRel_l2_wf :
    casAcqRel_l2.wf arm64RawTable casAcqRel_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def casAcqRel_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers casAcqRel_l2 casAcqRel_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem casAcqRel_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    casAcqRel_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .erased ctx hPers casAcqRel_l1

/-! ## Emitted Section: `tbzCcmpUbfmStr_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def tbzCcmpUbfmStr_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def tbzCcmpUbfmStr_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xd10043ff#32, 0x39400008#32, 0x53027d09#32, 0x531e750a#32, 0x7100053f#32, 0x7a478940#32, 0x3900003f#32, 0x36380068#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64, 0x18#64, 0x1c#64] },
    { addr := 0x20#64,
      insns := [0x2a0903e0#32, 0x14000005#32],
      staticPcs := [0x20#64, 0x24#64] },
    { addr := 0x28#64,
      insns := [0xb7000068#32],
      staticPcs := [0x28#64] },
    { addr := 0x2c#64,
      insns := [0x2a0a03e0#32, 0x14000002#32],
      staticPcs := [0x2c#64, 0x30#64] },
    { addr := 0x34#64,
      insns := [0x2a0803e0#32],
      staticPcs := [0x34#64] },
    { addr := 0x38#64,
      insns := [0x910043ff#32, 0xd65f03c0#32],
      staticPcs := [0x38#64, 0x3c#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def tbzCcmpUbfmStr_prologue : PrologueShape := {
  spAdjusts := [{ insnOffset := 0, delta := (-16) }],
  totalFrameBytes := 16
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem tbzCcmpUbfmStr_prologue_valid :
    PrologueShape.isValidArm64 tbzCcmpUbfmStr_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `tbzCcmpUbfmStr` (`ProofLib.V4.CallConv`). -/
@[expose] public def tbzCcmpUbfmStr_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `tbzCcmpUbfmStr` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def tbzCcmpUbfmStr_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (tbzCcmpUbfmStr_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def tbzCcmpUbfmStr_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 16, align := 16 }],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 1,
        Op.pure (.zext .w8 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.bin .lshr .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.bin .shl .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.const .w32 (1#32)) [],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
        Op.pure .boolNot [2],
        Op.pure .boolAnd [2, 0],
        Op.pure (.trunc .w64 .w32) [10],
        Op.pure (.const .w32 (7#32)) [],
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
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w8) [0],
        Op.store .w8 38 0,
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [37, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 2 [40, 32] 1 [36] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 5 [0] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (4294967296#64)) [],
        Op.pure (.bin .and .w64) [2, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 4 [5] 3 [4] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 5 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 5 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def tbzCcmpUbfmStr_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable tbzCcmpUbfmStr_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((tbzCcmpUbfmStr_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable tbzCcmpUbfmStr_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def tbzCcmpUbfmStr_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := tbzCcmpUbfmStr_l0.entry,
  blocks := tbzCcmpUbfmStr_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `tbzCcmpUbfmStr`. -/
@[expose] public def tbzCcmpUbfmStr_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | 1 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x9]
    | 2 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x8, Arm64Loc.x10]
    | 3 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x10]
    | 4 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x8]
    | 5 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0]
    | _ => [],
  blkSpOff := fun bid =>
    match bid with
    | 0 => (0)
    | 1 => (-16)
    | 2 => (-16)
    | 3 => (-16)
    | 4 => (-16)
    | 5 => (-16)
    | _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => [{ slot := 0, offsetFromEntrySp := (-16), size := 16 }]
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `tbzCcmpUbfmStr`. -/
@[expose] public def tbzCcmpUbfmStr_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased tbzCcmpUbfmStr_callConvs tbzCcmpUbfmStr_hints tbzCcmpUbfmStr_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `tbzCcmpUbfmStr_l1`. -/
public theorem tbzCcmpUbfmStr_l1_wf :
    tbzCcmpUbfmStr_l1.wf arm64RawTable tbzCcmpUbfmStr_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `tbz_ccmp_ubfm_str` under `LeakModel .erased`. -/
public theorem tbzCcmpUbfmStr_cert1_structural_ok :
    checkL0L1 tbzCcmpUbfmStr_structuralCheck tbzCcmpUbfmStr_l0 tbzCcmpUbfmStr_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `tbz_ccmp_ubfm_str` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem tbzCcmpUbfmStr_cert1_blocks_ok :
    L0L1BlocksOk tbzCcmpUbfmStr_structuralCheck tbzCcmpUbfmStr_l0 tbzCcmpUbfmStr_l1 :=
  l0L1BlocksOk_of_check tbzCcmpUbfmStr_structuralCheck tbzCcmpUbfmStr_l0 tbzCcmpUbfmStr_l1 tbzCcmpUbfmStr_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `tbz_ccmp_ubfm_str` under `LeakModel .erased`. -/
public theorem tbzCcmpUbfmStr_cert1_arm64_ok :
    checkL0L1 tbzCcmpUbfmStr_arm64Check tbzCcmpUbfmStr_l0_instrs tbzCcmpUbfmStr_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `tbz_ccmp_ubfm_str` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
public theorem tbzCcmpUbfmStr_cert1_arm64_blocks_ok :
    L0L1BlocksOk tbzCcmpUbfmStr_arm64Check tbzCcmpUbfmStr_l0_instrs tbzCcmpUbfmStr_l1 :=
  l0L1BlocksOk_of_check tbzCcmpUbfmStr_arm64Check tbzCcmpUbfmStr_l0_instrs tbzCcmpUbfmStr_l1 tbzCcmpUbfmStr_cert1_arm64_ok

/-! ## Emitted Section: `tbzCcmpUbfmStr_cert2` -/

@[expose] public def tbzCcmpUbfmStr_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 16, align := 16 }],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.load .w8 1,
        Op.pure (.zext .w8 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.bin .lshr .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [4],
        Op.pure (.const .w32 (2#32)) [],
        Op.pure (.bin .shl .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.trunc .w64 .w8) [0],
        Op.store .w8 12 0,
        Op.pure (.const .w64 (128#64)) [],
        Op.pure (.bin .and .w64) [11, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0],
      ],
      term := Term.condBr 0 2 [14, 6] 1 [10] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 5 [0] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (4294967296#64)) [],
        Op.pure (.bin .and .w64) [2, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0],
      ],
      term := Term.condBr 0 4 [5] 3 [4] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 5 [0] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .or .w32) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
      ],
      term := Term.br 5 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def tbzCcmpUbfmStr_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def tbzCcmpUbfmStr_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 1), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 26)]

/-- Legible `OriginMem` hints for `tbzCcmpUbfmStr` (untrusted; checked against `Resolves`/`InstOk`).
Origins (3):
  - origin #0 `arg0` (.immut q, len=symbolic, publicBase=true)
  - origin #1 `arg1` (.mut, len=symbolic, publicBase=true)
  - origin #2 `stack_0` (.immut q, len=16B, publicBase=true)
Memory accesses (2):
  - b0.s0 load .w8 via v0 -> arg0 (1B)
  - b0.s12 store .w8 via v1 -> arg1 (1B)
-/
@[expose] public def tbzCcmpUbfmStr_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.immut .discarded, none, true),
  (1, "arg1", Kind.mut, none, true),
  (2, "stack_0", Kind.immut .discarded, some 16, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `tbzCcmpUbfmStr_l2`. -/
public theorem tbzCcmpUbfmStr_l2_wf :
    tbzCcmpUbfmStr_l2.wf arm64RawTable tbzCcmpUbfmStr_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def tbzCcmpUbfmStr_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers tbzCcmpUbfmStr_l2 tbzCcmpUbfmStr_l1

/-! ## Emitted Section: `framePrologueEpilogue_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def framePrologueEpilogue_certSchema : CertSchema := {
  leakModel := .erased
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def framePrologueEpilogue_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0xa9be7bfd#32, 0xa90153f3#32, 0x8b010000#32, 0xa94153f3#32, 0xa8c27bfd#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64, 0x14#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def framePrologueEpilogue_prologue : PrologueShape := {
  spAdjusts := [{ insnOffset := 0, delta := (-32) }],
  totalFrameBytes := 32
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem framePrologueEpilogue_prologue_valid :
    PrologueShape.isValidArm64 framePrologueEpilogue_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `framePrologueEpilogue` (`ProofLib.V4.CallConv`). -/
@[expose] public def framePrologueEpilogue_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `framePrologueEpilogue` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def framePrologueEpilogue_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (framePrologueEpilogue_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def framePrologueEpilogue_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def framePrologueEpilogue_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable framePrologueEpilogue_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((framePrologueEpilogue_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable framePrologueEpilogue_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def framePrologueEpilogue_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := framePrologueEpilogue_l0.entry,
  blocks := framePrologueEpilogue_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `framePrologueEpilogue`. -/
@[expose] public def framePrologueEpilogue_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `framePrologueEpilogue`. -/
@[expose] public def framePrologueEpilogue_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .erased framePrologueEpilogue_callConvs framePrologueEpilogue_hints framePrologueEpilogue_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `framePrologueEpilogue_l1`. -/
public theorem framePrologueEpilogue_l1_wf :
    framePrologueEpilogue_l1.wf arm64RawTable framePrologueEpilogue_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `frame_prologue_epilogue` under `LeakModel .erased`. -/
public theorem framePrologueEpilogue_cert1_structural_ok :
    checkL0L1 framePrologueEpilogue_structuralCheck framePrologueEpilogue_l0 framePrologueEpilogue_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `frame_prologue_epilogue` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem framePrologueEpilogue_cert1_blocks_ok :
    L0L1BlocksOk framePrologueEpilogue_structuralCheck framePrologueEpilogue_l0 framePrologueEpilogue_l1 :=
  l0L1BlocksOk_of_check framePrologueEpilogue_structuralCheck framePrologueEpilogue_l0 framePrologueEpilogue_l1 framePrologueEpilogue_cert1_structural_ok

/-! ## Emitted Section: `framePrologueEpilogue_cert2` -/

@[expose] public def framePrologueEpilogue_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [1, 0],
      ],
      term := Term.ret [0] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def framePrologueEpilogue_l2Schema : CertSchema := {
  leakModel := .erased
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def framePrologueEpilogue_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `framePrologueEpilogue` (untrusted; checked against `Resolves`/`InstOk`).
Origins (0):
-/
@[expose] public def framePrologueEpilogue_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
]

/-- Static well-formedness check (`V4Fn.wf`) for `framePrologueEpilogue_l2`. -/
public theorem framePrologueEpilogue_l2_wf :
    framePrologueEpilogue_l2.wf arm64RawTable framePrologueEpilogue_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def framePrologueEpilogue_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .erased ctx hPers framePrologueEpilogue_l2 framePrologueEpilogue_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem framePrologueEpilogue_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    framePrologueEpilogue_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .erased ctx hPers framePrologueEpilogue_l1

/-! ## Emitted Section: `simdLoadStore_cert1` -/

/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/
@[expose] public def simdLoadStore_certSchema : CertSchema := {
  leakModel := .traced
}

/-- Plain decoded `L0` `MachCFG` (total decode). -/
@[expose] public def simdLoadStore_l0 : MachCFG (BitVec 32) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [0x3dc00000#32, 0xfd400021#32, 0x3d800020#32, 0xfd000801#32, 0xd65f03c0#32],
      staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xc#64, 0x10#64] },
  ]
}

/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/
@[expose] public def simdLoadStore_prologue : PrologueShape := {
  spAdjusts := [],
  totalFrameBytes := 0
}

/-- Kernel-checked prologue alignment and negative-delta validation. -/
public theorem simdLoadStore_prologue_valid :
    PrologueShape.isValidArm64 simdLoadStore_prologue = true := by
  decide

/-- Data-driven `CallConv` entries for `simdLoadStore` (`ProofLib.V4.CallConv`). -/
@[expose] public def simdLoadStore_callConvEntries : List (CallConvId × CallConv Arm64Loc) := [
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

/-- Data-driven `CallConvTable` for `simdLoadStore` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/
@[expose] public def simdLoadStore_callConvs : CallConvTable Arm64Loc :=
  { lookup := fun id => (simdLoadStore_callConvEntries.find? fun p => p.1 == id).map Prod.snd }

@[expose] public def simdLoadStore_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.load .w128 1,
        Op.load .w64 1,
        Op.isaRaw 259 [0],
        Op.store .w128 3 2,
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.isaRaw 263 [2],
        Op.store .w64 1 0,
      ],
      term := Term.ret [] },
  ]
}

/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/
@[expose] public def simdLoadStore_structuralCheck : L1CheckData (BitVec 32) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry &&
      mcfg.blocks.length == fn.blocks.length &&
      fn.wf arm64RawTable simdLoadStore_callConvs.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((simdLoadStore_callConvs.sigOf fn.cc).map fun sig =>
        checkBlockWf arm64RawTable simdLoadStore_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/
@[expose] public def simdLoadStore_l0_instrs : MachCFG _root_.Arm64.Instr := {
  entry := simdLoadStore_l0.entry,
  blocks := simdLoadStore_l0.blocks.map fun mb =>
    { addr := mb.addr,
      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,
      staticPcs := mb.staticPcs }
}

/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `simdLoadStore`. -/
@[expose] public def simdLoadStore_hints : Arm64BlockHints := {
  entryLocs := fun bid =>
    match bid with
    | 0 => @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1]
    | _ => [],
  blkSpOff := fun _ => 0,
  blkSaved := fun _ => [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .inReg), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)],
  blkRetState := fun _ => .inReg,
  blkSpills := fun _ => []
}

/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `simdLoadStore`. -/
@[expose] public def simdLoadStore_arm64Check : L1CheckData _root_.Arm64.Instr :=
  arm64CheckData .traced simdLoadStore_callConvs simdLoadStore_hints simdLoadStore_l0_instrs

/-- Static well-formedness check (`V4Fn.wf`) for `simdLoadStore_l1`. -/
public theorem simdLoadStore_l1_wf :
    simdLoadStore_l1.wf arm64RawTable simdLoadStore_callConvs.sigOf = true := by
  decide

/-- Single-file Cert 1 structural check (`checkL0L1`) for `simd_load_store` under `LeakModel .traced`. -/
public theorem simdLoadStore_cert1_structural_ok :
    checkL0L1 simdLoadStore_structuralCheck simdLoadStore_l0 simdLoadStore_l1 = true := by
  decide

/-- Lifted `L0L1BlocksOk` witness for `simd_load_store` (plugs into `l0ToL1_sound_of_blocks_*`). -/
public theorem simdLoadStore_cert1_blocks_ok :
    L0L1BlocksOk simdLoadStore_structuralCheck simdLoadStore_l0 simdLoadStore_l1 :=
  l0L1BlocksOk_of_check simdLoadStore_structuralCheck simdLoadStore_l0 simdLoadStore_l1 simdLoadStore_cert1_structural_ok

/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `simd_load_store` under `LeakModel .traced`. -/
public theorem simdLoadStore_cert1_arm64_ok :
    checkL0L1 simdLoadStore_arm64Check simdLoadStore_l0_instrs simdLoadStore_l1 = true := by
  decide

/-- Lifted semantic `L0L1BlocksOk` witness for `simd_load_store` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/
public theorem simdLoadStore_cert1_arm64_blocks_ok :
    L0L1BlocksOk simdLoadStore_arm64Check simdLoadStore_l0_instrs simdLoadStore_l1 :=
  l0L1BlocksOk_of_check simdLoadStore_arm64Check simdLoadStore_l0_instrs simdLoadStore_l1 simdLoadStore_cert1_arm64_ok

/-! ## Emitted Section: `simdLoadStore_cert2` -/

@[expose] public def simdLoadStore_l2 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.load .w128 1,
        Op.load .w64 1,
        Op.isaRaw 259 [0],
        Op.store .w128 3 2,
        Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.isaRaw 263 [2],
        Op.store .w64 1 0,
      ],
      term := Term.ret [] },
  ]
}

/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/
@[expose] public def simdLoadStore_l2Schema : CertSchema := {
  leakModel := .traced
}

/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = false). -/
@[expose] public def simdLoadStore_l2Passes : List (String × Nat) := [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0), ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 0)]

/-- Legible `OriginMem` hints for `simdLoadStore` (untrusted; checked against `Resolves`/`InstOk`).
Origins (2):
  - origin #0 `arg0` (.mut, len=symbolic, publicBase=true)
  - origin #1 `arg1` (.mut, len=symbolic, publicBase=true)
Memory accesses (4):
  - b0.s0 load .w128 via v0 -> arg0 (16B)
  - b0.s1 load .w64 via v1 -> arg1 (8B)
  - b0.s3 store .w128 via v1 -> arg1 (16B)
  - b0.s7 store .w64 via v6 -> arg0 + 16 (8B)
-/
@[expose] public def simdLoadStore_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [
  (0, "arg0", Kind.mut, none, true),
  (1, "arg1", Kind.mut, none, true),
]

/-- Static well-formedness check (`V4Fn.wf`) for `simdLoadStore_l2`. -/
public theorem simdLoadStore_l2_wf :
    simdLoadStore_l2.wf arm64RawTable simdLoadStore_callConvs.sigOf = true := by
  decide

/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/
@[expose] public def simdLoadStore_L1ToL2Refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines arm64V4Arch .traced ctx hPers simdLoadStore_l2 simdLoadStore_l1

/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/
public theorem simdLoadStore_l1ToL2_refines (ctx : AtomSep.SepProp)
    (hPers : arm64V4Arch.logic.Persistent ctx) :
    simdLoadStore_L1ToL2Refines ctx hPers :=
  FnRefines.refl arm64V4Arch .traced ctx hPers simdLoadStore_l1

/-! ## Cross-Backend Alignment Assertions (`arm64DefaultCallConvTable`, `arm64RawTable`, `arm64SyscallContract`) -/

/-- Default AAPCS64 functions emitted by `vdec-arm64` also pass `V4Fn.wf` directly against
    `arm64DefaultCallConvTable.sigOf` (not only the per-function emitted `CallConvTable`). -/
private theorem emitted_default_cc_aligns_with_arm64DefaultCallConvTable :
    aluBitfield_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    aluBitfield_l2.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    sbcsCselErased_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    sbcsCselTraced_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    loadStoreOrigins_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    branchDiamond_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true := by
  decide

/-- Multi-SP prologue emitted for `multiSpLlsc` matches `Arm64CallConv` invariants. -/
private theorem emitted_multiSpLlsc_prologue_checks :
    multiSpLlsc_prologue.isValidArm64 = true ∧
    multiSpLlsc_prologue.netDelta = -64 ∧
    multiSpLlsc_prologue.totalFrameBytes = 64 ∧
    multiSpLlsc_prologue.spAdjusts.length = 3 := by
  decide

/-- Emitted `OriginMem` hints classify `dst_buf` as `.mut` and `src_buf` as `.immut .discarded`. -/
private theorem emitted_loadStoreOrigins_hints_check :
    loadStoreOrigins_originHints =
      [(0, "dst_buf", Kind.mut, none, true),
       (1, "src_buf", Kind.immut .discarded, none, true)] := by
  rfl

/-- Emitted `Arm64RawId` numbers match `arm64RawTable` timing classes (`.ditSafe`, `.leakInputs`, `.varTime`). -/
private theorem emitted_arm64RawId_timing_alignment :
    rawTiming? arm64RawTable Arm64RawId.aese.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.aesmc.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.pmull64.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.simdCnt16B.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.simdSqadd16B.toRawId = some .leakInputs ∧
    rawTiming? arm64RawTable Arm64RawId.fdivF64.toRawId = some .varTime ∧
    rawTiming? arm64RawTable Arm64RawId.fsqrtF64.toRawId = some .varTime := by
  decide

/-- Emitted Linux AArch64 `SVC #0` write syscall (`#64`) aligns with `arm64SyscallContract`. -/
private theorem emitted_svc_aligns_with_arm64SyscallContract :
    arm64SyscallContract.whitelist 64#64 = some .write ∧
    arm64SyscallContract.argLocs =
      [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5] ∧
    arm64SyscallContract.retLoc = Arm64Loc.x0 ∧
    arm64SyscallContract.preservesTlsBase = true :=
  ⟨by decide, rfl, rfl, rfl⟩

/-- Cert 1 & Cert 2 `CertSchema` records match `v4ContractVersion = "4.0.0"` and `LeakModel`. -/
private theorem emitted_cert_schemas_check :
    aluBitfield_certSchema = { version := "4.0.0", maxMaterializedCerts := 2, leakModel := .erased } ∧
    sbcsCselTraced_certSchema = { version := "4.0.0", maxMaterializedCerts := 2, leakModel := .traced } ∧
    branchDiamond_certSchema = { version := "4.0.0", maxMaterializedCerts := 2, leakModel := .traced } ∧
    sbcsCselTraced_l2Schema.leakModel = .traced ∧
    aluBitfield_l2Schema.leakModel = .erased :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end semantic `Arm64Cert1` soundness (`arm64_l0ToL1_sound_of_check_acyclic`) on
    verbatim `vdec-arm64` output covering `LDRB`, `UBFM`, `CCMP`, `STRB wzr`, `TBZ`/`TBNZ`,
    and `SUB/ADD SP` (`blkSpOff = -16` across branches). -/
private theorem emitted_tbzCcmpUbfmStr_cert1_sound
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit) (entryArgs : List Val) (tr0)
    (s0 : _root_.Arm64.State) (entryMb : MachBlock _root_.Arm64.Instr)
    (hEntryMb : tbzCcmpUbfmStr_l0_instrs.blocks[tbzCcmpUbfmStr_l0_instrs.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine .erased (arm64CfgCtx .erased tbzCcmpUbfmStr_l0_instrs) ∗
      L1EntryRel arm64L0Machine .erased cfg (aapcs64CallConv 2 1 0 0 false) fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .erased envCtx cfg tbzCcmpUbfmStr_l1 fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine .erased cfg (aapcs64CallConv 2 1 0 0 false) fs post tailPost) :=
  arm64_l0ToL1_sound_of_check_acyclic .erased tbzCcmpUbfmStr_callConvs tbzCcmpUbfmStr_hints
    tbzCcmpUbfmStr_l0_instrs tbzCcmpUbfmStr_l1 (by decide) tbzCcmpUbfmStr_cert1_arm64_ok
    (aapcs64CallConv 2 1 0 0 false) rfl envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    entryMb hEntryMb

/-- End-to-end sharded semantic `Arm64Cert1` soundness (`arm64_l0ToL1_sound_of_blocks_acyclic`)
    on verbatim 3-shard `vdec-arm64` output for `branchDiamond` under `LeakModel.traced`. -/
private theorem emitted_branchDiamond_sharded_cert1_sound
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit) (entryArgs : List Val) (tr0)
    (s0 : _root_.Arm64.State) (entryMb : MachBlock _root_.Arm64.Instr)
    (hEntryMb : branchDiamond_l0_instrs.blocks[branchDiamond_l0_instrs.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine .traced (arm64CfgCtx .traced branchDiamond_l0_instrs) ∗
      L1EntryRel arm64L0Machine .traced cfg (aapcs64CallConv 2 1 0 0 false) fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .traced envCtx cfg branchDiamond_l1 fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine .traced cfg (aapcs64CallConv 2 1 0 0 false) fs post tailPost) :=
  arm64_l0ToL1_sound_of_blocks_acyclic .traced branchDiamond_callConvs branchDiamond_hints
    branchDiamond_l0_instrs branchDiamond_l1 (by decide) (by decide)
    branchDiamond_cert1_arm64_shards_ok (aapcs64CallConv 2 1 0 0 false) rfl envCtx cfg fs post
    tailPost onExit entryArgs tr0 s0 entryMb hEntryMb

/-- Prologue/epilogue callee-save `STP`/`LDP` emits 0 IR ops for spills/reloads and tracks
    `PrologueShape` + `Arm64BlockHints`. -/
private theorem emitted_framePrologueEpilogue_zero_ops_and_hints :
    framePrologueEpilogue_prologue.isValidArm64 = true ∧
    framePrologueEpilogue_prologue.totalFrameBytes = 32 ∧
    framePrologueEpilogue_l1.blocks[0]!.ops = [Op.pure (.bin .add .w64) [1, 0]] ∧
    tbzCcmpUbfmStr_hints.blkSpOff 0 = 0 ∧
    tbzCcmpUbfmStr_hints.blkSpOff 1 = -16 ∧
    tbzCcmpUbfmStr_hints.blkSpOff 5 = -16 :=
  ⟨by decide, by decide, rfl, by decide, by decide, by decide⟩

end ProofLib.Arm64.Testing.V4.EmitterAlignment
