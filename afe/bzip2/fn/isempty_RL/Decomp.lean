/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Bzlib

/-!
# Decompiled `LowIR` + Translation Certificate for `isempty_RL` (`.text.isempty_RL`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.isempty_RL

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

private def isempty_RL_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x5c#8, 0x40#8, 0xb9#8, 0x1f#8, 0xfd#8, 0x03#8, 0x71#8, 0xc8#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def isempty_RL_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x5c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 255#12 false }
    ],
    term := some { inst := .bCond .HI 0x18#64 } }

private def isempty_RL_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x60#8, 0x40#8, 0xb9#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0x6d#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def isempty_RL_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x60#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false }
    ],
    term := some { inst := .bCond .LE 0xc#64 } }

private def isempty_RL_blkBytes_2 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def isempty_RL_blk_2 : FnMachBlock :=
  { startOff := 24,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def isempty_RL_blkBytes_3 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def isempty_RL_blk_3 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def isempty_RLMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [isempty_RL_blk_0, isempty_RL_blk_1, isempty_RL_blk_2, isempty_RL_blk_3] }

@[expose] def isempty_RLHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def isempty_RL_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x5c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0xff#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .HI 0) 3 [] 1 [6] }

-- Block 1 (%0=x0)
@[expose] def isempty_RL_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .LE 0) 3 [] 2 [] }

-- Block 2 (no params)
@[expose] def isempty_RL_ir_2 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .ret [0] }

-- Block 3 (no params)
@[expose] def isempty_RL_ir_3 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .ret [0] }

@[expose] def isempty_RLIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := [isempty_RL_ir_0, isempty_RL_ir_1, isempty_RL_ir_2, isempty_RL_ir_3] }

private def isempty_RLBlockOffs : List Nat := [0, 12, 24, 32]

private def isempty_RLChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], isempty_RL_blkBytes_0), ([], isempty_RL_blkBytes_1), ([], isempty_RL_blkBytes_2), ([], isempty_RL_blkBytes_3)]

private def isempty_RLTail : List (BitVec 8) := []

private theorem isempty_RL_meta_ok :
    checkFnCertMeta isempty_RLAtom isempty_RLMachCFG isempty_RLHints isempty_RLIR isempty_RLChunks isempty_RLTail isempty_RLBlockOffs = true := by
  decide +kernel

private theorem isempty_RL_blk0_mach :
    checkFnMachBlockBytes isempty_RLAtom.relocs isempty_RL_blkBytes_0 isempty_RL_blk_0 = true := by
  decide +kernel
private theorem isempty_RL_blk0_lift :
    (liftFnBlockFast isempty_RLBlockOffs isempty_RLHints 0 isempty_RL_blk_0 == some isempty_RL_ir_0) = true := by
  decide +kernel
private theorem isempty_RL_blk1_mach :
    checkFnMachBlockBytes isempty_RLAtom.relocs isempty_RL_blkBytes_1 isempty_RL_blk_1 = true := by
  decide +kernel
private theorem isempty_RL_blk1_lift :
    (liftFnBlockFast isempty_RLBlockOffs isempty_RLHints 1 isempty_RL_blk_1 == some isempty_RL_ir_1) = true := by
  decide +kernel
private theorem isempty_RL_blk2_mach :
    checkFnMachBlockBytes isempty_RLAtom.relocs isempty_RL_blkBytes_2 isempty_RL_blk_2 = true := by
  decide +kernel
private theorem isempty_RL_blk2_lift :
    (liftFnBlockFast isempty_RLBlockOffs isempty_RLHints 2 isempty_RL_blk_2 == some isempty_RL_ir_2) = true := by
  decide +kernel
private theorem isempty_RL_blk3_mach :
    checkFnMachBlockBytes isempty_RLAtom.relocs isempty_RL_blkBytes_3 isempty_RL_blk_3 = true := by
  decide +kernel
private theorem isempty_RL_blk3_lift :
    (liftFnBlockFast isempty_RLBlockOffs isempty_RLHints 3 isempty_RL_blk_3 == some isempty_RL_ir_3) = true := by
  decide +kernel

theorem isempty_RL_decompiled :
    checkFnDecompiled isempty_RLAtom isempty_RLMachCFG isempty_RLHints isempty_RLIR = true :=
  checkFnDecompiled_of_perBlock isempty_RLChunks isempty_RLTail isempty_RLBlockOffs isempty_RL_meta_ok
    (.cons isempty_RL_blk0_mach (.cons isempty_RL_blk1_mach (.cons isempty_RL_blk2_mach (.cons isempty_RL_blk3_mach .nil))))
    (.cons isempty_RL_blk0_lift (.cons isempty_RL_blk1_lift (.cons isempty_RL_blk2_lift (.cons isempty_RL_blk3_lift .nil))))

theorem isempty_RL_all64 : isempty_RLHints.allBlockIn64 = true := by
  decide +kernel

theorem isempty_RL_relocs_eq : isempty_RLAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.isempty_RL
