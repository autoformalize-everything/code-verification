/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Decompress

/-!
# Decompiled `LowIR` + Translation Certificate for `makeMaps_d` (`.text.makeMaps_d`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.makeMaps_d

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Decompress

private def makeMaps_d_blkBytes_0 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0a#8, 0xf0#8, 0x31#8, 0x91#8, 0x0b#8, 0x30#8, 0x36#8, 0x91#8, 0x1f#8, 0x78#8, 0x0c#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def makeMaps_d_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 0#5) 3196#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 0#5) 3468#12 false },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0xc78#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def makeMaps_d_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x04#8, 0xf1#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def makeMaps_d_blk_1 : FnMachBlock :=
  { startOff := 24,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 256#12 false }
    ],
    term := some { inst := .bCond .EQ 0x20#64 } }

private def makeMaps_d_blkBytes_2 : List (BitVec 8) :=
  [0x4c#8, 0x69#8, 0x68#8, 0x38#8, 0x8c#8, 0xff#8, 0xff#8, 0x34#8]

@[expose] def makeMaps_d_blk_2 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 12#5) 0xfffffffffffffff0#64 } }

private def makeMaps_d_blkBytes_3 : List (BitVec 8) :=
  [0x68#8, 0xc9#8, 0x29#8, 0x38#8, 0x09#8, 0x78#8, 0x4c#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x11#8, 0x09#8, 0x78#8, 0x0c#8, 0xb9#8, 0xf7#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def makeMaps_d_blk_3 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 11#5) (.gpr 9#5) .SXTW 0) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0xc78#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc78#64) }
    ],
    term := some { inst := .b 0xffffffffffffffdc#64 } }

private def makeMaps_d_blkBytes_4 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def makeMaps_d_blk_4 : FnMachBlock :=
  { startOff := 64,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def makeMaps_dMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [makeMaps_d_blk_0, makeMaps_d_blk_1, makeMaps_d_blk_2, makeMaps_d_blk_3, makeMaps_d_blk_4] }

@[expose] def makeMaps_dHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def makeMaps_d_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure (.const32 0x0#32) [],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.const64 0xc7c#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure (.const64 0xd8c#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure (.const64 0xc78#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [10]  -- %14
    ],
    term := .jump 2 [6, 8, 4, 0, 14] }

-- Block 1 (%0=x8, %1=x10, %2=x11, %3=x9, %4=x0)
@[expose] def makeMaps_d_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure (.const64 0x100#64) [],  -- %7
      .pure .sub64 [1, 0],  -- %8
      .pure .subFlags64 [2, 1]  -- %9
    ],
    term := .condBr (.flags .EQ 0) 4 [] 2 [8, 3, 7, 6, 5] }

-- Block 2 (%0=x10, %1=x8, %2=x11, %3=x9, %4=x0)
@[expose] def makeMaps_d_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [4, 3],  -- %5
      .load .B8 false false 0  -- %6
    ],
    term := .condBr (.eqZero32 0) 1 [5, 6, 4, 3, 2] 3 [4, 3, 5, 2, 6] }

-- Block 3 (%0=x11, %1=x9, %2=x8, %3=x0, %4=x10)
@[expose] def makeMaps_d_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %5
      .pure .sext32to64 [0],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure .trunc64to32 [5],  -- %8
      .store .B8 1 0,  -- effect
      .pure (.const64 0xc78#64) [],  -- %9
      .pure .add64 [6, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.const64 0xc78#64) [],  -- %14
      .pure .add64 [11, 0],  -- %15
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [2]  -- %16
    ],
    term := .jump 1 [14, 12, 16, 0, 13] }

-- Block 4 (no params)
@[expose] def makeMaps_d_ir_4 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def makeMaps_dIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [makeMaps_d_ir_0, makeMaps_d_ir_1, makeMaps_d_ir_2, makeMaps_d_ir_3, makeMaps_d_ir_4] }

private def makeMaps_dBlockOffs : List Nat := [0, 24, 36, 44, 64]

private def makeMaps_dChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], makeMaps_d_blkBytes_0), ([], makeMaps_d_blkBytes_1), ([], makeMaps_d_blkBytes_2), ([], makeMaps_d_blkBytes_3), ([], makeMaps_d_blkBytes_4)]

private def makeMaps_dTail : List (BitVec 8) := []

private theorem makeMaps_d_meta_ok :
    checkFnCertMeta makeMaps_dAtom makeMaps_dMachCFG makeMaps_dHints makeMaps_dIR makeMaps_dChunks makeMaps_dTail makeMaps_dBlockOffs = true := by
  decide +kernel

private theorem makeMaps_d_blk0_mach :
    checkFnMachBlockBytes makeMaps_dAtom.relocs makeMaps_d_blkBytes_0 makeMaps_d_blk_0 = true := by
  decide +kernel
private theorem makeMaps_d_blk0_lift :
    (liftFnBlockFast makeMaps_dBlockOffs makeMaps_dHints 0 makeMaps_d_blk_0 == some makeMaps_d_ir_0) = true := by
  decide +kernel
private theorem makeMaps_d_blk1_mach :
    checkFnMachBlockBytes makeMaps_dAtom.relocs makeMaps_d_blkBytes_1 makeMaps_d_blk_1 = true := by
  decide +kernel
private theorem makeMaps_d_blk1_lift :
    (liftFnBlockFast makeMaps_dBlockOffs makeMaps_dHints 1 makeMaps_d_blk_1 == some makeMaps_d_ir_1) = true := by
  decide +kernel
private theorem makeMaps_d_blk2_mach :
    checkFnMachBlockBytes makeMaps_dAtom.relocs makeMaps_d_blkBytes_2 makeMaps_d_blk_2 = true := by
  decide +kernel
private theorem makeMaps_d_blk2_lift :
    (liftFnBlockFast makeMaps_dBlockOffs makeMaps_dHints 2 makeMaps_d_blk_2 == some makeMaps_d_ir_2) = true := by
  decide +kernel
private theorem makeMaps_d_blk3_mach :
    checkFnMachBlockBytes makeMaps_dAtom.relocs makeMaps_d_blkBytes_3 makeMaps_d_blk_3 = true := by
  decide +kernel
private theorem makeMaps_d_blk3_lift :
    (liftFnBlockFast makeMaps_dBlockOffs makeMaps_dHints 3 makeMaps_d_blk_3 == some makeMaps_d_ir_3) = true := by
  decide +kernel
private theorem makeMaps_d_blk4_mach :
    checkFnMachBlockBytes makeMaps_dAtom.relocs makeMaps_d_blkBytes_4 makeMaps_d_blk_4 = true := by
  decide +kernel
private theorem makeMaps_d_blk4_lift :
    (liftFnBlockFast makeMaps_dBlockOffs makeMaps_dHints 4 makeMaps_d_blk_4 == some makeMaps_d_ir_4) = true := by
  decide +kernel

theorem makeMaps_d_decompiled :
    checkFnDecompiled makeMaps_dAtom makeMaps_dMachCFG makeMaps_dHints makeMaps_dIR = true :=
  checkFnDecompiled_of_perBlock makeMaps_dChunks makeMaps_dTail makeMaps_dBlockOffs makeMaps_d_meta_ok
    (.cons makeMaps_d_blk0_mach (.cons makeMaps_d_blk1_mach (.cons makeMaps_d_blk2_mach (.cons makeMaps_d_blk3_mach (.cons makeMaps_d_blk4_mach .nil)))))
    (.cons makeMaps_d_blk0_lift (.cons makeMaps_d_blk1_lift (.cons makeMaps_d_blk2_lift (.cons makeMaps_d_blk3_lift (.cons makeMaps_d_blk4_lift .nil)))))

theorem makeMaps_d_all64 : makeMaps_dHints.allBlockIn64 = true := by
  decide +kernel

theorem makeMaps_d_relocs_eq : makeMaps_dAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.makeMaps_d
