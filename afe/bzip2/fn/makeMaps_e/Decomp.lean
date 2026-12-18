/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Compress

/-!
# Decompiled `LowIR` + Translation Certificate for `makeMaps_e` (`.text.makeMaps_e`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.makeMaps_e

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

private def makeMaps_e_blkBytes_0 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x09#8, 0x20#8, 0x80#8, 0x52#8, 0x0a#8, 0x00#8, 0x06#8, 0x91#8, 0x1f#8, 0x7c#8, 0x00#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def makeMaps_e_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x100#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 0#5) 384#12 false },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x7c#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def makeMaps_e_blkBytes_1 : List (BitVec 8) :=
  [0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def makeMaps_e_blk_1 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

private def makeMaps_e_blkBytes_2 : List (BitVec 8) :=
  [0x4b#8, 0x01#8, 0x50#8, 0x38#8, 0x8b#8, 0xff#8, 0xff#8, 0x34#8]

@[expose] def makeMaps_e_blk_2 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.UnscaledOffset (.gpr 10#5) 0xffffffffffffff00#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0xfffffffffffffff0#64 } }

private def makeMaps_e_blkBytes_3 : List (BitVec 8) :=
  [0x48#8, 0x01#8, 0x00#8, 0x39#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x7c#8, 0x00#8, 0xb9#8, 0xf8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def makeMaps_e_blk_3 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x7c#64) }
    ],
    term := some { inst := .b 0xffffffffffffffe0#64 } }

private def makeMaps_e_blkBytes_4 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def makeMaps_e_blk_4 : FnMachBlock :=
  { startOff := 56,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def makeMaps_eMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [makeMaps_e_blk_0, makeMaps_e_blk_1, makeMaps_e_blk_2, makeMaps_e_blk_3, makeMaps_e_blk_4] }

@[expose] def makeMaps_eHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def makeMaps_e_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure (.const32 0x0#32) [],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure (.const32 0x100#32) [],  -- %4
      .pure (.const64 0x180#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure (.const64 0x7c#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [5],  -- %10
      .pure .zext32to64 [7]  -- %11
    ],
    term := .jump 2 [5, 1, 0, 11] }

-- Block 1 (%0=x9, %1=x10, %2=x8, %3=x0)
@[expose] def makeMaps_e_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %4
      .pure .sub64 [4, 0],  -- %5
      .pure .subFlags64 [5, 1],  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [6, 0]  -- %8
    ],
    term := .condBr (.flags .EQ 2) 4 [] 2 [0, 3, 6, 5] }

-- Block 2 (%0=x10, %1=x9, %2=x8, %3=x0)
@[expose] def makeMaps_e_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xffffffffffffff00#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .B8 false false 0  -- %6
    ],
    term := .condBr (.eqZero32 0) 1 [5, 6, 4, 3] 3 [6, 4, 3, 5] }

-- Block 3 (%0=x10, %1=x8, %2=x0, %3=x9)
@[expose] def makeMaps_e_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %4
      .store .B8 4 0,  -- effect
      .pure .trunc64to32 [3],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .add32 [1, 0],  -- %7
      .pure (.const64 0x7c#64) [],  -- %8
      .pure .add64 [6, 0],  -- %9
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [2]  -- %10
    ],
    term := .jump 1 [7, 10, 0, 8] }

-- Block 4 (no params)
@[expose] def makeMaps_e_ir_4 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def makeMaps_eIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [makeMaps_e_ir_0, makeMaps_e_ir_1, makeMaps_e_ir_2, makeMaps_e_ir_3, makeMaps_e_ir_4] }

private def makeMaps_eBlockOffs : List Nat := [0, 20, 32, 40, 56]

private def makeMaps_eChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], makeMaps_e_blkBytes_0), ([], makeMaps_e_blkBytes_1), ([], makeMaps_e_blkBytes_2), ([], makeMaps_e_blkBytes_3), ([], makeMaps_e_blkBytes_4)]

private def makeMaps_eTail : List (BitVec 8) := []

private theorem makeMaps_e_meta_ok :
    checkFnCertMeta makeMaps_eAtom makeMaps_eMachCFG makeMaps_eHints makeMaps_eIR makeMaps_eChunks makeMaps_eTail makeMaps_eBlockOffs = true := by
  decide +kernel

private theorem makeMaps_e_blk0_mach :
    checkFnMachBlockBytes makeMaps_eAtom.relocs makeMaps_e_blkBytes_0 makeMaps_e_blk_0 = true := by
  decide +kernel
private theorem makeMaps_e_blk0_lift :
    (liftFnBlockFast makeMaps_eBlockOffs makeMaps_eHints 0 makeMaps_e_blk_0 == some makeMaps_e_ir_0) = true := by
  decide +kernel
private theorem makeMaps_e_blk1_mach :
    checkFnMachBlockBytes makeMaps_eAtom.relocs makeMaps_e_blkBytes_1 makeMaps_e_blk_1 = true := by
  decide +kernel
private theorem makeMaps_e_blk1_lift :
    (liftFnBlockFast makeMaps_eBlockOffs makeMaps_eHints 1 makeMaps_e_blk_1 == some makeMaps_e_ir_1) = true := by
  decide +kernel
private theorem makeMaps_e_blk2_mach :
    checkFnMachBlockBytes makeMaps_eAtom.relocs makeMaps_e_blkBytes_2 makeMaps_e_blk_2 = true := by
  decide +kernel
private theorem makeMaps_e_blk2_lift :
    (liftFnBlockFast makeMaps_eBlockOffs makeMaps_eHints 2 makeMaps_e_blk_2 == some makeMaps_e_ir_2) = true := by
  decide +kernel
private theorem makeMaps_e_blk3_mach :
    checkFnMachBlockBytes makeMaps_eAtom.relocs makeMaps_e_blkBytes_3 makeMaps_e_blk_3 = true := by
  decide +kernel
private theorem makeMaps_e_blk3_lift :
    (liftFnBlockFast makeMaps_eBlockOffs makeMaps_eHints 3 makeMaps_e_blk_3 == some makeMaps_e_ir_3) = true := by
  decide +kernel
private theorem makeMaps_e_blk4_mach :
    checkFnMachBlockBytes makeMaps_eAtom.relocs makeMaps_e_blkBytes_4 makeMaps_e_blk_4 = true := by
  decide +kernel
private theorem makeMaps_e_blk4_lift :
    (liftFnBlockFast makeMaps_eBlockOffs makeMaps_eHints 4 makeMaps_e_blk_4 == some makeMaps_e_ir_4) = true := by
  decide +kernel

theorem makeMaps_e_decompiled :
    checkFnDecompiled makeMaps_eAtom makeMaps_eMachCFG makeMaps_eHints makeMaps_eIR = true :=
  checkFnDecompiled_of_perBlock makeMaps_eChunks makeMaps_eTail makeMaps_eBlockOffs makeMaps_e_meta_ok
    (.cons makeMaps_e_blk0_mach (.cons makeMaps_e_blk1_mach (.cons makeMaps_e_blk2_mach (.cons makeMaps_e_blk3_mach (.cons makeMaps_e_blk4_mach .nil)))))
    (.cons makeMaps_e_blk0_lift (.cons makeMaps_e_blk1_lift (.cons makeMaps_e_blk2_lift (.cons makeMaps_e_blk3_lift (.cons makeMaps_e_blk4_lift .nil)))))

theorem makeMaps_e_all64 : makeMaps_eHints.allBlockIn64 = true := by
  decide +kernel

theorem makeMaps_e_relocs_eq : makeMaps_eAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.makeMaps_e
