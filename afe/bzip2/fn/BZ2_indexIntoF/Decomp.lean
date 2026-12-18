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
# Decompiled `LowIR` + Translation Certificate for `indexIntoF` (`.text.BZ2_indexIntoF`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_indexIntoF

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

private def indexIntoF_blkBytes_0 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x00#8, 0x2a#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x09#8, 0x20#8, 0x80#8, 0x52#8]

@[expose] def indexIntoF_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x100#16 0 }
    ],
    term := none }

private def indexIntoF_blkBytes_1 : List (BitVec 8) :=
  [0x0a#8, 0x00#8, 0x09#8, 0x0b#8, 0x4a#8, 0x7d#8, 0x01#8, 0x13#8, 0x2b#8, 0xd8#8, 0x6a#8, 0xb8#8, 0x1f#8, 0x01#8, 0x0b#8, 0x6b#8, 0x49#8, 0xb1#8, 0x89#8, 0x1a#8, 0x00#8, 0xb0#8, 0x8a#8, 0x1a#8, 0x2a#8, 0x01#8, 0x00#8, 0x4b#8, 0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0x01#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def indexIntoF_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .bitfield .W32 .SBFM (.gpr 10#5) (.gpr 10#5) 1 31 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 1#5) (.gpr 10#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 11#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) .LT },
      { inst := .condSelect .W32 .CSEL (.gpr 0#5) (.gpr 0#5) (.gpr 10#5) .LT },
      { inst := .addSubShift .W32 .SUB (.gpr 10#5) (.gpr 9#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe0#64 } }

private def indexIntoF_blkBytes_2 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def indexIntoF_blk_2 : FnMachBlock :=
  { startOff := 48,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def indexIntoFMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [indexIntoF_blk_0, indexIntoF_blk_1, indexIntoF_blk_2] }

@[expose] def indexIntoFHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def indexIntoF_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %2
      .pure .trunc64to32 [2],  -- %3
      .pure .or32 [1, 0],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const32 0x100#32) [],  -- %8
      .pure .zext32to64 [1],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [6]  -- %11
    ],
    term := .jump 1 [2, 1, 10, 0] }

-- Block 1 (%0=x0, %1=x9, %2=x1, %3=x8)
@[expose] def indexIntoF_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure .add32 [1, 0],  -- %6
      .pure (.asr32Imm 1) [0],  -- %7
      .pure .sext32to64 [0],  -- %8
      .pure (.shl64Imm 2) [0],  -- %9
      .pure .add64 [7, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure .trunc64to32 [8],  -- %12
      .pure .sub32 [0, 1],  -- %13
      .pure .subFlags32 [1, 2],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.csel32 .LT) [8, 0, 1],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure (.csel32 .LT) [0, 10, 3],  -- %18
      .pure .sub32 [2, 0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .pure .zext32to64 [4],  -- %23
      .pure .zext32to64 [7],  -- %24
      .pure .zext32to64 [6]  -- %25
    ],
    term := .condBr (.flags .NE 3) 1 [2, 1, 23, 22] 2 [0] }

-- Block 2 (%0=x0)
@[expose] def indexIntoF_ir_2 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def indexIntoFIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [indexIntoF_ir_0, indexIntoF_ir_1, indexIntoF_ir_2] }

private def indexIntoFBlockOffs : List Nat := [0, 12, 48]

private def indexIntoFChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], indexIntoF_blkBytes_0), ([], indexIntoF_blkBytes_1), ([], indexIntoF_blkBytes_2)]

private def indexIntoFTail : List (BitVec 8) := []

private theorem indexIntoF_meta_ok :
    checkFnCertMeta bZ2_indexIntoFAtom indexIntoFMachCFG indexIntoFHints indexIntoFIR indexIntoFChunks indexIntoFTail indexIntoFBlockOffs = true := by
  decide +kernel

private theorem indexIntoF_blk0_mach :
    checkFnMachBlockBytes bZ2_indexIntoFAtom.relocs indexIntoF_blkBytes_0 indexIntoF_blk_0 = true := by
  decide +kernel
private theorem indexIntoF_blk0_lift :
    (liftFnBlockFast indexIntoFBlockOffs indexIntoFHints 0 indexIntoF_blk_0 == some indexIntoF_ir_0) = true := by
  decide +kernel
private theorem indexIntoF_blk1_mach :
    checkFnMachBlockBytes bZ2_indexIntoFAtom.relocs indexIntoF_blkBytes_1 indexIntoF_blk_1 = true := by
  decide +kernel
private theorem indexIntoF_blk1_lift :
    (liftFnBlockFast indexIntoFBlockOffs indexIntoFHints 1 indexIntoF_blk_1 == some indexIntoF_ir_1) = true := by
  decide +kernel
private theorem indexIntoF_blk2_mach :
    checkFnMachBlockBytes bZ2_indexIntoFAtom.relocs indexIntoF_blkBytes_2 indexIntoF_blk_2 = true := by
  decide +kernel
private theorem indexIntoF_blk2_lift :
    (liftFnBlockFast indexIntoFBlockOffs indexIntoFHints 2 indexIntoF_blk_2 == some indexIntoF_ir_2) = true := by
  decide +kernel

theorem indexIntoF_decompiled :
    checkFnDecompiled bZ2_indexIntoFAtom indexIntoFMachCFG indexIntoFHints indexIntoFIR = true :=
  checkFnDecompiled_of_perBlock indexIntoFChunks indexIntoFTail indexIntoFBlockOffs indexIntoF_meta_ok
    (.cons indexIntoF_blk0_mach (.cons indexIntoF_blk1_mach (.cons indexIntoF_blk2_mach .nil)))
    (.cons indexIntoF_blk0_lift (.cons indexIntoF_blk1_lift (.cons indexIntoF_blk2_lift .nil)))

theorem indexIntoF_all64 : indexIntoFHints.allBlockIn64 = true := by
  decide +kernel

theorem indexIntoF_relocs_eq : bZ2_indexIntoFAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.BZ2_indexIntoF
