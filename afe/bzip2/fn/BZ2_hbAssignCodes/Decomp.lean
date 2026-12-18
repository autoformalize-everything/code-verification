/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Huffman

/-!
# Decompiled `LowIR` + Translation Certificate for `hbAssignCodes` (`.text.BZ2_hbAssignCodes`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_hbAssignCodes

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Huffman

private def hbAssignCodes_blkBytes_0 : List (BitVec 8) :=
  [0x5f#8, 0x00#8, 0x03#8, 0x6b#8, 0x4d#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def hbAssignCodes_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 3#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x8#64 } }

private def hbAssignCodes_blkBytes_1 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def hbAssignCodes_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def hbAssignCodes_blkBytes_2 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe9#8, 0x03#8, 0x04#8, 0x2a#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbAssignCodes_blk_2 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 4#5) .LSL 0 }
    ],
    term := some { inst := .b 0x14#64 } }

private def hbAssignCodes_blkBytes_3 : List (BitVec 8) :=
  [0x08#8, 0x79#8, 0x1f#8, 0x53#8, 0x5f#8, 0x00#8, 0x03#8, 0x6b#8, 0x42#8, 0x04#8, 0x00#8, 0x11#8, 0x20#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbAssignCodes_blk_3 : FnMachBlock :=
  { startOff := 24,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 31 30 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 2#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffe4#64 } }

private def hbAssignCodes_blkBytes_4 : List (BitVec 8) :=
  [0x9f#8, 0x04#8, 0x00#8, 0x71#8, 0x6b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbAssignCodes_blk_4 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 4#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffec#64 } }

private def hbAssignCodes_blkBytes_5 : List (BitVec 8) :=
  [0xea#8, 0x03#8, 0x09#8, 0xaa#8, 0xeb#8, 0x03#8, 0x01#8, 0xaa#8, 0xec#8, 0x03#8, 0x00#8, 0xaa#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbAssignCodes_blk_5 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 11#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def hbAssignCodes_blkBytes_6 : List (BitVec 8) :=
  [0x4a#8, 0x05#8, 0x00#8, 0xf1#8, 0x8c#8, 0x11#8, 0x00#8, 0x91#8, 0x80#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def hbAssignCodes_blk_6 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 12#5) (.gpr 12#5) 4#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffd0#64 } }

private def hbAssignCodes_blkBytes_7 : List (BitVec 8) :=
  [0x6d#8, 0x15#8, 0x40#8, 0x38#8, 0x5f#8, 0x00#8, 0x0d#8, 0x6b#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbAssignCodes_blk_7 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 11#5) 0x1#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def hbAssignCodes_blkBytes_8 : List (BitVec 8) :=
  [0x88#8, 0x01#8, 0x00#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xf8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def hbAssignCodes_blk_8 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffe0#64 } }

@[expose] def hbAssignCodesMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [hbAssignCodes_blk_0, hbAssignCodes_blk_1, hbAssignCodes_blk_2, hbAssignCodes_blk_3, hbAssignCodes_blk_4, hbAssignCodes_blk_5, hbAssignCodes_blk_6, hbAssignCodes_blk_7, hbAssignCodes_blk_8] }

@[expose] def hbAssignCodesHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4)
@[expose] def hbAssignCodes_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %5
      .pure .trunc64to32 [2],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .LE 0) 2 [4, 6, 5, 7, 8] 1 [] }

-- Block 1 (no params)
@[expose] def hbAssignCodes_ir_1 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 2 (%0=x4, %1=x2, %2=x3, %3=x1, %4=x0)
@[expose] def hbAssignCodes_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [8],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .zext32to64 [1]  -- %12
    ],
    term := .jump 4 [12, 1, 11, 10, 0, 9, 8] }

-- Block 3 (%0=x8, %1=x2, %2=x3, %3=x4, %4=x9, %5=x1, %6=x0)
@[expose] def hbAssignCodes_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.shl32Imm 1) [0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .zext32to64 [7],  -- %16
      .pure .zext32to64 [1]  -- %17
    ],
    term := .condBr (.flags .EQ 5) 1 [] 4 [14, 1, 0, 15, 13, 12, 11] }

-- Block 4 (%0=x4, %1=x8, %2=x2, %3=x3, %4=x9, %5=x1, %6=x0)
@[expose] def hbAssignCodes_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .LT 0) 3 [9, 8, 7, 10, 6, 5, 4] 5 [6, 5, 4, 8, 9, 7, 10] }

-- Block 5 (%0=x9, %1=x1, %2=x0, %3=x2, %4=x8, %5=x3, %6=x4)
@[expose] def hbAssignCodes_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9]  -- %12
    ],
    term := .jump 7 [2, 9, 4, 0, 8, 7, 6, 12, 11, 10] }

-- Block 6 (%0=x10, %1=x12, %2=x8, %3=x2, %4=x3, %5=x11, %6=x4, %7=x9, %8=x1, %9=x0)
@[expose] def hbAssignCodes_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %10
      .pure .sub64 [10, 0],  -- %11
      .pure .subFlags64 [11, 1],  -- %12
      .pure (.const64 0x4#64) [],  -- %13
      .pure .add64 [12, 0]  -- %14
    ],
    term := .condBr (.flags .EQ 2) 3 [12, 11, 10, 8, 7, 6, 5] 7 [9, 11, 3, 0, 12, 10, 8, 7, 6, 5] }

-- Block 7 (%0=x11, %1=x2, %2=x10, %3=x12, %4=x8, %5=x3, %6=x4, %7=x9, %8=x1, %9=x0)
@[expose] def hbAssignCodes_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .B8 false false 11,  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [0, 1],  -- %14
      .pure .subFlags32 [1, 2]  -- %15
    ],
    term := .condBr (.flags .NE 0) 6 [13, 12, 11, 14, 10, 4, 9, 8, 7, 6] 8 [12, 11, 13, 14, 10, 4, 9, 8, 7, 6] }

-- Block 8 (%0=x12, %1=x8, %2=x10, %3=x2, %4=x3, %5=x11, %6=x4, %7=x9, %8=x1, %9=x0)
@[expose] def hbAssignCodes_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %10
      .store .W32 10 0,  -- effect
      .pure .trunc64to32 [9],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 6 [12, 14, 0, 11, 10, 9, 8, 7, 6, 5] }

@[expose] def hbAssignCodesIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [hbAssignCodes_ir_0, hbAssignCodes_ir_1, hbAssignCodes_ir_2, hbAssignCodes_ir_3, hbAssignCodes_ir_4, hbAssignCodes_ir_5, hbAssignCodes_ir_6, hbAssignCodes_ir_7, hbAssignCodes_ir_8] }

private def hbAssignCodesBlockOffs : List Nat := [0, 8, 12, 24, 40, 48, 64, 76, 88]

private def hbAssignCodesChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], hbAssignCodes_blkBytes_0), ([], hbAssignCodes_blkBytes_1), ([], hbAssignCodes_blkBytes_2), ([], hbAssignCodes_blkBytes_3), ([], hbAssignCodes_blkBytes_4), ([], hbAssignCodes_blkBytes_5), ([], hbAssignCodes_blkBytes_6), ([], hbAssignCodes_blkBytes_7), ([], hbAssignCodes_blkBytes_8)]

private def hbAssignCodesTail : List (BitVec 8) := []

private theorem hbAssignCodes_meta_ok :
    checkFnCertMeta bZ2_hbAssignCodesAtom hbAssignCodesMachCFG hbAssignCodesHints hbAssignCodesIR hbAssignCodesChunks hbAssignCodesTail hbAssignCodesBlockOffs = true := by
  decide +kernel

private theorem hbAssignCodes_blk0_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_0 hbAssignCodes_blk_0 = true := by
  decide +kernel
private theorem hbAssignCodes_blk0_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 0 hbAssignCodes_blk_0 == some hbAssignCodes_ir_0) = true := by
  decide +kernel
private theorem hbAssignCodes_blk1_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_1 hbAssignCodes_blk_1 = true := by
  decide +kernel
private theorem hbAssignCodes_blk1_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 1 hbAssignCodes_blk_1 == some hbAssignCodes_ir_1) = true := by
  decide +kernel
private theorem hbAssignCodes_blk2_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_2 hbAssignCodes_blk_2 = true := by
  decide +kernel
private theorem hbAssignCodes_blk2_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 2 hbAssignCodes_blk_2 == some hbAssignCodes_ir_2) = true := by
  decide +kernel
private theorem hbAssignCodes_blk3_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_3 hbAssignCodes_blk_3 = true := by
  decide +kernel
private theorem hbAssignCodes_blk3_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 3 hbAssignCodes_blk_3 == some hbAssignCodes_ir_3) = true := by
  decide +kernel
private theorem hbAssignCodes_blk4_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_4 hbAssignCodes_blk_4 = true := by
  decide +kernel
private theorem hbAssignCodes_blk4_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 4 hbAssignCodes_blk_4 == some hbAssignCodes_ir_4) = true := by
  decide +kernel
private theorem hbAssignCodes_blk5_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_5 hbAssignCodes_blk_5 = true := by
  decide +kernel
private theorem hbAssignCodes_blk5_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 5 hbAssignCodes_blk_5 == some hbAssignCodes_ir_5) = true := by
  decide +kernel
private theorem hbAssignCodes_blk6_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_6 hbAssignCodes_blk_6 = true := by
  decide +kernel
private theorem hbAssignCodes_blk6_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 6 hbAssignCodes_blk_6 == some hbAssignCodes_ir_6) = true := by
  decide +kernel
private theorem hbAssignCodes_blk7_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_7 hbAssignCodes_blk_7 = true := by
  decide +kernel
private theorem hbAssignCodes_blk7_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 7 hbAssignCodes_blk_7 == some hbAssignCodes_ir_7) = true := by
  decide +kernel
private theorem hbAssignCodes_blk8_mach :
    checkFnMachBlockBytes bZ2_hbAssignCodesAtom.relocs hbAssignCodes_blkBytes_8 hbAssignCodes_blk_8 = true := by
  decide +kernel
private theorem hbAssignCodes_blk8_lift :
    (liftFnBlockFast hbAssignCodesBlockOffs hbAssignCodesHints 8 hbAssignCodes_blk_8 == some hbAssignCodes_ir_8) = true := by
  decide +kernel

theorem hbAssignCodes_decompiled :
    checkFnDecompiled bZ2_hbAssignCodesAtom hbAssignCodesMachCFG hbAssignCodesHints hbAssignCodesIR = true :=
  checkFnDecompiled_of_perBlock hbAssignCodesChunks hbAssignCodesTail hbAssignCodesBlockOffs hbAssignCodes_meta_ok
    (.cons hbAssignCodes_blk0_mach (.cons hbAssignCodes_blk1_mach (.cons hbAssignCodes_blk2_mach (.cons hbAssignCodes_blk3_mach (.cons hbAssignCodes_blk4_mach (.cons hbAssignCodes_blk5_mach (.cons hbAssignCodes_blk6_mach (.cons hbAssignCodes_blk7_mach (.cons hbAssignCodes_blk8_mach .nil)))))))))
    (.cons hbAssignCodes_blk0_lift (.cons hbAssignCodes_blk1_lift (.cons hbAssignCodes_blk2_lift (.cons hbAssignCodes_blk3_lift (.cons hbAssignCodes_blk4_lift (.cons hbAssignCodes_blk5_lift (.cons hbAssignCodes_blk6_lift (.cons hbAssignCodes_blk7_lift (.cons hbAssignCodes_blk8_lift .nil)))))))))

theorem hbAssignCodes_all64 : hbAssignCodesHints.allBlockIn64 = true := by
  decide +kernel

theorem hbAssignCodes_relocs_eq : bZ2_hbAssignCodesAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.BZ2_hbAssignCodes
