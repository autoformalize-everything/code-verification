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
# Decompiled `LowIR` + Translation Certificate for `bzCompressEnd` (`.text.BZ2_bzCompressEnd`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzCompressEnd

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

private def bzCompressEnd_blkBytes_0 : List (BitVec 8) :=
  [0x60#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressEnd_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x2c#64 } }

private def bzCompressEnd_blkBytes_1 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0x14#8, 0x18#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressEnd_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 0#5) 0x30#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x10#64 } }

private def bzCompressEnd_blkBytes_2 : List (BitVec 8) :=
  [0x88#8, 0x02#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x00#8, 0xeb#8, 0xa0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzCompressEnd_blk_2 : FnMachBlock :=
  { startOff := 24,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 20#5) 0x0#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x14#64 } }

private def bzCompressEnd_blkBytes_3 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x12#8, 0x1a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzCompressEnd_blk_3 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0x68#64 } }

private def bzCompressEnd_blkBytes_4 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x12#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzCompressEnd_blk_4 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzCompressEnd_blkBytes_5 : List (BitVec 8) :=
  [0x81#8, 0x0e#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressEnd_blk_5 : FnMachBlock :=
  { startOff := 52,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

private def bzCompressEnd_blkBytes_6 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x44#8, 0xa9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8]

@[expose] def bzCompressEnd_blk_6 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .blr (.gpr 8#5), reloc := .blr 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := none }

private def bzCompressEnd_blkBytes_7 : List (BitVec 8) :=
  [0x81#8, 0x12#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressEnd_blk_7 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

private def bzCompressEnd_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x44#8, 0xa9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8]

@[expose] def bzCompressEnd_blk_8 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .blr (.gpr 8#5), reloc := .blr 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := none }

private def bzCompressEnd_blkBytes_9 : List (BitVec 8) :=
  [0x81#8, 0x16#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressEnd_blk_9 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

private def bzCompressEnd_blkBytes_10 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x44#8, 0xa9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8]

@[expose] def bzCompressEnd_blk_10 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .blr (.gpr 8#5), reloc := .blr 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := none }

private def bzCompressEnd_blkBytes_11 : List (BitVec 8) :=
  [0x09#8, 0x20#8, 0x44#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x01#8, 0x18#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x20#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x7f#8, 0x1a#8, 0x00#8, 0xf9#8]

@[expose] def bzCompressEnd_blk_11 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .ldp .W64 false (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 0#5) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .blr (.gpr 9#5), reloc := .blr 2 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 19#5) 0x30#64) }
    ],
    term := none }

private def bzCompressEnd_blkBytes_12 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzCompressEnd_blk_12 : FnMachBlock :=
  { startOff := 144,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzCompressEndMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [bzCompressEnd_blk_0, bzCompressEnd_blk_1, bzCompressEnd_blk_2, bzCompressEnd_blk_3, bzCompressEnd_blk_4, bzCompressEnd_blk_5, bzCompressEnd_blk_6, bzCompressEnd_blk_7, bzCompressEnd_blk_8, bzCompressEnd_blk_9, bzCompressEnd_blk_10, bzCompressEnd_blk_11, bzCompressEnd_blk_12] }

@[expose] def bzCompressEndHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def bzCompressEnd_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 4 [] 1 [0] }

-- Block 1 (%0=x0)
@[expose] def bzCompressEnd_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0  -- %3
    ],
    term := .condBr (.eqZero64 0) 3 [] 2 [0, 3] }

-- Block 2 (%0=x20, %1=x0)
@[expose] def bzCompressEnd_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .load .X64 false true 1,  -- %2
      .pure .sub64 [0, 1],  -- %3
      .pure .subFlags64 [1, 2]  -- %4
    ],
    term := .condBr (.flags .EQ 0) 5 [4, 3] 3 [] }

-- Block 3 (no params)
@[expose] def bzCompressEnd_ir_3 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 12 [0] }

-- Block 4 (no params)
@[expose] def bzCompressEnd_ir_4 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .ret [0] }

-- Block 5 (%0=x20, %1=x0)
@[expose] def bzCompressEnd_ir_5 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4]  -- %6
    ],
    term := .condBr (.eqZero64 2) 7 [6, 5, 0] 6 [5, 2, 0, 6] }

-- Block 6 (%0=x0, %1=x1, %2=x19, %3=x20)
@[expose] def bzCompressEnd_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .loadPair64 0,  -- %6..%7
      .callIndirect 1 [0, 6] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 6]  -- %9
    ],
    term := .jump 7 [6, 0, 7] }

-- Block 7 (%0=x20, %1=x0, %2=x19)
@[expose] def bzCompressEnd_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0  -- %5
    ],
    term := .condBr (.eqZero64 0) 9 [5, 4, 3] 8 [4, 0, 3, 5] }

-- Block 8 (%0=x0, %1=x1, %2=x19, %3=x20)
@[expose] def bzCompressEnd_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .loadPair64 0,  -- %6..%7
      .callIndirect 1 [0, 6] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 6]  -- %9
    ],
    term := .jump 9 [6, 0, 7] }

-- Block 9 (%0=x20, %1=x0, %2=x19)
@[expose] def bzCompressEnd_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0  -- %5
    ],
    term := .condBr (.eqZero64 0) 11 [4] 10 [4, 0, 3] }

-- Block 10 (%0=x0, %1=x1, %2=x19)
@[expose] def bzCompressEnd_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .loadPair64 0,  -- %5..%6
      .callIndirect 1 [0, 5] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5]  -- %8
    ],
    term := .jump 11 [0] }

-- Block 11 (%0=x0)
@[expose] def bzCompressEnd_ir_11 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .loadPair64 0,  -- %3..%4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x30#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 6],  -- %11
      .callIndirect 8 [0, 2] 0,  -- call (void)
      .pure (.const32 0x0#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure (.const64 0x30#64) [],  -- %15
      .pure .add64 [9, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .store .X64 1 0,  -- effect
      .pure .zext32to64 [3]  -- %18
    ],
    term := .jump 12 [0] }

-- Block 12 (%0=x0)
@[expose] def bzCompressEnd_ir_12 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def bzCompressEndIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := [bzCompressEnd_ir_0, bzCompressEnd_ir_1, bzCompressEnd_ir_2, bzCompressEnd_ir_3, bzCompressEnd_ir_4, bzCompressEnd_ir_5, bzCompressEnd_ir_6, bzCompressEnd_ir_7, bzCompressEnd_ir_8, bzCompressEnd_ir_9, bzCompressEnd_ir_10, bzCompressEnd_ir_11, bzCompressEnd_ir_12] }

private def bzCompressEndBlockOffs : List Nat := [0, 4, 24, 36, 44, 52, 64, 76, 84, 96, 104, 116, 144]

private def bzCompressEndChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzCompressEnd_blkBytes_0), ([], bzCompressEnd_blkBytes_1), ([], bzCompressEnd_blkBytes_2), ([], bzCompressEnd_blkBytes_3), ([], bzCompressEnd_blkBytes_4), ([], bzCompressEnd_blkBytes_5), ([], bzCompressEnd_blkBytes_6), ([], bzCompressEnd_blkBytes_7), ([], bzCompressEnd_blkBytes_8), ([], bzCompressEnd_blkBytes_9), ([], bzCompressEnd_blkBytes_10), ([], bzCompressEnd_blkBytes_11), ([], bzCompressEnd_blkBytes_12)]

private def bzCompressEndTail : List (BitVec 8) := []

private theorem bzCompressEnd_meta_ok :
    checkFnCertMeta bZ2_bzCompressEndAtom bzCompressEndMachCFG bzCompressEndHints bzCompressEndIR bzCompressEndChunks bzCompressEndTail bzCompressEndBlockOffs = true := by
  decide +kernel

private theorem bzCompressEnd_blk0_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_0 bzCompressEnd_blk_0 = true := by
  decide +kernel
private theorem bzCompressEnd_blk0_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 0 bzCompressEnd_blk_0 == some bzCompressEnd_ir_0) = true := by
  decide +kernel
private theorem bzCompressEnd_blk1_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_1 bzCompressEnd_blk_1 = true := by
  decide +kernel
private theorem bzCompressEnd_blk1_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 1 bzCompressEnd_blk_1 == some bzCompressEnd_ir_1) = true := by
  decide +kernel
private theorem bzCompressEnd_blk2_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_2 bzCompressEnd_blk_2 = true := by
  decide +kernel
private theorem bzCompressEnd_blk2_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 2 bzCompressEnd_blk_2 == some bzCompressEnd_ir_2) = true := by
  decide +kernel
private theorem bzCompressEnd_blk3_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_3 bzCompressEnd_blk_3 = true := by
  decide +kernel
private theorem bzCompressEnd_blk3_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 3 bzCompressEnd_blk_3 == some bzCompressEnd_ir_3) = true := by
  decide +kernel
private theorem bzCompressEnd_blk4_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_4 bzCompressEnd_blk_4 = true := by
  decide +kernel
private theorem bzCompressEnd_blk4_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 4 bzCompressEnd_blk_4 == some bzCompressEnd_ir_4) = true := by
  decide +kernel
private theorem bzCompressEnd_blk5_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_5 bzCompressEnd_blk_5 = true := by
  decide +kernel
private theorem bzCompressEnd_blk5_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 5 bzCompressEnd_blk_5 == some bzCompressEnd_ir_5) = true := by
  decide +kernel
private theorem bzCompressEnd_blk6_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_6 bzCompressEnd_blk_6 = true := by
  decide +kernel
private theorem bzCompressEnd_blk6_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 6 bzCompressEnd_blk_6 == some bzCompressEnd_ir_6) = true := by
  decide +kernel
private theorem bzCompressEnd_blk7_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_7 bzCompressEnd_blk_7 = true := by
  decide +kernel
private theorem bzCompressEnd_blk7_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 7 bzCompressEnd_blk_7 == some bzCompressEnd_ir_7) = true := by
  decide +kernel
private theorem bzCompressEnd_blk8_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_8 bzCompressEnd_blk_8 = true := by
  decide +kernel
private theorem bzCompressEnd_blk8_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 8 bzCompressEnd_blk_8 == some bzCompressEnd_ir_8) = true := by
  decide +kernel
private theorem bzCompressEnd_blk9_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_9 bzCompressEnd_blk_9 = true := by
  decide +kernel
private theorem bzCompressEnd_blk9_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 9 bzCompressEnd_blk_9 == some bzCompressEnd_ir_9) = true := by
  decide +kernel
private theorem bzCompressEnd_blk10_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_10 bzCompressEnd_blk_10 = true := by
  decide +kernel
private theorem bzCompressEnd_blk10_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 10 bzCompressEnd_blk_10 == some bzCompressEnd_ir_10) = true := by
  decide +kernel
private theorem bzCompressEnd_blk11_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_11 bzCompressEnd_blk_11 = true := by
  decide +kernel
private theorem bzCompressEnd_blk11_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 11 bzCompressEnd_blk_11 == some bzCompressEnd_ir_11) = true := by
  decide +kernel
private theorem bzCompressEnd_blk12_mach :
    checkFnMachBlockBytes bZ2_bzCompressEndAtom.relocs bzCompressEnd_blkBytes_12 bzCompressEnd_blk_12 = true := by
  decide +kernel
private theorem bzCompressEnd_blk12_lift :
    (liftFnBlockFast bzCompressEndBlockOffs bzCompressEndHints 12 bzCompressEnd_blk_12 == some bzCompressEnd_ir_12) = true := by
  decide +kernel

theorem bzCompressEnd_decompiled :
    checkFnDecompiled bZ2_bzCompressEndAtom bzCompressEndMachCFG bzCompressEndHints bzCompressEndIR = true :=
  checkFnDecompiled_of_perBlock bzCompressEndChunks bzCompressEndTail bzCompressEndBlockOffs bzCompressEnd_meta_ok
    (.cons bzCompressEnd_blk0_mach (.cons bzCompressEnd_blk1_mach (.cons bzCompressEnd_blk2_mach (.cons bzCompressEnd_blk3_mach (.cons bzCompressEnd_blk4_mach (.cons bzCompressEnd_blk5_mach (.cons bzCompressEnd_blk6_mach (.cons bzCompressEnd_blk7_mach (.cons bzCompressEnd_blk8_mach (.cons bzCompressEnd_blk9_mach (.cons bzCompressEnd_blk10_mach (.cons bzCompressEnd_blk11_mach (.cons bzCompressEnd_blk12_mach .nil)))))))))))))
    (.cons bzCompressEnd_blk0_lift (.cons bzCompressEnd_blk1_lift (.cons bzCompressEnd_blk2_lift (.cons bzCompressEnd_blk3_lift (.cons bzCompressEnd_blk4_lift (.cons bzCompressEnd_blk5_lift (.cons bzCompressEnd_blk6_lift (.cons bzCompressEnd_blk7_lift (.cons bzCompressEnd_blk8_lift (.cons bzCompressEnd_blk9_lift (.cons bzCompressEnd_blk10_lift (.cons bzCompressEnd_blk11_lift (.cons bzCompressEnd_blk12_lift .nil)))))))))))))

theorem bzCompressEnd_all64 : bzCompressEndHints.allBlockIn64 = true := by
  decide +kernel

theorem bzCompressEnd_relocs_eq : bZ2_bzCompressEndAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.BZ2_bzCompressEnd
