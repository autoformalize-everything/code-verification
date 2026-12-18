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
# Decompiled `LowIR` + Translation Certificate for `bzReadGetUnused` (`.text.BZ2_bzReadGetUnused`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzReadGetUnused

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

private def bzReadGetUnused_blkBytes_0 : List (BitVec 8) :=
  [0xc1#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzReadGetUnused_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x38#64 } }

private def bzReadGetUnused_blkBytes_1 : List (BitVec 8) :=
  [0x28#8, 0xe8#8, 0x53#8, 0xb9#8, 0x1f#8, 0x11#8, 0x00#8, 0x71#8, 0xe1#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzReadGetUnused_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 1#5) 0x13e8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0x3c#64 } }

private def bzReadGetUnused_blkBytes_2 : List (BitVec 8) :=
  [0x82#8, 0x02#8, 0x00#8, 0xb4#8]

@[expose] def bzReadGetUnused_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x50#64 } }

private def bzReadGetUnused_blkBytes_3 : List (BitVec 8) :=
  [0x63#8, 0x02#8, 0x00#8, 0xb4#8]

@[expose] def bzReadGetUnused_blk_3 : FnMachBlock :=
  { startOff := 20,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 3#5) 0x4c#64 } }

private def bzReadGetUnused_blkBytes_4 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadGetUnused_blk_4 : FnMachBlock :=
  { startOff := 24,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x8#64 } }

private def bzReadGetUnused_blkBytes_5 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzReadGetUnused_blk_5 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzReadGetUnused_blkBytes_6 : List (BitVec 8) :=
  [0x28#8, 0xa0#8, 0x53#8, 0xb9#8, 0x29#8, 0xcc#8, 0x49#8, 0xf9#8, 0x3f#8, 0xe8#8, 0x13#8, 0xb9#8, 0x68#8, 0x00#8, 0x00#8, 0xb9#8, 0x49#8, 0x00#8, 0x00#8, 0xf9#8]

@[expose] def bzReadGetUnused_blk_6 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 1#5) 0x13a0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0x1398#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 1#5) 0x13e8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 3#5) 0x0#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.gpr 2#5) 0x0#64) }
    ],
    term := none }

private def bzReadGetUnused_blkBytes_7 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzReadGetUnused_blk_7 : FnMachBlock :=
  { startOff := 52,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzReadGetUnused_blkBytes_8 : List (BitVec 8) :=
  [0xe0#8, 0xff#8, 0xff#8, 0xb4#8]

@[expose] def bzReadGetUnused_blk_8 : FnMachBlock :=
  { startOff := 56,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xfffffffffffffffc#64 } }

private def bzReadGetUnused_blkBytes_9 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzReadGetUnused_blk_9 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzReadGetUnused_blkBytes_10 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadGetUnused_blk_10 : FnMachBlock :=
  { startOff := 72,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def bzReadGetUnused_blkBytes_11 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzReadGetUnused_blk_11 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzReadGetUnused_blkBytes_12 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x28#8, 0xe8#8, 0x13#8, 0xb9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzReadGetUnused_blk_12 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 1#5) 0x13e8#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzReadGetUnused_blkBytes_13 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadGetUnused_blk_13 : FnMachBlock :=
  { startOff := 96,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def bzReadGetUnused_blkBytes_14 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzReadGetUnused_blk_14 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzReadGetUnused_blkBytes_15 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0x28#8, 0xe8#8, 0x13#8, 0xb9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzReadGetUnused_blk_15 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 1#5) 0x13e8#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzReadGetUnusedMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [bzReadGetUnused_blk_0, bzReadGetUnused_blk_1, bzReadGetUnused_blk_2, bzReadGetUnused_blk_3, bzReadGetUnused_blk_4, bzReadGetUnused_blk_5, bzReadGetUnused_blk_6, bzReadGetUnused_blk_7, bzReadGetUnused_blk_8, bzReadGetUnused_blk_9, bzReadGetUnused_blk_10, bzReadGetUnused_blk_11, bzReadGetUnused_blk_12, bzReadGetUnused_blk_13, bzReadGetUnused_blk_14, bzReadGetUnused_blk_15] }

@[expose] def bzReadGetUnusedHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def bzReadGetUnused_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 8 [3] 1 [2, 3, 1, 0] }

-- Block 1 (%0=x1, %1=x0, %2=x2, %3=x3)
@[expose] def bzReadGetUnused_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure (.const32 0x4#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 10 [8, 9] 2 [7, 8, 6, 9] }

-- Block 2 (%0=x2, %1=x0, %2=x3, %3=x1)
@[expose] def bzReadGetUnused_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 13 [2, 0] 3 [1, 2, 0, 3] }

-- Block 3 (%0=x3, %1=x0, %2=x1, %3=x2)
@[expose] def bzReadGetUnused_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 13 [2, 1] 4 [2, 1, 3, 0] }

-- Block 4 (%0=x0, %1=x1, %2=x3, %3=x2)
@[expose] def bzReadGetUnused_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 6 [2, 1, 0] 5 [3, 2, 1, 0] }

-- Block 5 (%0=x0, %1=x1, %2=x3, %3=x2)
@[expose] def bzReadGetUnused_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .store .W32 4 0  -- effect
    ],
    term := .jump 6 [3, 2, 1] }

-- Block 6 (%0=x1, %1=x3, %2=x2)
@[expose] def bzReadGetUnused_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13a0#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const64 0x1398#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0x13e8#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .store .W32 1 0,  -- effect
      .store .W32 10 6,  -- effect
      .store .X64 9 3  -- effect
    ],
    term := .jump 7 [] }

-- Block 7 (no params)
@[expose] def bzReadGetUnused_ir_7 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 8 (%0=x0)
@[expose] def bzReadGetUnused_ir_8 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 7 [] 9 [0] }

-- Block 9 (%0=x0)
@[expose] def bzReadGetUnused_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %1
      .store .W32 1 0  -- effect
    ],
    term := .ret [] }

-- Block 10 (%0=x0, %1=x1)
@[expose] def bzReadGetUnused_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 12 [0] 11 [1, 0] }

-- Block 11 (%0=x0, %1=x1)
@[expose] def bzReadGetUnused_ir_11 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 12 [1] }

-- Block 12 (%0=x1)
@[expose] def bzReadGetUnused_ir_12 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %1
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .store .W32 0 2  -- effect
    ],
    term := .ret [] }

-- Block 13 (%0=x0, %1=x1)
@[expose] def bzReadGetUnused_ir_13 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 15 [0] 14 [1, 0] }

-- Block 14 (%0=x0, %1=x1)
@[expose] def bzReadGetUnused_ir_14 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 15 [1] }

-- Block 15 (%0=x1)
@[expose] def bzReadGetUnused_ir_15 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %1
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .store .W32 0 2  -- effect
    ],
    term := .ret [] }

@[expose] def bzReadGetUnusedIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [bzReadGetUnused_ir_0, bzReadGetUnused_ir_1, bzReadGetUnused_ir_2, bzReadGetUnused_ir_3, bzReadGetUnused_ir_4, bzReadGetUnused_ir_5, bzReadGetUnused_ir_6, bzReadGetUnused_ir_7, bzReadGetUnused_ir_8, bzReadGetUnused_ir_9, bzReadGetUnused_ir_10, bzReadGetUnused_ir_11, bzReadGetUnused_ir_12, bzReadGetUnused_ir_13, bzReadGetUnused_ir_14, bzReadGetUnused_ir_15] }

private def bzReadGetUnusedBlockOffs : List Nat := [0, 4, 16, 20, 24, 28, 32, 52, 56, 60, 72, 76, 84, 96, 100, 108]

private def bzReadGetUnusedChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzReadGetUnused_blkBytes_0), ([], bzReadGetUnused_blkBytes_1), ([], bzReadGetUnused_blkBytes_2), ([], bzReadGetUnused_blkBytes_3), ([], bzReadGetUnused_blkBytes_4), ([], bzReadGetUnused_blkBytes_5), ([], bzReadGetUnused_blkBytes_6), ([], bzReadGetUnused_blkBytes_7), ([], bzReadGetUnused_blkBytes_8), ([], bzReadGetUnused_blkBytes_9), ([], bzReadGetUnused_blkBytes_10), ([], bzReadGetUnused_blkBytes_11), ([], bzReadGetUnused_blkBytes_12), ([], bzReadGetUnused_blkBytes_13), ([], bzReadGetUnused_blkBytes_14), ([], bzReadGetUnused_blkBytes_15)]

private def bzReadGetUnusedTail : List (BitVec 8) := []

private theorem bzReadGetUnused_meta_ok :
    checkFnCertMeta bZ2_bzReadGetUnusedAtom bzReadGetUnusedMachCFG bzReadGetUnusedHints bzReadGetUnusedIR bzReadGetUnusedChunks bzReadGetUnusedTail bzReadGetUnusedBlockOffs = true := by
  decide +kernel

private theorem bzReadGetUnused_blk0_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_0 bzReadGetUnused_blk_0 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk0_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 0 bzReadGetUnused_blk_0 == some bzReadGetUnused_ir_0) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk1_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_1 bzReadGetUnused_blk_1 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk1_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 1 bzReadGetUnused_blk_1 == some bzReadGetUnused_ir_1) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk2_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_2 bzReadGetUnused_blk_2 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk2_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 2 bzReadGetUnused_blk_2 == some bzReadGetUnused_ir_2) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk3_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_3 bzReadGetUnused_blk_3 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk3_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 3 bzReadGetUnused_blk_3 == some bzReadGetUnused_ir_3) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk4_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_4 bzReadGetUnused_blk_4 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk4_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 4 bzReadGetUnused_blk_4 == some bzReadGetUnused_ir_4) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk5_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_5 bzReadGetUnused_blk_5 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk5_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 5 bzReadGetUnused_blk_5 == some bzReadGetUnused_ir_5) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk6_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_6 bzReadGetUnused_blk_6 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk6_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 6 bzReadGetUnused_blk_6 == some bzReadGetUnused_ir_6) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk7_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_7 bzReadGetUnused_blk_7 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk7_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 7 bzReadGetUnused_blk_7 == some bzReadGetUnused_ir_7) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk8_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_8 bzReadGetUnused_blk_8 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk8_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 8 bzReadGetUnused_blk_8 == some bzReadGetUnused_ir_8) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk9_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_9 bzReadGetUnused_blk_9 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk9_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 9 bzReadGetUnused_blk_9 == some bzReadGetUnused_ir_9) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk10_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_10 bzReadGetUnused_blk_10 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk10_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 10 bzReadGetUnused_blk_10 == some bzReadGetUnused_ir_10) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk11_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_11 bzReadGetUnused_blk_11 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk11_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 11 bzReadGetUnused_blk_11 == some bzReadGetUnused_ir_11) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk12_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_12 bzReadGetUnused_blk_12 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk12_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 12 bzReadGetUnused_blk_12 == some bzReadGetUnused_ir_12) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk13_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_13 bzReadGetUnused_blk_13 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk13_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 13 bzReadGetUnused_blk_13 == some bzReadGetUnused_ir_13) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk14_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_14 bzReadGetUnused_blk_14 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk14_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 14 bzReadGetUnused_blk_14 == some bzReadGetUnused_ir_14) = true := by
  decide +kernel
private theorem bzReadGetUnused_blk15_mach :
    checkFnMachBlockBytes bZ2_bzReadGetUnusedAtom.relocs bzReadGetUnused_blkBytes_15 bzReadGetUnused_blk_15 = true := by
  decide +kernel
private theorem bzReadGetUnused_blk15_lift :
    (liftFnBlockFast bzReadGetUnusedBlockOffs bzReadGetUnusedHints 15 bzReadGetUnused_blk_15 == some bzReadGetUnused_ir_15) = true := by
  decide +kernel

theorem bzReadGetUnused_decompiled :
    checkFnDecompiled bZ2_bzReadGetUnusedAtom bzReadGetUnusedMachCFG bzReadGetUnusedHints bzReadGetUnusedIR = true :=
  checkFnDecompiled_of_perBlock bzReadGetUnusedChunks bzReadGetUnusedTail bzReadGetUnusedBlockOffs bzReadGetUnused_meta_ok
    (.cons bzReadGetUnused_blk0_mach (.cons bzReadGetUnused_blk1_mach (.cons bzReadGetUnused_blk2_mach (.cons bzReadGetUnused_blk3_mach (.cons bzReadGetUnused_blk4_mach (.cons bzReadGetUnused_blk5_mach (.cons bzReadGetUnused_blk6_mach (.cons bzReadGetUnused_blk7_mach (.cons bzReadGetUnused_blk8_mach (.cons bzReadGetUnused_blk9_mach (.cons bzReadGetUnused_blk10_mach (.cons bzReadGetUnused_blk11_mach (.cons bzReadGetUnused_blk12_mach (.cons bzReadGetUnused_blk13_mach (.cons bzReadGetUnused_blk14_mach (.cons bzReadGetUnused_blk15_mach .nil))))))))))))))))
    (.cons bzReadGetUnused_blk0_lift (.cons bzReadGetUnused_blk1_lift (.cons bzReadGetUnused_blk2_lift (.cons bzReadGetUnused_blk3_lift (.cons bzReadGetUnused_blk4_lift (.cons bzReadGetUnused_blk5_lift (.cons bzReadGetUnused_blk6_lift (.cons bzReadGetUnused_blk7_lift (.cons bzReadGetUnused_blk8_lift (.cons bzReadGetUnused_blk9_lift (.cons bzReadGetUnused_blk10_lift (.cons bzReadGetUnused_blk11_lift (.cons bzReadGetUnused_blk12_lift (.cons bzReadGetUnused_blk13_lift (.cons bzReadGetUnused_blk14_lift (.cons bzReadGetUnused_blk15_lift .nil))))))))))))))))

theorem bzReadGetUnused_all64 : bzReadGetUnusedHints.allBlockIn64 = true := by
  decide +kernel

theorem bzReadGetUnused_relocs_eq : bZ2_bzReadGetUnusedAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.BZ2_bzReadGetUnused
