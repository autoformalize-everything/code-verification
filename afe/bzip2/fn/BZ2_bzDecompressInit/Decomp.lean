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
# Decompiled `LowIR` + Translation Certificate for `bzDecompressInit` (`.text.BZ2_bzDecompressInit`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzDecompressInit

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:default_bzallocAtomId (0 args -> 0 rets)
-- SymId 1: atom:default_bzfreeAtomId (0 args -> 0 rets)

private def bzDecompressInit_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x3f#8, 0x10#8, 0x00#8, 0x71#8, 0x20#8, 0x00#8, 0x80#8, 0x12#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x28#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def bzDecompressInit_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffd0#64) },
      { inst := .str .X64 (.gpr 21#5) (.Offset (.sp) 0x10#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 1#5) 4#12 false },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false }
    ],
    term := some { inst := .bCond .HI 0xa4#64 } }

private def bzDecompressInit_blkBytes_1 : List (BitVec 8) :=
  [0x15#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bzDecompressInit_blk_1 : FnMachBlock :=
  { startOff := 32,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0xa0#64 } }

private def bzDecompressInit_blkBytes_2 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x02#8, 0x2a#8, 0x5f#8, 0x04#8, 0x00#8, 0x71#8, 0xa8#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def bzDecompressInit_blk_2 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 2#5) 1#12 false }
    ],
    term := some { inst := .bCond .HI 0x94#64 } }

private def bzDecompressInit_blkBytes_3 : List (BitVec 8) :=
  [0xa8#8, 0x1e#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x01#8, 0x2a#8, 0x08#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzDecompressInit_blk_3 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x38#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x60#64 } }

private def bzDecompressInit_blkBytes_4 : List (BitVec 8) :=
  [0xa9#8, 0x22#8, 0x40#8, 0xf9#8, 0x69#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzDecompressInit_blk_4 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 9#5) 0x6c#64 } }

private def bzDecompressInit_blkBytes_5 : List (BitVec 8) :=
  [0xa0#8, 0x26#8, 0x40#8, 0xf9#8, 0x01#8, 0x52#8, 0x9f#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x40#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzDecompressInit_blk_5 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 21#5) 0x48#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xfa90#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .blr (.gpr 8#5), reloc := .blr 3 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x68#64 } }

private def bzDecompressInit_blkBytes_6 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x49#8, 0x01#8, 0x80#8, 0x52#8, 0x15#8, 0x01#8, 0x00#8, 0xf9#8, 0xa8#8, 0x1a#8, 0x00#8, 0xf9#8, 0x09#8, 0x09#8, 0x00#8, 0xb9#8, 0x1f#8, 0x11#8, 0x00#8, 0xf9#8, 0x1f#8, 0x75#8, 0x0c#8, 0xb9#8, 0xbf#8, 0xc2#8, 0x00#8, 0xf8#8, 0xbf#8, 0x42#8, 0x02#8, 0xf8#8, 0x14#8, 0xb1#8, 0x00#8, 0x39#8, 0x1f#8, 0x29#8, 0x06#8, 0xf9#8, 0x1f#8, 0x31#8, 0x06#8, 0xf9#8, 0x1f#8, 0x2d#8, 0x06#8, 0xf9#8, 0x1f#8, 0x4d#8, 0x06#8, 0x29#8]

@[expose] def bzDecompressInit_blk_6 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xa#16 0 },
      { inst := .str .X64 (.gpr 21#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 21#5) 0x30#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 8#5) 0x8#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 8#5) 0x20#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 8#5) 0xc74#64) },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 21#5) 0xc#64) },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 21#5) 0x24#64) },
      { inst := .str .B8 (.gpr 20#5) (.Offset (.gpr 8#5) 0x2c#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 8#5) 0xc50#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 8#5) 0xc60#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 8#5) 0xc58#64) },
      { inst := .stp .W32 (.xzr) (.gpr 19#5) (.Offset (.gpr 8#5) 0x30#64) }
    ],
    term := none }

private def bzDecompressInit_blkBytes_7 : List (BitVec 8) :=
  [0x0b#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzDecompressInit_blk_7 : FnMachBlock :=
  { startOff := 148,
    insts := [
    ],
    term := some { inst := .b 0x2c#64 } }

private def bzDecompressInit_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xa8#8, 0x1e#8, 0x00#8, 0xf9#8, 0xa9#8, 0x22#8, 0x40#8, 0xf9#8, 0xe9#8, 0xfc#8, 0xff#8, 0xb5#8]

@[expose] def bzDecompressInit_blk_8 : FnMachBlock :=
  { startOff := 152,
    insts := [
      { inst := .nop, reloc := .adrpAdd 0 (.atom default_bzallocAtomId 0) 0 (.gpr 8#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 21#5) 0x38#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 9#5) 0xffffffffffffff9c#64 } }

private def bzDecompressInit_blkBytes_9 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xa9#8, 0x22#8, 0x00#8, 0xf9#8, 0xe3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompressInit_blk_9 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .nop, reloc := .adrpAdd 1 (.atom default_bzfreeAtomId 0) 0 (.gpr 9#5) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.gpr 21#5) 0x40#64) }
    ],
    term := some { inst := .b 0xffffffffffffff8c#64 } }

private def bzDecompressInit_blkBytes_10 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzDecompressInit_blk_10 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x2#16 0 }
    ],
    term := none }

private def bzDecompressInit_blkBytes_11 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzDecompressInit_blk_11 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x30#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzDecompressInitMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom default_bzallocAtomId 0, 0, 0), (.atom default_bzfreeAtomId 0, 0, 0)],
    blocks := [bzDecompressInit_blk_0, bzDecompressInit_blk_1, bzDecompressInit_blk_2, bzDecompressInit_blk_3, bzDecompressInit_blk_4, bzDecompressInit_blk_5, bzDecompressInit_blk_6, bzDecompressInit_blk_7, bzDecompressInit_blk_8, bzDecompressInit_blk_9, bzDecompressInit_blk_10, bzDecompressInit_blk_11] }

@[expose] def bzDecompressInitHints : FnHints :=
  { layout := {
      frameSize := 48,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8, .slot 3 32 8, .slot 4 40 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 1#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
@[expose] def bzDecompressInit_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure (.const32 0x4#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1],  -- %8
      .pure (.const32 0xfffffffe#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure .zext32to64 [1]  -- %11
    ],
    term := .condBr (.flags .HI 3) 11 [1] 1 [7, 0, 9, 10] }

-- Block 1 (%0=x21, %1=x0, %2=x2, %3=x1)
@[expose] def bzDecompressInit_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 11 [2] 2 [1, 2, 3, 0] }

-- Block 2 (%0=x2, %1=x0, %2=x21, %3=x1)
@[expose] def bzDecompressInit_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .pure .trunc64to32 [4],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure .zext32to64 [4]  -- %11
    ],
    term := .condBr (.flags .HI 1) 11 [10] 3 [9, 8, 0] }

-- Block 3 (%0=x21, %1=x1, %2=x20)
@[expose] def bzDecompressInit_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .trunc64to32 [5],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure .zext32to64 [0],  -- %9
      .pure .zext32to64 [1]  -- %10
    ],
    term := .condBr (.eqZero64 5) 8 [10, 8, 1] 4 [10, 5, 8, 0] }

-- Block 4 (%0=x21, %1=x8, %2=x20, %3=x19)
@[expose] def bzDecompressInit_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0  -- %6
    ],
    term := .condBr (.eqZero64 0) 9 [6, 5, 4, 3] 5 [6, 5, 4, 3] }

-- Block 5 (%0=x21, %1=x8, %2=x20, %3=x19)
@[expose] def bzDecompressInit_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x48#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const32 0xfa90#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [1],  -- %9
      .pure .zext32to64 [1],  -- %10
      .callIndirect 9 [4, 1, 0] 1  -- %11
    ],
    term := .condBr (.eqZero64 0) 10 [] 6 [0, 11, 9, 8] }

-- Block 6 (%0=x0, %1=x21, %2=x20, %3=x19)
@[expose] def bzDecompressInit_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure (.const32 0xa#32) [],  -- %9
      .store .X64 4 8,  -- effect
      .pure (.const64 0x30#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .store .X64 0 6,  -- effect
      .pure (.const64 0x8#64) [],  -- %12
      .pure .add64 [7, 0],  -- %13
      .store .W32 0 4,  -- effect
      .pure (.const64 0x20#64) [],  -- %14
      .pure .add64 [9, 0],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .store .X64 1 0,  -- effect
      .pure (.const64 0xc74#64) [],  -- %17
      .pure .add64 [12, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .store .W32 1 0,  -- effect
      .pure (.const64 0xc#64) [],  -- %20
      .pure .add64 [19, 0],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .store .X64 1 0,  -- effect
      .pure (.const64 0x24#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .store .X64 1 0,  -- effect
      .pure (.const64 0x2c#64) [],  -- %26
      .pure .add64 [21, 0],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .store .B8 1 0,  -- effect
      .pure (.const64 0xc50#64) [],  -- %29
      .pure .add64 [24, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .store .X64 1 0,  -- effect
      .pure (.const64 0xc60#64) [],  -- %32
      .pure .add64 [27, 0],  -- %33
      .pure (.const64 0x0#64) [],  -- %34
      .store .X64 1 0,  -- effect
      .pure (.const64 0xc58#64) [],  -- %35
      .pure .add64 [30, 0],  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .store .X64 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure .trunc64to32 [36],  -- %40
      .pure .zext32to64 [0],  -- %41
      .pure (.shl64Imm 32) [0],  -- %42
      .pure .or64 [3, 0],  -- %43
      .pure (.const64 0x30#64) [],  -- %44
      .pure .add64 [39, 0],  -- %45
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [37]  -- %46
    ],
    term := .jump 7 [0] }

-- Block 7 (%0=x0)
@[expose] def bzDecompressInit_ir_7 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .jump 11 [0] }

-- Block 8 (%0=x21, %1=x20, %2=x19)
@[expose] def bzDecompressInit_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 0 0) [],  -- %3
      .pure (.const64 0x38#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .store .X64 0 2,  -- effect
      .pure (.const64 0x40#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0  -- %8
    ],
    term := .condBr (.neZero64 0) 5 [8, 5, 7, 6] 9 [8, 5, 7, 6] }

-- Block 9 (%0=x21, %1=x8, %2=x20, %3=x19)
@[expose] def bzDecompressInit_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 1 0) [],  -- %4
      .pure (.const64 0x40#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .store .X64 0 2  -- effect
    ],
    term := .jump 5 [6, 5, 4, 3] }

-- Block 10 (no params)
@[expose] def bzDecompressInit_ir_10 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffd#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 11 [0] }

-- Block 11 (%0=x0)
@[expose] def bzDecompressInit_ir_11 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def bzDecompressInitIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [bzDecompressInit_ir_0, bzDecompressInit_ir_1, bzDecompressInit_ir_2, bzDecompressInit_ir_3, bzDecompressInit_ir_4, bzDecompressInit_ir_5, bzDecompressInit_ir_6, bzDecompressInit_ir_7, bzDecompressInit_ir_8, bzDecompressInit_ir_9, bzDecompressInit_ir_10, bzDecompressInit_ir_11] }

private def bzDecompressInitBlockOffs : List Nat := [0, 32, 36, 48, 60, 68, 88, 148, 152, 172, 188, 192]

private def bzDecompressInitChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzDecompressInit_blkBytes_0), ([], bzDecompressInit_blkBytes_1), ([], bzDecompressInit_blkBytes_2), ([], bzDecompressInit_blkBytes_3), ([], bzDecompressInit_blkBytes_4), ([], bzDecompressInit_blkBytes_5), ([], bzDecompressInit_blkBytes_6), ([], bzDecompressInit_blkBytes_7), ([], bzDecompressInit_blkBytes_8), ([], bzDecompressInit_blkBytes_9), ([], bzDecompressInit_blkBytes_10), ([], bzDecompressInit_blkBytes_11)]

private def bzDecompressInitTail : List (BitVec 8) := []

private theorem bzDecompressInit_meta_ok :
    checkFnCertMeta bZ2_bzDecompressInitAtom bzDecompressInitMachCFG bzDecompressInitHints bzDecompressInitIR bzDecompressInitChunks bzDecompressInitTail bzDecompressInitBlockOffs = true := by
  decide +kernel

private theorem bzDecompressInit_blk0_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_0 bzDecompressInit_blk_0 = true := by
  decide +kernel
private theorem bzDecompressInit_blk0_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 0 bzDecompressInit_blk_0 == some bzDecompressInit_ir_0) = true := by
  decide +kernel
private theorem bzDecompressInit_blk1_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_1 bzDecompressInit_blk_1 = true := by
  decide +kernel
private theorem bzDecompressInit_blk1_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 1 bzDecompressInit_blk_1 == some bzDecompressInit_ir_1) = true := by
  decide +kernel
private theorem bzDecompressInit_blk2_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_2 bzDecompressInit_blk_2 = true := by
  decide +kernel
private theorem bzDecompressInit_blk2_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 2 bzDecompressInit_blk_2 == some bzDecompressInit_ir_2) = true := by
  decide +kernel
private theorem bzDecompressInit_blk3_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_3 bzDecompressInit_blk_3 = true := by
  decide +kernel
private theorem bzDecompressInit_blk3_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 3 bzDecompressInit_blk_3 == some bzDecompressInit_ir_3) = true := by
  decide +kernel
private theorem bzDecompressInit_blk4_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_4 bzDecompressInit_blk_4 = true := by
  decide +kernel
private theorem bzDecompressInit_blk4_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 4 bzDecompressInit_blk_4 == some bzDecompressInit_ir_4) = true := by
  decide +kernel
private theorem bzDecompressInit_blk5_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_5 bzDecompressInit_blk_5 = true := by
  decide +kernel
private theorem bzDecompressInit_blk5_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 5 bzDecompressInit_blk_5 == some bzDecompressInit_ir_5) = true := by
  decide +kernel
private theorem bzDecompressInit_blk6_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_6 bzDecompressInit_blk_6 = true := by
  decide +kernel
private theorem bzDecompressInit_blk6_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 6 bzDecompressInit_blk_6 == some bzDecompressInit_ir_6) = true := by
  decide +kernel
private theorem bzDecompressInit_blk7_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_7 bzDecompressInit_blk_7 = true := by
  decide +kernel
private theorem bzDecompressInit_blk7_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 7 bzDecompressInit_blk_7 == some bzDecompressInit_ir_7) = true := by
  decide +kernel
private theorem bzDecompressInit_blk8_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_8 bzDecompressInit_blk_8 = true := by
  decide +kernel
private theorem bzDecompressInit_blk8_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 8 bzDecompressInit_blk_8 == some bzDecompressInit_ir_8) = true := by
  decide +kernel
private theorem bzDecompressInit_blk9_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_9 bzDecompressInit_blk_9 = true := by
  decide +kernel
private theorem bzDecompressInit_blk9_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 9 bzDecompressInit_blk_9 == some bzDecompressInit_ir_9) = true := by
  decide +kernel
private theorem bzDecompressInit_blk10_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_10 bzDecompressInit_blk_10 = true := by
  decide +kernel
private theorem bzDecompressInit_blk10_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 10 bzDecompressInit_blk_10 == some bzDecompressInit_ir_10) = true := by
  decide +kernel
private theorem bzDecompressInit_blk11_mach :
    checkFnMachBlockBytes bZ2_bzDecompressInitAtom.relocs bzDecompressInit_blkBytes_11 bzDecompressInit_blk_11 = true := by
  decide +kernel
private theorem bzDecompressInit_blk11_lift :
    (liftFnBlockFast bzDecompressInitBlockOffs bzDecompressInitHints 11 bzDecompressInit_blk_11 == some bzDecompressInit_ir_11) = true := by
  decide +kernel

theorem bzDecompressInit_decompiled :
    checkFnDecompiled bZ2_bzDecompressInitAtom bzDecompressInitMachCFG bzDecompressInitHints bzDecompressInitIR = true :=
  checkFnDecompiled_of_perBlock bzDecompressInitChunks bzDecompressInitTail bzDecompressInitBlockOffs bzDecompressInit_meta_ok
    (.cons bzDecompressInit_blk0_mach (.cons bzDecompressInit_blk1_mach (.cons bzDecompressInit_blk2_mach (.cons bzDecompressInit_blk3_mach (.cons bzDecompressInit_blk4_mach (.cons bzDecompressInit_blk5_mach (.cons bzDecompressInit_blk6_mach (.cons bzDecompressInit_blk7_mach (.cons bzDecompressInit_blk8_mach (.cons bzDecompressInit_blk9_mach (.cons bzDecompressInit_blk10_mach (.cons bzDecompressInit_blk11_mach .nil))))))))))))
    (.cons bzDecompressInit_blk0_lift (.cons bzDecompressInit_blk1_lift (.cons bzDecompressInit_blk2_lift (.cons bzDecompressInit_blk3_lift (.cons bzDecompressInit_blk4_lift (.cons bzDecompressInit_blk5_lift (.cons bzDecompressInit_blk6_lift (.cons bzDecompressInit_blk7_lift (.cons bzDecompressInit_blk8_lift (.cons bzDecompressInit_blk9_lift (.cons bzDecompressInit_blk10_lift (.cons bzDecompressInit_blk11_lift .nil))))))))))))

theorem bzDecompressInit_all64 : bzDecompressInitHints.allBlockIn64 = true := by
  decide +kernel

theorem bzDecompressInit_relocs_eq : bZ2_bzDecompressInitAtom.relocs = [{ offset := 0x98, kind := .adrpHi21, target := .atom default_bzallocAtomId 0, addend := 0 }, { offset := 0x9c, kind := .addLo12, target := .atom default_bzallocAtomId 0, addend := 0 }, { offset := 0xac, kind := .adrpHi21, target := .atom default_bzfreeAtomId 0, addend := 0 }, { offset := 0xb0, kind := .addLo12, target := .atom default_bzfreeAtomId 0, addend := 0 }] := rfl

end Bzip2ProofLib.Decomp.BZ2_bzDecompressInit
