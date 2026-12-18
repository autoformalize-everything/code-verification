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
# Decompiled `LowIR` + Translation Certificate for `bzBuffToBuffCompress` (`.text.BZ2_bzBuffToBuffCompress`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzBuffToBuffCompress

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzCompress (2 args -> 1 rets)
-- SymId 1: BZ2_bzCompressEnd (1 args -> 1 rets)
-- SymId 2: BZ2_bzCompressInit (4 args -> 1 rets)

private def bzBuffToBuffCompress_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x02#8, 0xd1#8, 0xf6#8, 0x57#8, 0x06#8, 0xa9#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xdf#8, 0xe8#8, 0x03#8, 0x71#8, 0x20#8, 0x00#8, 0x80#8, 0x12#8, 0xfd#8, 0x7b#8, 0x05#8, 0xa9#8, 0xfd#8, 0x43#8, 0x01#8, 0x91#8, 0xf4#8, 0x4f#8, 0x07#8, 0xa9#8, 0xc8#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffCompress_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 128#12 false },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x60#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 6#5) 250#12 false },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 80#12 false },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x70#64) }
    ],
    term := some { inst := .bCond .HI 0xb8#64 } }

private def bzBuffToBuffCompress_blkBytes_1 : List (BitVec 8) :=
  [0xbf#8, 0x10#8, 0x00#8, 0x71#8, 0x88#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffCompress_blk_1 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 4#12 false }
    ],
    term := some { inst := .bCond .HI 0xb0#64 } }

private def bzBuffToBuffCompress_blkBytes_2 : List (BitVec 8) :=
  [0x76#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bzBuffToBuffCompress_blk_2 : FnMachBlock :=
  { startOff := 44,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0xac#64 } }

private def bzBuffToBuffCompress_blkBytes_3 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x21#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bzBuffToBuffCompress_blk_3 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xa4#64 } }

private def bzBuffToBuffCompress_blkBytes_4 : List (BitVec 8) :=
  [0xf5#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def bzBuffToBuffCompress_blk_4 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x9c#64 } }

private def bzBuffToBuffCompress_blkBytes_5 : List (BitVec 8) :=
  [0x88#8, 0x28#8, 0x00#8, 0x51#8, 0x1f#8, 0x25#8, 0x00#8, 0x31#8, 0x83#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffCompress_blk_5 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 4#5) 10#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 9#12 false }
    ],
    term := some { inst := .bCond .CC 0x90#64 } }

private def bzBuffToBuffCompress_blkBytes_6 : List (BitVec 8) :=
  [0xdf#8, 0x00#8, 0x00#8, 0x71#8, 0xc8#8, 0x03#8, 0x80#8, 0x52#8, 0xf4#8, 0x03#8, 0x03#8, 0x2a#8, 0x03#8, 0x01#8, 0x86#8, 0x1a#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x04#8, 0x2a#8, 0xe2#8, 0x03#8, 0x05#8, 0x2a#8, 0xff#8, 0xff#8, 0x03#8, 0xa9#8, 0xff#8, 0x27#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x03#8, 0x00#8, 0x35#8]

@[expose] def bzBuffToBuffCompress_blk_6 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 6#5) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1e#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 3#5) (.gpr 8#5) (.gpr 6#5) .EQ },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .stp .W64 (.xzr) (.xzr) (.Offset (.sp) 0x38#64) },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_bzCompressInit" false) 4 1 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 0#5) 0x64#64 } }

private def bzBuffToBuffCompress_blkBytes_7 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x41#8, 0x00#8, 0x80#8, 0x52#8, 0xf5#8, 0x03#8, 0x00#8, 0xf9#8, 0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0xf4#8, 0x0b#8, 0x00#8, 0xb9#8, 0xe8#8, 0x23#8, 0x00#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x0c#8, 0x00#8, 0x71#8, 0x20#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffCompress_blk_7 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x2#16 0 },
      { inst := .str .X64 (.gpr 21#5) (.Offset (.sp) 0x0#64) },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.sp) 0x8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzCompress" false) 2 1 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 0#5) 3#12 false }
    ],
    term := some { inst := .bCond .EQ 0x24#64 } }

private def bzBuffToBuffCompress_blkBytes_8 : List (BitVec 8) :=
  [0x1f#8, 0x10#8, 0x00#8, 0x71#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffCompress_blk_8 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 0#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0x24#64 } }

private def bzBuffToBuffCompress_blkBytes_9 : List (BitVec 8) :=
  [0xe8#8, 0x23#8, 0x40#8, 0xb9#8, 0x69#8, 0x02#8, 0x40#8, 0xb9#8, 0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0x28#8, 0x01#8, 0x08#8, 0x4b#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzBuffToBuffCompress_blk_9 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def bzBuffToBuffCompress_blkBytes_10 : List (BitVec 8) :=
  [0xf4#8, 0x00#8, 0x80#8, 0x12#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzBuffToBuffCompress_blk_10 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 20#5) 0x7#16 0 }
    ],
    term := some { inst := .b 0x8#64 } }

private def bzBuffToBuffCompress_blkBytes_11 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x00#8, 0x2a#8]

@[expose] def bzBuffToBuffCompress_blk_11 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := none }

private def bzBuffToBuffCompress_blkBytes_12 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8]

@[expose] def bzBuffToBuffCompress_blk_12 : FnMachBlock :=
  { startOff := 204,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzCompressEnd" false) 1 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := none }

private def bzBuffToBuffCompress_blkBytes_13 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x47#8, 0xa9#8, 0xf6#8, 0x57#8, 0x46#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x45#8, 0xa9#8, 0xff#8, 0x03#8, 0x02#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzBuffToBuffCompress_blk_13 : FnMachBlock :=
  { startOff := 216,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x70#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 128#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzBuffToBuffCompressMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzCompress" false, 2, 1), (.sym "BZ2_bzCompressEnd" false, 1, 1), (.sym "BZ2_bzCompressInit" false, 4, 1)],
    blocks := [bzBuffToBuffCompress_blk_0, bzBuffToBuffCompress_blk_1, bzBuffToBuffCompress_blk_2, bzBuffToBuffCompress_blk_3, bzBuffToBuffCompress_blk_4, bzBuffToBuffCompress_blk_5, bzBuffToBuffCompress_blk_6, bzBuffToBuffCompress_blk_7, bzBuffToBuffCompress_blk_8, bzBuffToBuffCompress_blk_9, bzBuffToBuffCompress_blk_10, bzBuffToBuffCompress_blk_11, bzBuffToBuffCompress_blk_12, bzBuffToBuffCompress_blk_13] }

@[expose] def bzBuffToBuffCompressHints : FnHints :=
  { layout := {
      frameSize := 128,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 80, .slot 0 80 8, .slot 1 88 8, .slot 2 96 8, .slot 3 104 8, .slot 4 112 8, .slot 5 120 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 22#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 0#5, .i64), (.gpr 6#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def bzBuffToBuffCompress_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure .trunc64to32 [2],  -- %9
      .pure (.const32 0xfa#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1],  -- %12
      .pure (.const32 0xfffffffe#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .pure .zext32to64 [1]  -- %15
    ],
    term := .condBr (.flags .HI 3) 13 [1] 1 [10, 0, 7, 14, 13, 11, 9, 12] }

-- Block 1 (%0=x5, %1=x0, %2=x22, %3=x1, %4=x2, %5=x4, %6=x6, %7=x3)
@[expose] def bzBuffToBuffCompress_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x4#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .HI 0) 13 [10] 2 [9, 10, 8, 7, 6, 5, 4, 11] }

-- Block 2 (%0=x22, %1=x0, %2=x1, %3=x2, %4=x4, %5=x6, %6=x3, %7=x5)
@[expose] def bzBuffToBuffCompress_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 7) 13 [6] 3 [5, 6, 4, 3, 2, 1, 0, 7] }

-- Block 3 (%0=x1, %1=x0, %2=x2, %3=x4, %4=x6, %5=x3, %6=x5, %7=x22)
@[expose] def bzBuffToBuffCompress_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8]  -- %9
    ],
    term := .condBr (.eqZero64 9) 13 [8] 4 [7, 8, 6, 5, 4, 3, 0, 2] }

-- Block 4 (%0=x2, %1=x0, %2=x4, %3=x6, %4=x3, %5=x5, %6=x19, %7=x22)
@[expose] def bzBuffToBuffCompress_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8]  -- %9
    ],
    term := .condBr (.eqZero64 9) 13 [8] 5 [7, 8, 6, 5, 4, 3, 0, 2] }

-- Block 5 (%0=x4, %1=x0, %2=x6, %3=x3, %4=x5, %5=x19, %6=x21, %7=x22)
@[expose] def bzBuffToBuffCompress_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0xa#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure (.const32 0x9#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .addFlags32 [2, 1]  -- %13
    ],
    term := .condBr (.flags .CC 0) 13 [12] 6 [11, 10, 13, 9, 8, 7, 6] }

-- Block 6 (%0=x6, %1=x3, %2=x4, %3=x5, %4=x19, %5=x21, %6=x22)
@[expose] def bzBuffToBuffCompress_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure (.const32 0x1e#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure (.csel32 .EQ) [4, 0, 5],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [17],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.allocaAddr 0 0) [],  -- %23
      .pure (.const64 0x38#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .storePair64 2 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0x48#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure .zext32to64 [13],  -- %33
      .pure .zext32to64 [11],  -- %34
      .pure .zext32to64 [18],  -- %35
      .call 2 [3, 2, 1, 0] 1,  -- %36
      .pure .trunc64to32 [0],  -- %37
      .pure .zext32to64 [23]  -- %38
    ],
    term := .condBr (.neZero32 1) 13 [2] 7 [34, 33, 32, 0] }

-- Block 7 (%0=x19, %1=x21, %2=x22, %3=x20)
@[expose] def bzBuffToBuffCompress_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 3,  -- %4
      .pure (.const32 0x2#32) [],  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .store .X64 0 5,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure (.const64 0x18#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .pure .trunc64to32 [9],  -- %13
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x20#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .store .W32 0 12,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure .zext32to64 [12],  -- %18
      .call 0 [1, 0] 1,  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.const32 0x3#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1]  -- %23
    ],
    term := .condBr (.flags .EQ 0) 10 [] 8 [4, 23] }

-- Block 8 (%0=x0, %1=x19)
@[expose] def bzBuffToBuffCompress_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %2
      .pure (.const32 0x4#32) [],  -- %3
      .pure .sub32 [1, 0],  -- %4
      .pure .subFlags32 [2, 1]  -- %5
    ],
    term := .condBr (.flags .NE 0) 11 [5] 9 [4] }

-- Block 9 (%0=x19)
@[expose] def bzBuffToBuffCompress_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %1
      .pure (.const64 0x20#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .load .W32 false false 4,  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure .sub32 [3, 4],  -- %9
      .store .W32 9 0,  -- effect
      .pure .zext32to64 [1]  -- %10
    ],
    term := .jump 12 [0] }

-- Block 10 (no params)
@[expose] def bzBuffToBuffCompress_ir_10 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffff8#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 12 [0] }

-- Block 11 (%0=x0)
@[expose] def bzBuffToBuffCompress_ir_11 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure .trunc64to32 [1],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure .zext32to64 [0]  -- %4
    ],
    term := .jump 12 [0] }

-- Block 12 (%0=x20)
@[expose] def bzBuffToBuffCompress_ir_12 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %1
      .call 1 [0] 1,  -- %2
      .pure (.const32 0x0#32) [],  -- %3
      .pure .trunc64to32 [3],  -- %4
      .pure .or32 [1, 0],  -- %5
      .pure .zext32to64 [0]  -- %6
    ],
    term := .jump 13 [0] }

-- Block 13 (%0=x0)
@[expose] def bzBuffToBuffCompress_ir_13 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def bzBuffToBuffCompressIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [80],
    blocks := [bzBuffToBuffCompress_ir_0, bzBuffToBuffCompress_ir_1, bzBuffToBuffCompress_ir_2, bzBuffToBuffCompress_ir_3, bzBuffToBuffCompress_ir_4, bzBuffToBuffCompress_ir_5, bzBuffToBuffCompress_ir_6, bzBuffToBuffCompress_ir_7, bzBuffToBuffCompress_ir_8, bzBuffToBuffCompress_ir_9, bzBuffToBuffCompress_ir_10, bzBuffToBuffCompress_ir_11, bzBuffToBuffCompress_ir_12, bzBuffToBuffCompress_ir_13] }

private def bzBuffToBuffCompressBlockOffs : List Nat := [0, 36, 44, 48, 56, 64, 76, 120, 160, 168, 192, 200, 204, 216]

private def bzBuffToBuffCompressChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzBuffToBuffCompress_blkBytes_0), ([], bzBuffToBuffCompress_blkBytes_1), ([], bzBuffToBuffCompress_blkBytes_2), ([], bzBuffToBuffCompress_blkBytes_3), ([], bzBuffToBuffCompress_blkBytes_4), ([], bzBuffToBuffCompress_blkBytes_5), ([], bzBuffToBuffCompress_blkBytes_6), ([], bzBuffToBuffCompress_blkBytes_7), ([], bzBuffToBuffCompress_blkBytes_8), ([], bzBuffToBuffCompress_blkBytes_9), ([], bzBuffToBuffCompress_blkBytes_10), ([], bzBuffToBuffCompress_blkBytes_11), ([], bzBuffToBuffCompress_blkBytes_12), ([], bzBuffToBuffCompress_blkBytes_13)]

private def bzBuffToBuffCompressTail : List (BitVec 8) := []

private theorem bzBuffToBuffCompress_meta_ok :
    checkFnCertMeta bZ2_bzBuffToBuffCompressAtom bzBuffToBuffCompressMachCFG bzBuffToBuffCompressHints bzBuffToBuffCompressIR bzBuffToBuffCompressChunks bzBuffToBuffCompressTail bzBuffToBuffCompressBlockOffs = true := by
  decide +kernel

private theorem bzBuffToBuffCompress_blk0_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_0 bzBuffToBuffCompress_blk_0 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk0_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 0 bzBuffToBuffCompress_blk_0 == some bzBuffToBuffCompress_ir_0) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk1_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_1 bzBuffToBuffCompress_blk_1 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk1_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 1 bzBuffToBuffCompress_blk_1 == some bzBuffToBuffCompress_ir_1) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk2_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_2 bzBuffToBuffCompress_blk_2 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk2_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 2 bzBuffToBuffCompress_blk_2 == some bzBuffToBuffCompress_ir_2) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk3_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_3 bzBuffToBuffCompress_blk_3 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk3_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 3 bzBuffToBuffCompress_blk_3 == some bzBuffToBuffCompress_ir_3) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk4_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_4 bzBuffToBuffCompress_blk_4 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk4_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 4 bzBuffToBuffCompress_blk_4 == some bzBuffToBuffCompress_ir_4) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk5_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_5 bzBuffToBuffCompress_blk_5 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk5_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 5 bzBuffToBuffCompress_blk_5 == some bzBuffToBuffCompress_ir_5) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk6_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_6 bzBuffToBuffCompress_blk_6 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk6_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 6 bzBuffToBuffCompress_blk_6 == some bzBuffToBuffCompress_ir_6) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk7_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_7 bzBuffToBuffCompress_blk_7 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk7_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 7 bzBuffToBuffCompress_blk_7 == some bzBuffToBuffCompress_ir_7) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk8_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_8 bzBuffToBuffCompress_blk_8 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk8_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 8 bzBuffToBuffCompress_blk_8 == some bzBuffToBuffCompress_ir_8) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk9_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_9 bzBuffToBuffCompress_blk_9 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk9_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 9 bzBuffToBuffCompress_blk_9 == some bzBuffToBuffCompress_ir_9) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk10_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_10 bzBuffToBuffCompress_blk_10 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk10_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 10 bzBuffToBuffCompress_blk_10 == some bzBuffToBuffCompress_ir_10) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk11_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_11 bzBuffToBuffCompress_blk_11 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk11_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 11 bzBuffToBuffCompress_blk_11 == some bzBuffToBuffCompress_ir_11) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk12_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_12 bzBuffToBuffCompress_blk_12 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk12_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 12 bzBuffToBuffCompress_blk_12 == some bzBuffToBuffCompress_ir_12) = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk13_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffCompressAtom.relocs bzBuffToBuffCompress_blkBytes_13 bzBuffToBuffCompress_blk_13 = true := by
  decide +kernel
private theorem bzBuffToBuffCompress_blk13_lift :
    (liftFnBlockFast bzBuffToBuffCompressBlockOffs bzBuffToBuffCompressHints 13 bzBuffToBuffCompress_blk_13 == some bzBuffToBuffCompress_ir_13) = true := by
  decide +kernel

theorem bzBuffToBuffCompress_decompiled :
    checkFnDecompiled bZ2_bzBuffToBuffCompressAtom bzBuffToBuffCompressMachCFG bzBuffToBuffCompressHints bzBuffToBuffCompressIR = true :=
  checkFnDecompiled_of_perBlock bzBuffToBuffCompressChunks bzBuffToBuffCompressTail bzBuffToBuffCompressBlockOffs bzBuffToBuffCompress_meta_ok
    (.cons bzBuffToBuffCompress_blk0_mach (.cons bzBuffToBuffCompress_blk1_mach (.cons bzBuffToBuffCompress_blk2_mach (.cons bzBuffToBuffCompress_blk3_mach (.cons bzBuffToBuffCompress_blk4_mach (.cons bzBuffToBuffCompress_blk5_mach (.cons bzBuffToBuffCompress_blk6_mach (.cons bzBuffToBuffCompress_blk7_mach (.cons bzBuffToBuffCompress_blk8_mach (.cons bzBuffToBuffCompress_blk9_mach (.cons bzBuffToBuffCompress_blk10_mach (.cons bzBuffToBuffCompress_blk11_mach (.cons bzBuffToBuffCompress_blk12_mach (.cons bzBuffToBuffCompress_blk13_mach .nil))))))))))))))
    (.cons bzBuffToBuffCompress_blk0_lift (.cons bzBuffToBuffCompress_blk1_lift (.cons bzBuffToBuffCompress_blk2_lift (.cons bzBuffToBuffCompress_blk3_lift (.cons bzBuffToBuffCompress_blk4_lift (.cons bzBuffToBuffCompress_blk5_lift (.cons bzBuffToBuffCompress_blk6_lift (.cons bzBuffToBuffCompress_blk7_lift (.cons bzBuffToBuffCompress_blk8_lift (.cons bzBuffToBuffCompress_blk9_lift (.cons bzBuffToBuffCompress_blk10_lift (.cons bzBuffToBuffCompress_blk11_lift (.cons bzBuffToBuffCompress_blk12_lift (.cons bzBuffToBuffCompress_blk13_lift .nil))))))))))))))

theorem bzBuffToBuffCompress_all64 : bzBuffToBuffCompressHints.allBlockIn64 = true := by
  decide +kernel

theorem bzBuffToBuffCompress_relocs_eq : bZ2_bzBuffToBuffCompressAtom.relocs = [{ offset := 0x70, kind := .call26, target := .sym "BZ2_bzCompressInit" false, addend := 0 }, { offset := 0x94, kind := .call26, target := .sym "BZ2_bzCompress" false, addend := 0 }, { offset := 0xd0, kind := .call26, target := .sym "BZ2_bzCompressEnd" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzCompress" false => [0x94]
--   .sym "BZ2_bzCompressEnd" false => [0xd0]
--   .sym "BZ2_bzCompressInit" false => [0x70]
theorem bzBuffToBuffCompress_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x70, 0x94, 0xd0], pl.veneerAt bZ2_bzBuffToBuffCompressAtom.id off = none) :
    ∀ r ∈ bZ2_bzBuffToBuffCompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzBuffToBuffCompressAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzBuffToBuffCompressAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x70, 0x94, 0xd0].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzBuffToBuffCompress_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzBuffToBuffCompressAtom.id off = none)
    (hoffs : (bZ2_bzBuffToBuffCompressAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzBuffToBuffCompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzBuffToBuffCompressAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzBuffToBuffCompress
