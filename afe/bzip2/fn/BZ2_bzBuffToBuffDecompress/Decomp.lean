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
# Decompiled `LowIR` + Translation Certificate for `bzBuffToBuffDecompress` (`.text.BZ2_bzBuffToBuffDecompress`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzBuffToBuffDecompress

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzDecompress (1 args -> 1 rets)
-- SymId 1: BZ2_bzDecompressEnd (1 args -> 1 rets)
-- SymId 2: BZ2_bzDecompressInit (3 args -> 1 rets)

private def bzBuffToBuffDecompress_blkBytes_0 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0x20#8, 0x00#8, 0x80#8, 0x12#8, 0x68#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzBuffToBuffDecompress_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x6c#64 } }

private def bzBuffToBuffDecompress_blkBytes_1 : List (BitVec 8) :=
  [0x41#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzBuffToBuffDecompress_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x68#64 } }

private def bzBuffToBuffDecompress_blkBytes_2 : List (BitVec 8) :=
  [0x22#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzBuffToBuffDecompress_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x64#64 } }

private def bzBuffToBuffDecompress_blkBytes_3 : List (BitVec 8) :=
  [0x9f#8, 0x04#8, 0x00#8, 0x71#8, 0xe8#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffDecompress_blk_3 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 4#5) 1#12 false }
    ],
    term := some { inst := .bCond .HI 0x5c#64 } }

private def bzBuffToBuffDecompress_blkBytes_4 : List (BitVec 8) :=
  [0xbf#8, 0x10#8, 0x00#8, 0x71#8, 0xa8#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffDecompress_blk_4 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 4#12 false }
    ],
    term := some { inst := .bCond .HI 0x54#64 } }

private def bzBuffToBuffDecompress_blkBytes_5 : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x02#8, 0xd1#8, 0xf6#8, 0x57#8, 0x06#8, 0xa9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0xf5#8, 0x03#8, 0x02#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x07#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x05#8, 0x2a#8, 0xe2#8, 0x03#8, 0x04#8, 0x2a#8, 0xfd#8, 0x7b#8, 0x05#8, 0xa9#8, 0xfd#8, 0x43#8, 0x01#8, 0x91#8, 0xff#8, 0xff#8, 0x03#8, 0xa9#8, 0xf4#8, 0x03#8, 0x08#8, 0xaa#8, 0xf6#8, 0x03#8, 0x03#8, 0x2a#8, 0xff#8, 0x27#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def bzBuffToBuffDecompress_blk_5 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 128#12 false },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x70#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 80#12 false },
      { inst := .stp .W64 (.xzr) (.xzr) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_bzDecompressInit" false) 3 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0x18#64 } }

private def bzBuffToBuffDecompress_blkBytes_6 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x47#8, 0xa9#8, 0xf6#8, 0x57#8, 0x46#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x45#8, 0xa9#8, 0xff#8, 0x03#8, 0x02#8, 0x91#8]

@[expose] def bzBuffToBuffDecompress_blk_6 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x70#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 128#12 false }
    ],
    term := none }

private def bzBuffToBuffDecompress_blkBytes_7 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzBuffToBuffDecompress_blk_7 : FnMachBlock :=
  { startOff := 116,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzBuffToBuffDecompress_blkBytes_8 : List (BitVec 8) :=
  [0x69#8, 0x02#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0xf5#8, 0x03#8, 0x00#8, 0xf9#8, 0xf4#8, 0x0f#8, 0x00#8, 0xf9#8, 0xf6#8, 0x0b#8, 0x00#8, 0xb9#8, 0xe9#8, 0x23#8, 0x00#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzBuffToBuffDecompress_blk_8 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .str .X64 (.gpr 21#5) (.Offset (.sp) 0x0#64) },
      { inst := .str .X64 (.gpr 20#5) (.Offset (.sp) 0x18#64) },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.sp) 0x8#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.sp) 0x20#64) },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzDecompress" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0x2c#64 } }

private def bzBuffToBuffDecompress_blkBytes_9 : List (BitVec 8) :=
  [0x1f#8, 0x10#8, 0x00#8, 0x71#8, 0x01#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzBuffToBuffDecompress_blk_9 : FnMachBlock :=
  { startOff := 152,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 0#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0x40#64 } }

private def bzBuffToBuffDecompress_blkBytes_10 : List (BitVec 8) :=
  [0xe8#8, 0x23#8, 0x40#8, 0xb9#8, 0x69#8, 0x02#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x28#8, 0x01#8, 0x08#8, 0x4b#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xea#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzBuffToBuffDecompress_blk_10 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzDecompressEnd" false) 1 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffffa8#64 } }

private def bzBuffToBuffDecompress_blkBytes_11 : List (BitVec 8) :=
  [0xf3#8, 0x23#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x7f#8, 0x02#8, 0x00#8, 0x71#8, 0xe8#8, 0x00#8, 0x80#8, 0x12#8, 0x00#8, 0x05#8, 0x88#8, 0x1a#8, 0xe3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzBuffToBuffDecompress_blk_11 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzDecompressEnd" false) 1 1 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 19#5) 0#12 false },
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x7#16 0 },
      { inst := .condSelect .W32 .CSINC (.gpr 0#5) (.gpr 8#5) (.gpr 8#5) .EQ }
    ],
    term := some { inst := .b 0xffffffffffffff8c#64 } }

private def bzBuffToBuffDecompress_blkBytes_12 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x00#8, 0x2a#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0x2a#8, 0xde#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzBuffToBuffDecompress_blk_12 : FnMachBlock :=
  { startOff := 220,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzDecompressEnd" false) 1 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffff78#64 } }

@[expose] def bzBuffToBuffDecompressMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzDecompress" false, 1, 1), (.sym "BZ2_bzDecompressEnd" false, 1, 1), (.sym "BZ2_bzDecompressInit" false, 3, 1)],
    blocks := [bzBuffToBuffDecompress_blk_0, bzBuffToBuffDecompress_blk_1, bzBuffToBuffDecompress_blk_2, bzBuffToBuffDecompress_blk_3, bzBuffToBuffDecompress_blk_4, bzBuffToBuffDecompress_blk_5, bzBuffToBuffDecompress_blk_6, bzBuffToBuffDecompress_blk_7, bzBuffToBuffDecompress_blk_8, bzBuffToBuffDecompress_blk_9, bzBuffToBuffDecompress_blk_10, bzBuffToBuffDecompress_blk_11, bzBuffToBuffDecompress_blk_12] }

@[expose] def bzBuffToBuffDecompressHints : FnHints :=
  { layout := {
      frameSize := 128,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 80, .slot 0 80 8, .slot 1 88 8, .slot 2 96 8, .slot 3 104 8, .slot 4 112 8, .slot 5 120 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 0#5, .i64), (.gpr 5#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := (-128), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5)
@[expose] def bzBuffToBuffDecompress_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0xfffffffe#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .pure .zext32to64 [1]  -- %10
    ],
    term := .condBr (.eqZero64 3) 7 [1] 1 [9, 0, 8, 6, 5, 3, 7] }

-- Block 1 (%0=x1, %1=x0, %2=x2, %3=x4, %4=x5, %5=x8, %6=x3)
@[expose] def bzBuffToBuffDecompress_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 7 [5] 2 [4, 5, 3, 2, 6, 1, 0] }

-- Block 2 (%0=x2, %1=x0, %2=x4, %3=x5, %4=x1, %5=x8, %6=x3)
@[expose] def bzBuffToBuffDecompress_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 7 [5] 3 [4, 5, 3, 6, 2, 1, 0] }

-- Block 3 (%0=x4, %1=x0, %2=x5, %3=x2, %4=x1, %5=x8, %6=x3)
@[expose] def bzBuffToBuffDecompress_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 7 [9] 4 [8, 9, 7, 6, 10, 5, 4] }

-- Block 4 (%0=x5, %1=x0, %2=x2, %3=x1, %4=x4, %5=x8, %6=x3)
@[expose] def bzBuffToBuffDecompress_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x4#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 7 [9] 5 [8, 7, 10, 6, 5, 4] }

-- Block 5 (%0=x2, %1=x1, %2=x5, %3=x4, %4=x8, %5=x3)
@[expose] def bzBuffToBuffDecompress_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [10],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x38#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 17],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [18],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.allocaAddr 0 0) [],  -- %26
      .pure (.const64 0x48#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %30
      .pure .zext32to64 [18],  -- %31
      .pure .zext32to64 [16],  -- %32
      .call 2 [2, 1, 0] 1,  -- %33
      .pure .trunc64to32 [0],  -- %34
      .pure .zext32to64 [9]  -- %35
    ],
    term := .condBr (.eqZero32 1) 8 [26, 28, 13, 0] 6 [2] }

-- Block 6 (%0=x0)
@[expose] def bzBuffToBuffDecompress_ir_6 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .jump 7 [0] }

-- Block 7 (%0=x0)
@[expose] def bzBuffToBuffDecompress_ir_7 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

-- Block 8 (%0=x19, %1=x21, %2=x20, %3=x22)
@[expose] def bzBuffToBuffDecompress_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 3,  -- %4
      .pure (.allocaAddr 0 0) [],  -- %5
      .store .X64 0 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x18#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %9
      .pure (.const64 0x8#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .pure .trunc64to32 [8],  -- %12
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.const64 0x20#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .store .W32 0 11,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %16
      .call 0 [0] 1,  -- %17
      .pure .trunc64to32 [0]  -- %18
    ],
    term := .condBr (.eqZero32 0) 11 [] 9 [1, 18] }

-- Block 9 (%0=x0, %1=x19)
@[expose] def bzBuffToBuffDecompress_ir_9 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %2
      .pure (.const32 0x4#32) [],  -- %3
      .pure .sub32 [1, 0],  -- %4
      .pure .subFlags32 [2, 1]  -- %5
    ],
    term := .condBr (.flags .NE 0) 12 [5] 10 [4] }

-- Block 10 (%0=x19)
@[expose] def bzBuffToBuffDecompress_ir_10 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %1
      .pure (.const64 0x20#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .load .W32 false false 4,  -- %5
      .pure .sub32 [0, 1],  -- %6
      .store .W32 6 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %7
      .call 1 [0] 1,  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 6 [0] }

-- Block 11 (no params)
@[expose] def bzBuffToBuffDecompress_ir_11 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %0
      .pure (.const64 0x20#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.allocaAddr 0 0) [],  -- %4
      .call 1 [0] 1,  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .sub32 [3, 0],  -- %7
      .pure .subFlags32 [4, 1],  -- %8
      .pure (.const32 0xfffffff8#32) [],  -- %9
      .pure (.csinc32 .EQ) [0, 0, 1],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .jump 6 [0] }

-- Block 12 (%0=x0)
@[expose] def bzBuffToBuffDecompress_ir_12 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure .trunc64to32 [1],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure (.allocaAddr 0 0) [],  -- %4
      .call 1 [0] 1,  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [0, 3],  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .jump 6 [0] }

@[expose] def bzBuffToBuffDecompressIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [80],
    blocks := [bzBuffToBuffDecompress_ir_0, bzBuffToBuffDecompress_ir_1, bzBuffToBuffDecompress_ir_2, bzBuffToBuffDecompress_ir_3, bzBuffToBuffDecompress_ir_4, bzBuffToBuffDecompress_ir_5, bzBuffToBuffDecompress_ir_6, bzBuffToBuffDecompress_ir_7, bzBuffToBuffDecompress_ir_8, bzBuffToBuffDecompress_ir_9, bzBuffToBuffDecompress_ir_10, bzBuffToBuffDecompress_ir_11, bzBuffToBuffDecompress_ir_12] }

private def bzBuffToBuffDecompressBlockOffs : List Nat := [0, 12, 16, 20, 28, 36, 100, 116, 120, 152, 160, 192, 220]

private def bzBuffToBuffDecompressChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzBuffToBuffDecompress_blkBytes_0), ([], bzBuffToBuffDecompress_blkBytes_1), ([], bzBuffToBuffDecompress_blkBytes_2), ([], bzBuffToBuffDecompress_blkBytes_3), ([], bzBuffToBuffDecompress_blkBytes_4), ([], bzBuffToBuffDecompress_blkBytes_5), ([], bzBuffToBuffDecompress_blkBytes_6), ([], bzBuffToBuffDecompress_blkBytes_7), ([], bzBuffToBuffDecompress_blkBytes_8), ([], bzBuffToBuffDecompress_blkBytes_9), ([], bzBuffToBuffDecompress_blkBytes_10), ([], bzBuffToBuffDecompress_blkBytes_11), ([], bzBuffToBuffDecompress_blkBytes_12)]

private def bzBuffToBuffDecompressTail : List (BitVec 8) := []

private theorem bzBuffToBuffDecompress_meta_ok :
    checkFnCertMeta bZ2_bzBuffToBuffDecompressAtom bzBuffToBuffDecompressMachCFG bzBuffToBuffDecompressHints bzBuffToBuffDecompressIR bzBuffToBuffDecompressChunks bzBuffToBuffDecompressTail bzBuffToBuffDecompressBlockOffs = true := by
  decide +kernel

private theorem bzBuffToBuffDecompress_blk0_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_0 bzBuffToBuffDecompress_blk_0 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk0_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 0 bzBuffToBuffDecompress_blk_0 == some bzBuffToBuffDecompress_ir_0) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk1_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_1 bzBuffToBuffDecompress_blk_1 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk1_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 1 bzBuffToBuffDecompress_blk_1 == some bzBuffToBuffDecompress_ir_1) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk2_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_2 bzBuffToBuffDecompress_blk_2 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk2_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 2 bzBuffToBuffDecompress_blk_2 == some bzBuffToBuffDecompress_ir_2) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk3_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_3 bzBuffToBuffDecompress_blk_3 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk3_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 3 bzBuffToBuffDecompress_blk_3 == some bzBuffToBuffDecompress_ir_3) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk4_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_4 bzBuffToBuffDecompress_blk_4 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk4_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 4 bzBuffToBuffDecompress_blk_4 == some bzBuffToBuffDecompress_ir_4) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk5_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_5 bzBuffToBuffDecompress_blk_5 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk5_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 5 bzBuffToBuffDecompress_blk_5 == some bzBuffToBuffDecompress_ir_5) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk6_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_6 bzBuffToBuffDecompress_blk_6 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk6_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 6 bzBuffToBuffDecompress_blk_6 == some bzBuffToBuffDecompress_ir_6) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk7_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_7 bzBuffToBuffDecompress_blk_7 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk7_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 7 bzBuffToBuffDecompress_blk_7 == some bzBuffToBuffDecompress_ir_7) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk8_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_8 bzBuffToBuffDecompress_blk_8 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk8_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 8 bzBuffToBuffDecompress_blk_8 == some bzBuffToBuffDecompress_ir_8) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk9_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_9 bzBuffToBuffDecompress_blk_9 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk9_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 9 bzBuffToBuffDecompress_blk_9 == some bzBuffToBuffDecompress_ir_9) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk10_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_10 bzBuffToBuffDecompress_blk_10 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk10_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 10 bzBuffToBuffDecompress_blk_10 == some bzBuffToBuffDecompress_ir_10) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk11_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_11 bzBuffToBuffDecompress_blk_11 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk11_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 11 bzBuffToBuffDecompress_blk_11 == some bzBuffToBuffDecompress_ir_11) = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk12_mach :
    checkFnMachBlockBytes bZ2_bzBuffToBuffDecompressAtom.relocs bzBuffToBuffDecompress_blkBytes_12 bzBuffToBuffDecompress_blk_12 = true := by
  decide +kernel
private theorem bzBuffToBuffDecompress_blk12_lift :
    (liftFnBlockFast bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompressHints 12 bzBuffToBuffDecompress_blk_12 == some bzBuffToBuffDecompress_ir_12) = true := by
  decide +kernel

theorem bzBuffToBuffDecompress_decompiled :
    checkFnDecompiled bZ2_bzBuffToBuffDecompressAtom bzBuffToBuffDecompressMachCFG bzBuffToBuffDecompressHints bzBuffToBuffDecompressIR = true :=
  checkFnDecompiled_of_perBlock bzBuffToBuffDecompressChunks bzBuffToBuffDecompressTail bzBuffToBuffDecompressBlockOffs bzBuffToBuffDecompress_meta_ok
    (.cons bzBuffToBuffDecompress_blk0_mach (.cons bzBuffToBuffDecompress_blk1_mach (.cons bzBuffToBuffDecompress_blk2_mach (.cons bzBuffToBuffDecompress_blk3_mach (.cons bzBuffToBuffDecompress_blk4_mach (.cons bzBuffToBuffDecompress_blk5_mach (.cons bzBuffToBuffDecompress_blk6_mach (.cons bzBuffToBuffDecompress_blk7_mach (.cons bzBuffToBuffDecompress_blk8_mach (.cons bzBuffToBuffDecompress_blk9_mach (.cons bzBuffToBuffDecompress_blk10_mach (.cons bzBuffToBuffDecompress_blk11_mach (.cons bzBuffToBuffDecompress_blk12_mach .nil)))))))))))))
    (.cons bzBuffToBuffDecompress_blk0_lift (.cons bzBuffToBuffDecompress_blk1_lift (.cons bzBuffToBuffDecompress_blk2_lift (.cons bzBuffToBuffDecompress_blk3_lift (.cons bzBuffToBuffDecompress_blk4_lift (.cons bzBuffToBuffDecompress_blk5_lift (.cons bzBuffToBuffDecompress_blk6_lift (.cons bzBuffToBuffDecompress_blk7_lift (.cons bzBuffToBuffDecompress_blk8_lift (.cons bzBuffToBuffDecompress_blk9_lift (.cons bzBuffToBuffDecompress_blk10_lift (.cons bzBuffToBuffDecompress_blk11_lift (.cons bzBuffToBuffDecompress_blk12_lift .nil)))))))))))))

theorem bzBuffToBuffDecompress_all64 : bzBuffToBuffDecompressHints.allBlockIn64 = true := by
  decide +kernel

theorem bzBuffToBuffDecompress_relocs_eq : bZ2_bzBuffToBuffDecompressAtom.relocs = [{ offset := 0x5c, kind := .call26, target := .sym "BZ2_bzDecompressInit" false, addend := 0 }, { offset := 0x90, kind := .call26, target := .sym "BZ2_bzDecompress" false, addend := 0 }, { offset := 0xb4, kind := .call26, target := .sym "BZ2_bzDecompressEnd" false, addend := 0 }, { offset := 0xc8, kind := .call26, target := .sym "BZ2_bzDecompressEnd" false, addend := 0 }, { offset := 0xe4, kind := .call26, target := .sym "BZ2_bzDecompressEnd" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzDecompress" false => [0x90]
--   .sym "BZ2_bzDecompressEnd" false => [0xb4, 0xc8, 0xe4]
--   .sym "BZ2_bzDecompressInit" false => [0x5c]
theorem bzBuffToBuffDecompress_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x5c, 0x90, 0xb4, 0xc8, 0xe4], pl.veneerAt bZ2_bzBuffToBuffDecompressAtom.id off = none) :
    ∀ r ∈ bZ2_bzBuffToBuffDecompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzBuffToBuffDecompressAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzBuffToBuffDecompressAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x5c, 0x90, 0xb4, 0xc8, 0xe4].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzBuffToBuffDecompress_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzBuffToBuffDecompressAtom.id off = none)
    (hoffs : (bZ2_bzBuffToBuffDecompressAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzBuffToBuffDecompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzBuffToBuffDecompressAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzBuffToBuffDecompress
