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
# Decompiled `LowIR` + Translation Certificate for `bzWriteOpen` (`.text.BZ2_bzWriteOpen`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzWriteOpen

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzCompressInit (4 args -> 1 rets)
-- SymId 1: ferror (1 args -> 1 rets)
-- SymId 2: free (1 args -> 0 rets)
-- SymId 3: malloc (1 args -> 1 rets)

private def bzWriteOpen_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf8#8, 0x5f#8, 0x01#8, 0xa9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0x40#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffc0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x8#64 } }

private def bzWriteOpen_blkBytes_1 : List (BitVec 8) :=
  [0x7f#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteOpen_blk_1 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := none }

private def bzWriteOpen_blkBytes_2 : List (BitVec 8) :=
  [0x7f#8, 0x10#8, 0x00#8, 0x71#8, 0x48#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzWriteOpen_blk_2 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 3#5) 4#12 false }
    ],
    term := some { inst := .bCond .HI 0x48#64 } }

private def bzWriteOpen_blkBytes_3 : List (BitVec 8) :=
  [0x21#8, 0x02#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_3 : FnMachBlock :=
  { startOff := 40,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x44#64 } }

private def bzWriteOpen_blkBytes_4 : List (BitVec 8) :=
  [0x48#8, 0x28#8, 0x00#8, 0x51#8, 0x1f#8, 0x25#8, 0x00#8, 0x31#8, 0xc3#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzWriteOpen_blk_4 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 2#5) 10#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 9#12 false }
    ],
    term := some { inst := .bCond .CC 0x38#64 } }

private def bzWriteOpen_blkBytes_5 : List (BitVec 8) :=
  [0x9f#8, 0xec#8, 0x03#8, 0x71#8, 0x82#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzWriteOpen_blk_5 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 4#5) 251#12 false }
    ],
    term := some { inst := .bCond .CS 0x30#64 } }

private def bzWriteOpen_blkBytes_6 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xf6#8, 0x03#8, 0x04#8, 0x2a#8, 0xf5#8, 0x03#8, 0x02#8, 0x2a#8, 0xf4#8, 0x03#8, 0x03#8, 0x2a#8, 0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzWriteOpen_blk_6 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "ferror" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0x38#64 } }

private def bzWriteOpen_blkBytes_7 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xf3#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_7 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x1c#64 } }

private def bzWriteOpen_blkBytes_8 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWriteOpen_blk_8 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def bzWriteOpen_blkBytes_9 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0x73#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_9 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0xc#64 } }

private def bzWriteOpen_blkBytes_10 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzWriteOpen_blk_10 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 }
    ],
    term := none }

private def bzWriteOpen_blkBytes_11 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteOpen_blk_11 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := none }

private def bzWriteOpen_blkBytes_12 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzWriteOpen_blk_12 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x40#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzWriteOpen_blkBytes_13 : List (BitVec 8) :=
  [0x00#8, 0x7e#8, 0x82#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_13 : FnMachBlock :=
  { startOff := 144,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x13f0#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "malloc" false) 1 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x74#64 } }

private def bzWriteOpen_blkBytes_14 : List (BitVec 8) :=
  [0x17#8, 0x04#8, 0x40#8, 0x91#8, 0x53#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_14 : FnMachBlock :=
  { startOff := 156,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 0#5) 1#12 true }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x8#64 } }

private def bzWriteOpen_blkBytes_15 : List (BitVec 8) :=
  [0x7f#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteOpen_blk_15 : FnMachBlock :=
  { startOff := 164,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := none }

private def bzWriteOpen_blkBytes_16 : List (BitVec 8) :=
  [0xdf#8, 0x02#8, 0x00#8, 0x71#8, 0xc8#8, 0x03#8, 0x80#8, 0x52#8, 0x09#8, 0x73#8, 0x82#8, 0x52#8, 0x1f#8, 0xe8#8, 0x13#8, 0xb9#8, 0x03#8, 0x01#8, 0x96#8, 0x1a#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x90#8, 0x13#8, 0xb9#8, 0xe1#8, 0x03#8, 0x15#8, 0x2a#8, 0xe2#8, 0x03#8, 0x14#8, 0x2a#8, 0x18#8, 0x00#8, 0x00#8, 0xf9#8, 0x38#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0xe8#8, 0x09#8, 0xf9#8, 0x1f#8, 0xf0#8, 0x09#8, 0xf9#8, 0x1f#8, 0xec#8, 0x09#8, 0xf9#8, 0x00#8, 0x00#8, 0x09#8, 0x8b#8, 0xff#8, 0xb2#8, 0x0f#8, 0x39#8, 0xf8#8, 0x52#8, 0x0e#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzWriteOpen_blk_16 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 22#5) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1e#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1398#16 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x13e8#64) },
      { inst := .condSelect .W32 .CSEL (.gpr 3#5) (.gpr 8#5) (.gpr 22#5) .EQ },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x1390#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .str .X64 (.gpr 24#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 24#5) 0x1#16 0 },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x13d0#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x13e0#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x13d8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .str .B8 (.xzr) (.Offset (.gpr 23#5) 0x3ec#64) },
      { inst := .str .B8 (.gpr 24#5) (.Offset (.gpr 23#5) 0x394#64) },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzCompressInit" false) 4 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0x2c#64 } }

private def bzWriteOpen_blkBytes_17 : List (BitVec 8) :=
  [0x53#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_17 : FnMachBlock :=
  { startOff := 244,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x8#64 } }

private def bzWriteOpen_blkBytes_18 : List (BitVec 8) :=
  [0x60#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteOpen_blk_18 : FnMachBlock :=
  { startOff := 248,
    insts := [
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := none }

private def bzWriteOpen_blkBytes_19 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xdd#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzWriteOpen_blk_19 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "free" false) 1 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffff74#64 } }

private def bzWriteOpen_blkBytes_20 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0x73#8, 0xfb#8, 0xff#8, 0xb4#8]

@[expose] def bzWriteOpen_blk_20 : FnMachBlock :=
  { startOff := 268,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0xffffffffffffff6c#64 } }

private def bzWriteOpen_blkBytes_21 : List (BitVec 8) :=
  [0x48#8, 0x00#8, 0x80#8, 0x12#8, 0xd8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzWriteOpen_blk_21 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x2#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffff60#64 } }

private def bzWriteOpen_blkBytes_22 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xdf#8, 0xa2#8, 0x13#8, 0xb9#8, 0xf8#8, 0xb2#8, 0x0f#8, 0x39#8, 0xd5#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzWriteOpen_blk_22 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 22#5) 0x13a0#64) },
      { inst := .str .B8 (.gpr 24#5) (.Offset (.gpr 23#5) 0x3ec#64) }
    ],
    term := some { inst := .b 0xffffffffffffff54#64 } }

@[expose] def bzWriteOpenMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzCompressInit" false, 4, 1), (.sym "ferror" false, 1, 1), (.sym "free" false, 1, 0), (.sym "malloc" false, 1, 1)],
    blocks := (List.append [bzWriteOpen_blk_0, bzWriteOpen_blk_1, bzWriteOpen_blk_2, bzWriteOpen_blk_3, bzWriteOpen_blk_4, bzWriteOpen_blk_5, bzWriteOpen_blk_6, bzWriteOpen_blk_7, bzWriteOpen_blk_8, bzWriteOpen_blk_9, bzWriteOpen_blk_10] [bzWriteOpen_blk_11, bzWriteOpen_blk_12, bzWriteOpen_blk_13, bzWriteOpen_blk_14, bzWriteOpen_blk_15, bzWriteOpen_blk_16, bzWriteOpen_blk_17, bzWriteOpen_blk_18, bzWriteOpen_blk_19, bzWriteOpen_blk_20, bzWriteOpen_blk_21, bzWriteOpen_blk_22]) }

@[expose] def bzWriteOpen_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 3#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64)], hasFlags := false }
]

@[expose] def bzWriteOpen_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64)], hasFlags := false }
]

@[expose] def bzWriteOpenHints : FnHints :=
  { layout := {
      frameSize := 64,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8, .slot 4 32 8, .slot 5 40 8, .slot 6 48 8, .slot 7 56 8] },
    blockIns := (List.append bzWriteOpen_blockIns_c0 bzWriteOpen_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4)
@[expose] def bzWriteOpen_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5]  -- %6
    ],
    term := .condBr (.eqZero64 6) 2 [3, 0, 5, 4, 2] 1 [0, 3, 5, 4, 2] }

-- Block 1 (%0=x19, %1=x3, %2=x1, %3=x2, %4=x4)
@[expose] def bzWriteOpen_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .store .W32 5 0  -- effect
    ],
    term := .jump 2 [4, 5, 3, 2, 1] }

-- Block 2 (%0=x3, %1=x19, %2=x1, %3=x2, %4=x4)
@[expose] def bzWriteOpen_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x4#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .HI 0) 9 [7] 3 [6, 7, 5, 4, 8] }

-- Block 3 (%0=x1, %1=x19, %2=x2, %3=x4, %4=x3)
@[expose] def bzWriteOpen_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 4) 9 [3] 4 [2, 3, 1, 4, 0] }

-- Block 4 (%0=x2, %1=x19, %2=x4, %3=x1, %4=x3)
@[expose] def bzWriteOpen_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0xa#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure (.const32 0x9#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .addFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .CC 0) 9 [9] 5 [8, 9, 7, 10, 6] }

-- Block 5 (%0=x4, %1=x19, %2=x1, %3=x2, %4=x3)
@[expose] def bzWriteOpen_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0xfb#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .CS 0) 9 [7] 6 [6, 8, 5, 4, 7] }

-- Block 6 (%0=x1, %1=x4, %2=x2, %3=x3, %4=x19)
@[expose] def bzWriteOpen_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [10],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 16],  -- %17
      .call 1 [11] 1,  -- %18
      .pure .trunc64to32 [0],  -- %19
      .pure .zext32to64 [10],  -- %20
      .pure .zext32to64 [8],  -- %21
      .pure .zext32to64 [6]  -- %22
    ],
    term := .condBr (.eqZero32 3) 13 [18, 2, 1, 0, 5] 7 [18] }

-- Block 7 (%0=x19)
@[expose] def bzWriteOpen_ir_7 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [1, 0]  -- %3
    ],
    term := .condBr (.eqZero64 3) 12 [0] 8 [3, 0] }

-- Block 8 (%0=x19, %1=x0)
@[expose] def bzWriteOpen_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .jump 11 [3, 0, 2] }

-- Block 9 (%0=x19)
@[expose] def bzWriteOpen_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [1, 0]  -- %3
    ],
    term := .condBr (.eqZero64 3) 12 [0] 10 [3, 0] }

-- Block 10 (%0=x19, %1=x0)
@[expose] def bzWriteOpen_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .jump 11 [3, 0, 2] }

-- Block 11 (%0=x19, %1=x8, %2=x0)
@[expose] def bzWriteOpen_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 12 [1] }

-- Block 12 (%0=x0)
@[expose] def bzWriteOpen_ir_12 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

-- Block 13 (%0=x19, %1=x22, %2=x21, %3=x20, %4=x24)
@[expose] def bzWriteOpen_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x13f0#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .call 3 [0] 1  -- %7
    ],
    term := .condBr (.eqZero64 0) 20 [7] 14 [0, 7, 6, 5, 4, 3] }

-- Block 14 (%0=x0, %1=x19, %2=x22, %3=x21, %4=x20, %5=x24)
@[expose] def bzWriteOpen_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1000#64) [],  -- %6
      .pure .add64 [6, 0]  -- %7
    ],
    term := .condBr (.eqZero64 6) 16 [5, 7, 4, 3, 2, 0, 6] 15 [6, 5, 7, 4, 3, 2, 0] }

-- Block 15 (%0=x19, %1=x22, %2=x0, %3=x21, %4=x20, %5=x24, %6=x23)
@[expose] def bzWriteOpen_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .store .W32 7 0  -- effect
    ],
    term := .jump 16 [6, 5, 4, 3, 2, 1, 7] }

-- Block 16 (%0=x22, %1=x0, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19)
@[expose] def bzWriteOpen_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure (.const32 0x1e#32) [],  -- %11
      .pure (.const32 0x1398#32) [],  -- %12
      .pure (.const64 0x13e8#64) [],  -- %13
      .pure .add64 [12, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [15],  -- %16
      .pure (.csel32 .EQ) [5, 0, 6],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 17],  -- %19
      .pure (.const64 0x1390#64) [],  -- %20
      .pure .add64 [19, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .store .X64 27 24,  -- effect
      .pure (.const32 0x1#32) [],  -- %29
      .pure (.const64 0x13d0#64) [],  -- %30
      .pure .add64 [29, 0],  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .store .X64 1 0,  -- effect
      .pure (.const64 0x13e0#64) [],  -- %33
      .pure .add64 [32, 0],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .store .X64 1 0,  -- effect
      .pure (.const64 0x13d8#64) [],  -- %36
      .pure .add64 [35, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .store .X64 1 0,  -- effect
      .pure .zext32to64 [26],  -- %39
      .pure .add64 [38, 0],  -- %40
      .pure (.const64 0x3ec#64) [],  -- %41
      .pure .add64 [36, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .store .B8 1 0,  -- effect
      .pure (.const64 0x394#64) [],  -- %44
      .pure .add64 [39, 0],  -- %45
      .store .B8 0 16,  -- effect
      .pure .zext32to64 [20],  -- %46
      .pure .zext32to64 [18],  -- %47
      .pure .zext32to64 [30],  -- %48
      .call 0 [8, 2, 1, 0] 1,  -- %49
      .pure .trunc64to32 [0],  -- %50
      .pure .zext32to64 [21]  -- %51
    ],
    term := .condBr (.eqZero32 1) 22 [32, 46, 0] 17 [45, 32, 2] }

-- Block 17 (%0=x19, %1=x22, %2=x0)
@[expose] def bzWriteOpen_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 19 [1] 18 [2, 0, 1] }

-- Block 18 (%0=x19, %1=x0, %2=x22)
@[expose] def bzWriteOpen_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 19 [1] }

-- Block 19 (%0=x22)
@[expose] def bzWriteOpen_ir_19 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 2 [0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0]  -- %5
    ],
    term := .jump 12 [0] }

-- Block 20 (%0=x19)
@[expose] def bzWriteOpen_ir_20 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [1, 0]  -- %3
    ],
    term := .condBr (.eqZero64 3) 12 [0] 21 [3, 0] }

-- Block 21 (%0=x19, %1=x0)
@[expose] def bzWriteOpen_ir_21 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffd#32) [],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .jump 11 [3, 0, 2] }

-- Block 22 (%0=x22, %1=x23, %2=x24)
@[expose] def bzWriteOpen_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure (.const64 0x13a0#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .store .W32 1 0,  -- effect
      .pure (.const64 0x3ec#64) [],  -- %8
      .pure .add64 [7, 0],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .store .B8 1 0  -- effect
    ],
    term := .jump 12 [6] }

@[expose] def bzWriteOpenIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append [bzWriteOpen_ir_0, bzWriteOpen_ir_1, bzWriteOpen_ir_2, bzWriteOpen_ir_3, bzWriteOpen_ir_4, bzWriteOpen_ir_5, bzWriteOpen_ir_6, bzWriteOpen_ir_7, bzWriteOpen_ir_8, bzWriteOpen_ir_9, bzWriteOpen_ir_10] [bzWriteOpen_ir_11, bzWriteOpen_ir_12, bzWriteOpen_ir_13, bzWriteOpen_ir_14, bzWriteOpen_ir_15, bzWriteOpen_ir_16, bzWriteOpen_ir_17, bzWriteOpen_ir_18, bzWriteOpen_ir_19, bzWriteOpen_ir_20, bzWriteOpen_ir_21, bzWriteOpen_ir_22]) }

private def bzWriteOpenBlockOffs : List Nat := (List.append [0, 28, 32, 40, 44, 56, 64, 92, 100, 108, 116] [120, 124, 144, 156, 164, 168, 244, 248, 252, 268, 276, 284])

private def bzWriteOpenChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bzWriteOpen_blkBytes_0), ([], bzWriteOpen_blkBytes_1), ([], bzWriteOpen_blkBytes_2), ([], bzWriteOpen_blkBytes_3), ([], bzWriteOpen_blkBytes_4), ([], bzWriteOpen_blkBytes_5), ([], bzWriteOpen_blkBytes_6), ([], bzWriteOpen_blkBytes_7), ([], bzWriteOpen_blkBytes_8), ([], bzWriteOpen_blkBytes_9), ([], bzWriteOpen_blkBytes_10)] [([], bzWriteOpen_blkBytes_11), ([], bzWriteOpen_blkBytes_12), ([], bzWriteOpen_blkBytes_13), ([], bzWriteOpen_blkBytes_14), ([], bzWriteOpen_blkBytes_15), ([], bzWriteOpen_blkBytes_16), ([], bzWriteOpen_blkBytes_17), ([], bzWriteOpen_blkBytes_18), ([], bzWriteOpen_blkBytes_19), ([], bzWriteOpen_blkBytes_20), ([], bzWriteOpen_blkBytes_21), ([], bzWriteOpen_blkBytes_22)])

private def bzWriteOpenTail : List (BitVec 8) := []

private theorem bzWriteOpen_meta_ok :
    checkFnCertMeta bZ2_bzWriteOpenAtom bzWriteOpenMachCFG bzWriteOpenHints bzWriteOpenIR bzWriteOpenChunks bzWriteOpenTail bzWriteOpenBlockOffs = true := by
  decide +kernel

private theorem bzWriteOpen_blk0_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_0 bzWriteOpen_blk_0 = true := by
  decide +kernel
private theorem bzWriteOpen_blk0_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 0 bzWriteOpen_blk_0 == some bzWriteOpen_ir_0) = true := by
  decide +kernel
private theorem bzWriteOpen_blk1_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_1 bzWriteOpen_blk_1 = true := by
  decide +kernel
private theorem bzWriteOpen_blk1_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 1 bzWriteOpen_blk_1 == some bzWriteOpen_ir_1) = true := by
  decide +kernel
private theorem bzWriteOpen_blk2_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_2 bzWriteOpen_blk_2 = true := by
  decide +kernel
private theorem bzWriteOpen_blk2_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 2 bzWriteOpen_blk_2 == some bzWriteOpen_ir_2) = true := by
  decide +kernel
private theorem bzWriteOpen_blk3_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_3 bzWriteOpen_blk_3 = true := by
  decide +kernel
private theorem bzWriteOpen_blk3_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 3 bzWriteOpen_blk_3 == some bzWriteOpen_ir_3) = true := by
  decide +kernel
private theorem bzWriteOpen_blk4_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_4 bzWriteOpen_blk_4 = true := by
  decide +kernel
private theorem bzWriteOpen_blk4_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 4 bzWriteOpen_blk_4 == some bzWriteOpen_ir_4) = true := by
  decide +kernel
private theorem bzWriteOpen_blk5_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_5 bzWriteOpen_blk_5 = true := by
  decide +kernel
private theorem bzWriteOpen_blk5_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 5 bzWriteOpen_blk_5 == some bzWriteOpen_ir_5) = true := by
  decide +kernel
private theorem bzWriteOpen_blk6_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_6 bzWriteOpen_blk_6 = true := by
  decide +kernel
private theorem bzWriteOpen_blk6_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 6 bzWriteOpen_blk_6 == some bzWriteOpen_ir_6) = true := by
  decide +kernel
private theorem bzWriteOpen_blk7_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_7 bzWriteOpen_blk_7 = true := by
  decide +kernel
private theorem bzWriteOpen_blk7_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 7 bzWriteOpen_blk_7 == some bzWriteOpen_ir_7) = true := by
  decide +kernel
private theorem bzWriteOpen_blk8_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_8 bzWriteOpen_blk_8 = true := by
  decide +kernel
private theorem bzWriteOpen_blk8_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 8 bzWriteOpen_blk_8 == some bzWriteOpen_ir_8) = true := by
  decide +kernel
private theorem bzWriteOpen_blk9_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_9 bzWriteOpen_blk_9 = true := by
  decide +kernel
private theorem bzWriteOpen_blk9_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 9 bzWriteOpen_blk_9 == some bzWriteOpen_ir_9) = true := by
  decide +kernel
private theorem bzWriteOpen_blk10_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_10 bzWriteOpen_blk_10 = true := by
  decide +kernel
private theorem bzWriteOpen_blk10_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 10 bzWriteOpen_blk_10 == some bzWriteOpen_ir_10) = true := by
  decide +kernel
private theorem bzWriteOpen_blk11_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_11 bzWriteOpen_blk_11 = true := by
  decide +kernel
private theorem bzWriteOpen_blk11_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 11 bzWriteOpen_blk_11 == some bzWriteOpen_ir_11) = true := by
  decide +kernel
private theorem bzWriteOpen_blk12_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_12 bzWriteOpen_blk_12 = true := by
  decide +kernel
private theorem bzWriteOpen_blk12_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 12 bzWriteOpen_blk_12 == some bzWriteOpen_ir_12) = true := by
  decide +kernel
private theorem bzWriteOpen_blk13_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_13 bzWriteOpen_blk_13 = true := by
  decide +kernel
private theorem bzWriteOpen_blk13_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 13 bzWriteOpen_blk_13 == some bzWriteOpen_ir_13) = true := by
  decide +kernel
private theorem bzWriteOpen_blk14_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_14 bzWriteOpen_blk_14 = true := by
  decide +kernel
private theorem bzWriteOpen_blk14_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 14 bzWriteOpen_blk_14 == some bzWriteOpen_ir_14) = true := by
  decide +kernel
private theorem bzWriteOpen_blk15_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_15 bzWriteOpen_blk_15 = true := by
  decide +kernel
private theorem bzWriteOpen_blk15_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 15 bzWriteOpen_blk_15 == some bzWriteOpen_ir_15) = true := by
  decide +kernel
private theorem bzWriteOpen_blk16_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_16 bzWriteOpen_blk_16 = true := by
  decide +kernel
private theorem bzWriteOpen_blk16_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 16 bzWriteOpen_blk_16 == some bzWriteOpen_ir_16) = true := by
  decide +kernel
private theorem bzWriteOpen_blk17_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_17 bzWriteOpen_blk_17 = true := by
  decide +kernel
private theorem bzWriteOpen_blk17_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 17 bzWriteOpen_blk_17 == some bzWriteOpen_ir_17) = true := by
  decide +kernel
private theorem bzWriteOpen_blk18_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_18 bzWriteOpen_blk_18 = true := by
  decide +kernel
private theorem bzWriteOpen_blk18_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 18 bzWriteOpen_blk_18 == some bzWriteOpen_ir_18) = true := by
  decide +kernel
private theorem bzWriteOpen_blk19_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_19 bzWriteOpen_blk_19 = true := by
  decide +kernel
private theorem bzWriteOpen_blk19_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 19 bzWriteOpen_blk_19 == some bzWriteOpen_ir_19) = true := by
  decide +kernel
private theorem bzWriteOpen_blk20_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_20 bzWriteOpen_blk_20 = true := by
  decide +kernel
private theorem bzWriteOpen_blk20_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 20 bzWriteOpen_blk_20 == some bzWriteOpen_ir_20) = true := by
  decide +kernel
private theorem bzWriteOpen_blk21_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_21 bzWriteOpen_blk_21 = true := by
  decide +kernel
private theorem bzWriteOpen_blk21_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 21 bzWriteOpen_blk_21 == some bzWriteOpen_ir_21) = true := by
  decide +kernel
private theorem bzWriteOpen_blk22_mach :
    checkFnMachBlockBytes bZ2_bzWriteOpenAtom.relocs bzWriteOpen_blkBytes_22 bzWriteOpen_blk_22 = true := by
  decide +kernel
private theorem bzWriteOpen_blk22_lift :
    (liftFnBlockFast bzWriteOpenBlockOffs bzWriteOpenHints 22 bzWriteOpen_blk_22 == some bzWriteOpen_ir_22) = true := by
  decide +kernel

theorem bzWriteOpen_decompiled :
    checkFnDecompiled bZ2_bzWriteOpenAtom bzWriteOpenMachCFG bzWriteOpenHints bzWriteOpenIR = true :=
  checkFnDecompiled_of_perBlock bzWriteOpenChunks bzWriteOpenTail bzWriteOpenBlockOffs bzWriteOpen_meta_ok
    (ListForall2.append (.cons bzWriteOpen_blk0_mach (.cons bzWriteOpen_blk1_mach (.cons bzWriteOpen_blk2_mach (.cons bzWriteOpen_blk3_mach (.cons bzWriteOpen_blk4_mach (.cons bzWriteOpen_blk5_mach (.cons bzWriteOpen_blk6_mach (.cons bzWriteOpen_blk7_mach (.cons bzWriteOpen_blk8_mach (.cons bzWriteOpen_blk9_mach (.cons bzWriteOpen_blk10_mach .nil))))))))))) (.cons bzWriteOpen_blk11_mach (.cons bzWriteOpen_blk12_mach (.cons bzWriteOpen_blk13_mach (.cons bzWriteOpen_blk14_mach (.cons bzWriteOpen_blk15_mach (.cons bzWriteOpen_blk16_mach (.cons bzWriteOpen_blk17_mach (.cons bzWriteOpen_blk18_mach (.cons bzWriteOpen_blk19_mach (.cons bzWriteOpen_blk20_mach (.cons bzWriteOpen_blk21_mach (.cons bzWriteOpen_blk22_mach .nil)))))))))))))
    (ListForall2.append_zipIdx 11 (.cons bzWriteOpen_blk0_lift (.cons bzWriteOpen_blk1_lift (.cons bzWriteOpen_blk2_lift (.cons bzWriteOpen_blk3_lift (.cons bzWriteOpen_blk4_lift (.cons bzWriteOpen_blk5_lift (.cons bzWriteOpen_blk6_lift (.cons bzWriteOpen_blk7_lift (.cons bzWriteOpen_blk8_lift (.cons bzWriteOpen_blk9_lift (.cons bzWriteOpen_blk10_lift .nil))))))))))) (.cons bzWriteOpen_blk11_lift (.cons bzWriteOpen_blk12_lift (.cons bzWriteOpen_blk13_lift (.cons bzWriteOpen_blk14_lift (.cons bzWriteOpen_blk15_lift (.cons bzWriteOpen_blk16_lift (.cons bzWriteOpen_blk17_lift (.cons bzWriteOpen_blk18_lift (.cons bzWriteOpen_blk19_lift (.cons bzWriteOpen_blk20_lift (.cons bzWriteOpen_blk21_lift (.cons bzWriteOpen_blk22_lift .nil)))))))))))))

theorem bzWriteOpen_all64 : bzWriteOpenHints.allBlockIn64 = true := by
  decide +kernel

theorem bzWriteOpen_relocs_eq : bZ2_bzWriteOpenAtom.relocs = [{ offset := 0x54, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0x94, kind := .call26, target := .sym "malloc" false, addend := 0 }, { offset := 0xec, kind := .call26, target := .sym "BZ2_bzCompressInit" false, addend := 0 }, { offset := 0x100, kind := .call26, target := .sym "free" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzCompressInit" false => [0xec]
--   .sym "ferror" false => [0x54]
--   .sym "free" false => [0x100]
--   .sym "malloc" false => [0x94]
theorem bzWriteOpen_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x54, 0x94, 0xec, 0x100], pl.veneerAt bZ2_bzWriteOpenAtom.id off = none) :
    ∀ r ∈ bZ2_bzWriteOpenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteOpenAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzWriteOpenAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x54, 0x94, 0xec, 0x100].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzWriteOpen_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzWriteOpenAtom.id off = none)
    (hoffs : (bZ2_bzWriteOpenAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzWriteOpenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteOpenAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzWriteOpen
