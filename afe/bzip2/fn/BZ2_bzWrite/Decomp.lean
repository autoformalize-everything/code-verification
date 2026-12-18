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
# Decompiled `LowIR` + Translation Certificate for `bzWrite` (`.text.BZ2_bzWrite`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzWrite

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzCompress (2 args -> 1 rets)
-- SymId 1: ferror (1 args -> 1 rets)
-- SymId 2: fwrite (4 args -> 1 rets)

private def bzWrite_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf8#8, 0x5f#8, 0x01#8, 0xa9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0x40#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffc0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x8#64 } }

private def bzWrite_blkBytes_1 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWrite_blk_1 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzWrite_blkBytes_2 : List (BitVec 8) :=
  [0x73#8, 0x02#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_2 : FnMachBlock :=
  { startOff := 32,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x4c#64 } }

private def bzWrite_blkBytes_3 : List (BitVec 8) :=
  [0x7f#8, 0xea#8, 0x13#8, 0xb9#8, 0x22#8, 0x02#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_3 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x44#64 } }

private def bzWrite_blkBytes_4 : List (BitVec 8) :=
  [0x03#8, 0x02#8, 0xf8#8, 0x37#8]

@[expose] def bzWrite_blk_4 : FnMachBlock :=
  { startOff := 44,
    insts := [
    ],
    term := some { inst := .tbz .W32 true (.gpr 3#5) 31 0x40#64 } }

private def bzWrite_blkBytes_5 : List (BitVec 8) :=
  [0x88#8, 0x72#8, 0x82#8, 0x52#8, 0x68#8, 0x6a#8, 0x68#8, 0x38#8, 0x88#8, 0x02#8, 0x00#8, 0x34#8]

@[expose] def bzWrite_blk_5 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1394#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x50#64 } }

private def bzWrite_blkBytes_6 : List (BitVec 8) :=
  [0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0xf6#8, 0x03#8, 0x03#8, 0x2a#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x02#8, 0x00#8, 0x34#8]

@[expose] def bzWrite_blk_6 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "ferror" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0x50#64 } }

private def bzWrite_blkBytes_7 : List (BitVec 8) :=
  [0x75#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_7 : FnMachBlock :=
  { startOff := 84,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0xc#64 } }

private def bzWrite_blkBytes_8 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWrite_blk_8 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzWrite_blkBytes_9 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8, 0x68#8, 0xea#8, 0x13#8, 0xb9#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWrite_blk_9 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .b 0xd8#64 } }

private def bzWrite_blkBytes_10 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_10 : FnMachBlock :=
  { startOff := 108,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def bzWrite_blkBytes_11 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWrite_blk_11 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzWrite_blkBytes_12 : List (BitVec 8) :=
  [0x53#8, 0x06#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_12 : FnMachBlock :=
  { startOff := 120,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0xc8#64 } }

private def bzWrite_blkBytes_13 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0x68#8, 0xea#8, 0x13#8, 0xb9#8, 0x2f#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWrite_blk_13 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .b 0xbc#64 } }

private def bzWrite_blkBytes_14 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_14 : FnMachBlock :=
  { startOff := 136,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def bzWrite_blkBytes_15 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWrite_blk_15 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzWrite_blkBytes_16 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x68#8, 0xea#8, 0x13#8, 0xb9#8, 0x29#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWrite_blk_16 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .b 0xa4#64 } }

private def bzWrite_blkBytes_17 : List (BitVec 8) :=
  [0x36#8, 0x04#8, 0x00#8, 0x34#8]

@[expose] def bzWrite_blk_17 : FnMachBlock :=
  { startOff := 160,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 22#5) 0x84#64 } }

private def bzWrite_blkBytes_18 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x16#8, 0x2a#8, 0x16#8, 0x73#8, 0x82#8, 0x52#8, 0x77#8, 0x22#8, 0x00#8, 0x91#8, 0x18#8, 0x71#8, 0x82#8, 0x52#8, 0x68#8, 0xa2#8, 0x13#8, 0xb9#8, 0x74#8, 0xce#8, 0x09#8, 0xf9#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWrite_blk_18 : FnMachBlock :=
  { startOff := 164,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 22#5) 0x1398#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 19#5) 8#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 24#5) 0x1388#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x13a0#64) },
      { inst := .str .X64 (.gpr 20#5) (.Offset (.gpr 19#5) 0x1398#64) }
    ],
    term := some { inst := .b 0xc#64 } }

private def bzWrite_blkBytes_19 : List (BitVec 8) :=
  [0x68#8, 0xa2#8, 0x53#8, 0xb9#8, 0x08#8, 0x03#8, 0x00#8, 0x34#8]

@[expose] def bzWrite_blk_19 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13a0#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x60#64 } }

private def bzWrite_blkBytes_20 : List (BitVec 8) :=
  [0x60#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x78#8, 0xba#8, 0x13#8, 0xb9#8, 0x77#8, 0xda#8, 0x09#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x04#8, 0x00#8, 0x71#8, 0xa1#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzWrite_blk_20 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.gpr 19#5) 0x13b8#64) },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.gpr 19#5) 0x13b0#64) },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzCompress" false) 2 1 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x54#64 } }

private def bzWrite_blkBytes_21 : List (BitVec 8) :=
  [0x68#8, 0xba#8, 0x53#8, 0xb9#8, 0x09#8, 0x7d#8, 0x03#8, 0x53#8, 0x3f#8, 0xc1#8, 0x09#8, 0x71#8, 0x88#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def bzWrite_blk_21 : FnMachBlock :=
  { startOff := 228,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13b8#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 8#5) 3 31 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 624#12 false }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffd0#64 } }

private def bzWrite_blkBytes_22 : List (BitVec 8) :=
  [0x63#8, 0x02#8, 0x40#8, 0xf9#8, 0x14#8, 0x03#8, 0x08#8, 0xcb#8, 0x60#8, 0x22#8, 0x00#8, 0x91#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x9f#8, 0x02#8, 0x00#8, 0x6b#8, 0x21#8, 0xfa#8, 0xff#8, 0x54#8]

@[expose] def bzWrite_blk_22 : FnMachBlock :=
  { startOff := 244,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 20#5) (.gpr 24#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 8#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "fwrite" false) 4 1 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffff44#64 } }

private def bzWrite_blkBytes_23 : List (BitVec 8) :=
  [0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0xfd#8, 0xff#8, 0x34#8]

@[expose] def bzWrite_blk_23 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "ferror" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0xffffffffffffffa4#64 } }

private def bzWrite_blkBytes_24 : List (BitVec 8) :=
  [0xcd#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzWrite_blk_24 : FnMachBlock :=
  { startOff := 288,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff34#64 } }

private def bzWrite_blkBytes_25 : List (BitVec 8) :=
  [0x55#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_25 : FnMachBlock :=
  { startOff := 292,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x8#64 } }

private def bzWrite_blkBytes_26 : List (BitVec 8) :=
  [0xbf#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWrite_blk_26 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzWrite_blkBytes_27 : List (BitVec 8) :=
  [0x7f#8, 0xea#8, 0x13#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWrite_blk_27 : FnMachBlock :=
  { startOff := 300,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def bzWrite_blkBytes_28 : List (BitVec 8) :=
  [0x55#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWrite_blk_28 : FnMachBlock :=
  { startOff := 308,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x8#64 } }

private def bzWrite_blkBytes_29 : List (BitVec 8) :=
  [0xa0#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWrite_blk_29 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzWrite_blkBytes_30 : List (BitVec 8) :=
  [0x60#8, 0xea#8, 0x13#8, 0xb9#8]

@[expose] def bzWrite_blk_30 : FnMachBlock :=
  { startOff := 316,
    insts := [
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := none }

private def bzWrite_blkBytes_31 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzWrite_blk_31 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x40#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzWriteMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzCompress" false, 2, 1), (.sym "ferror" false, 1, 1), (.sym "fwrite" false, 4, 1)],
    blocks := (List.append [bzWrite_blk_0, bzWrite_blk_1, bzWrite_blk_2, bzWrite_blk_3, bzWrite_blk_4, bzWrite_blk_5, bzWrite_blk_6, bzWrite_blk_7, bzWrite_blk_8, bzWrite_blk_9, bzWrite_blk_10, bzWrite_blk_11, bzWrite_blk_12, bzWrite_blk_13, bzWrite_blk_14, bzWrite_blk_15] [bzWrite_blk_16, bzWrite_blk_17, bzWrite_blk_18, bzWrite_blk_19, bzWrite_blk_20, bzWrite_blk_21, bzWrite_blk_22, bzWrite_blk_23, bzWrite_blk_24, bzWrite_blk_25, bzWrite_blk_26, bzWrite_blk_27, bzWrite_blk_28, bzWrite_blk_29, bzWrite_blk_30, bzWrite_blk_31]) }

@[expose] def bzWrite_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzWrite_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [], hasFlags := false }
]

@[expose] def bzWriteHints : FnHints :=
  { layout := {
      frameSize := 64,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8, .slot 4 32 8, .slot 5 40 8, .slot 6 48 8, .slot 7 56 8] },
    blockIns := (List.append bzWrite_blockIns_c0 bzWrite_blockIns_c1),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def bzWrite_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3]  -- %5
    ],
    term := .condBr (.eqZero64 5) 2 [0, 5, 3, 2] 1 [5, 0, 3, 2] }

-- Block 1 (%0=x0, %1=x19, %2=x2, %3=x3)
@[expose] def bzWrite_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .store .W32 4 0  -- effect
    ],
    term := .jump 2 [3, 4, 2, 1] }

-- Block 2 (%0=x19, %1=x0, %2=x2, %3=x3)
@[expose] def bzWrite_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 10 [2, 3] 3 [3, 1, 2, 0] }

-- Block 3 (%0=x19, %1=x2, %2=x0, %3=x3)
@[expose] def bzWrite_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.eqZero64 5) 10 [4, 6] 4 [3, 4, 6, 5] }

-- Block 4 (%0=x3, %1=x0, %2=x19, %3=x2)
@[expose] def bzWrite_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitOne64 3 31) 10 [2, 1] 5 [1, 2, 3, 0] }

-- Block 5 (%0=x19, %1=x0, %2=x3, %3=x2)
@[expose] def bzWrite_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1394#32) [],  -- %4
      .pure .zext32to64 [0],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .B8 false false 0  -- %7
    ],
    term := .condBr (.eqZero32 0) 14 [6, 7] 6 [6, 7, 5, 4] }

-- Block 6 (%0=x0, %1=x19, %2=x3, %3=x2)
@[expose] def bzWrite_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .load .X64 false true 4,  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [5],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 7],  -- %11
      .call 1 [5] 1,  -- %12
      .pure .trunc64to32 [0],  -- %13
      .pure .zext32to64 [4]  -- %14
    ],
    term := .condBr (.eqZero32 1) 17 [0, 9, 13, 3] 7 [9, 13] }

-- Block 7 (%0=x21, %1=x19)
@[expose] def bzWrite_ir_7 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 9 [0] 8 [1, 0] }

-- Block 8 (%0=x21, %1=x19)
@[expose] def bzWrite_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 9 [1] }

-- Block 9 (%0=x19)
@[expose] def bzWrite_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %1
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .store .W32 0 2  -- effect
    ],
    term := .jump 31 [] }

-- Block 10 (%0=x0, %1=x19)
@[expose] def bzWrite_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 12 [0] 11 [1, 0] }

-- Block 11 (%0=x0, %1=x19)
@[expose] def bzWrite_ir_11 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 12 [1] }

-- Block 12 (%0=x19)
@[expose] def bzWrite_ir_12 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 31 [] 13 [0] }

-- Block 13 (%0=x19)
@[expose] def bzWrite_ir_13 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %1
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .store .W32 0 2  -- effect
    ],
    term := .jump 31 [] }

-- Block 14 (%0=x0, %1=x19)
@[expose] def bzWrite_ir_14 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 16 [0] 15 [1, 0] }

-- Block 15 (%0=x0, %1=x19)
@[expose] def bzWrite_ir_15 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 16 [1] }

-- Block 16 (%0=x19)
@[expose] def bzWrite_ir_16 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %1
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .store .W32 0 2  -- effect
    ],
    term := .jump 31 [] }

-- Block 17 (%0=x22, %1=x21, %2=x19, %3=x20)
@[expose] def bzWrite_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.eqZero32 0) 25 [3, 2] 18 [4, 2, 1, 3] }

-- Block 18 (%0=x22, %1=x19, %2=x20, %3=x21)
@[expose] def bzWrite_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .pure .trunc64to32 [4],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const32 0x1398#32) [],  -- %7
      .pure (.const64 0x8#64) [],  -- %8
      .pure .add64 [7, 0],  -- %9
      .pure (.const32 0x1388#32) [],  -- %10
      .pure (.const64 0x13a0#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .store .W32 0 6,  -- effect
      .pure (.const64 0x1398#64) [],  -- %13
      .pure .add64 [12, 0],  -- %14
      .store .X64 0 12,  -- effect
      .pure .zext32to64 [7],  -- %15
      .pure .zext32to64 [5]  -- %16
    ],
    term := .jump 20 [15, 1, 0, 7, 13] }

-- Block 19 (%0=x19, %1=x21, %2=x22, %3=x24, %4=x23)
@[expose] def bzWrite_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13a0#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0  -- %7
    ],
    term := .condBr (.eqZero32 0) 25 [6, 7] 20 [7, 5, 4, 3, 6] }

-- Block 20 (%0=x19, %1=x22, %2=x24, %3=x23, %4=x21)
@[expose] def bzWrite_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [4, 3],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure (.const64 0x13b8#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.const64 0x13b0#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .store .X64 0 10,  -- effect
      .pure .zext32to64 [5],  -- %14
      .call 0 [9, 0] 1,  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 28 [15, 19, 4] 21 [19, 17, 15, 18, 16] }

-- Block 21 (%0=x19, %1=x24, %2=x21, %3=x22, %4=x23)
@[expose] def bzWrite_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13b8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.lsr32Imm 3) [0],  -- %8
      .pure (.const32 0x270#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure .zext32to64 [4]  -- %12
    ],
    term := .condBr (.flags .HI 1) 19 [12, 10, 9, 11, 8] 22 [12, 11, 0, 10, 9, 8] }

-- Block 22 (%0=x19, %1=x24, %2=x8, %3=x21, %4=x22, %5=x23)
@[expose] def bzWrite_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 5,  -- %6
      .pure .sub64 [5, 4],  -- %7
      .pure (.const64 0x8#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 4],  -- %12
      .pure .zext32to64 [2],  -- %13
      .call 2 [4, 0, 1, 7] 1,  -- %14
      .pure .trunc64to32 [7],  -- %15
      .pure .trunc64to32 [1],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .NE 0) 7 [15, 18] 23 [18, 15, 14, 17, 13] }

-- Block 23 (%0=x19, %1=x21, %2=x22, %3=x24, %4=x23)
@[expose] def bzWrite_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 4,  -- %5
      .call 1 [0] 1,  -- %6
      .pure .trunc64to32 [0]  -- %7
    ],
    term := .condBr (.eqZero32 0) 19 [7, 6, 5, 4, 3] 24 [6, 7] }

-- Block 24 (%0=x21, %1=x19)
@[expose] def bzWrite_ir_24 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .jump 7 [1, 0] }

-- Block 25 (%0=x21, %1=x19)
@[expose] def bzWrite_ir_25 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 27 [0] 26 [1, 0] }

-- Block 26 (%0=x21, %1=x19)
@[expose] def bzWrite_ir_26 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 27 [1] }

-- Block 27 (%0=x19)
@[expose] def bzWrite_ir_27 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .pure (.const32 0x0#32) [],  -- %3
      .store .W32 1 0  -- effect
    ],
    term := .jump 31 [] }

-- Block 28 (%0=x21, %1=x19, %2=x0)
@[expose] def bzWrite_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 30 [1, 0] 29 [2, 0, 1] }

-- Block 29 (%0=x21, %1=x0, %2=x19)
@[expose] def bzWrite_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 30 [1, 2] }

-- Block 30 (%0=x19, %1=x0)
@[expose] def bzWrite_ir_30 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .store .W32 1 0  -- effect
    ],
    term := .jump 31 [] }

-- Block 31 (no params)
@[expose] def bzWrite_ir_31 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def bzWriteIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := (List.append [bzWrite_ir_0, bzWrite_ir_1, bzWrite_ir_2, bzWrite_ir_3, bzWrite_ir_4, bzWrite_ir_5, bzWrite_ir_6, bzWrite_ir_7, bzWrite_ir_8, bzWrite_ir_9, bzWrite_ir_10, bzWrite_ir_11, bzWrite_ir_12, bzWrite_ir_13, bzWrite_ir_14, bzWrite_ir_15] [bzWrite_ir_16, bzWrite_ir_17, bzWrite_ir_18, bzWrite_ir_19, bzWrite_ir_20, bzWrite_ir_21, bzWrite_ir_22, bzWrite_ir_23, bzWrite_ir_24, bzWrite_ir_25, bzWrite_ir_26, bzWrite_ir_27, bzWrite_ir_28, bzWrite_ir_29, bzWrite_ir_30, bzWrite_ir_31]) }

private def bzWriteBlockOffs : List Nat := (List.append [0, 28, 32, 36, 44, 48, 60, 84, 88, 96, 108, 112, 120, 124, 136, 140] [148, 160, 164, 192, 200, 228, 244, 276, 288, 292, 296, 300, 308, 312, 316, 320])

private def bzWriteChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bzWrite_blkBytes_0), ([], bzWrite_blkBytes_1), ([], bzWrite_blkBytes_2), ([], bzWrite_blkBytes_3), ([], bzWrite_blkBytes_4), ([], bzWrite_blkBytes_5), ([], bzWrite_blkBytes_6), ([], bzWrite_blkBytes_7), ([], bzWrite_blkBytes_8), ([], bzWrite_blkBytes_9), ([], bzWrite_blkBytes_10), ([], bzWrite_blkBytes_11), ([], bzWrite_blkBytes_12), ([], bzWrite_blkBytes_13), ([], bzWrite_blkBytes_14), ([], bzWrite_blkBytes_15)] [([], bzWrite_blkBytes_16), ([], bzWrite_blkBytes_17), ([], bzWrite_blkBytes_18), ([], bzWrite_blkBytes_19), ([], bzWrite_blkBytes_20), ([], bzWrite_blkBytes_21), ([], bzWrite_blkBytes_22), ([], bzWrite_blkBytes_23), ([], bzWrite_blkBytes_24), ([], bzWrite_blkBytes_25), ([], bzWrite_blkBytes_26), ([], bzWrite_blkBytes_27), ([], bzWrite_blkBytes_28), ([], bzWrite_blkBytes_29), ([], bzWrite_blkBytes_30), ([], bzWrite_blkBytes_31)])

private def bzWriteTail : List (BitVec 8) := []

private theorem bzWrite_meta_ok :
    checkFnCertMeta bZ2_bzWriteAtom bzWriteMachCFG bzWriteHints bzWriteIR bzWriteChunks bzWriteTail bzWriteBlockOffs = true := by
  decide +kernel

private theorem bzWrite_blk0_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_0 bzWrite_blk_0 = true := by
  decide +kernel
private theorem bzWrite_blk0_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 0 bzWrite_blk_0 == some bzWrite_ir_0) = true := by
  decide +kernel
private theorem bzWrite_blk1_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_1 bzWrite_blk_1 = true := by
  decide +kernel
private theorem bzWrite_blk1_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 1 bzWrite_blk_1 == some bzWrite_ir_1) = true := by
  decide +kernel
private theorem bzWrite_blk2_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_2 bzWrite_blk_2 = true := by
  decide +kernel
private theorem bzWrite_blk2_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 2 bzWrite_blk_2 == some bzWrite_ir_2) = true := by
  decide +kernel
private theorem bzWrite_blk3_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_3 bzWrite_blk_3 = true := by
  decide +kernel
private theorem bzWrite_blk3_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 3 bzWrite_blk_3 == some bzWrite_ir_3) = true := by
  decide +kernel
private theorem bzWrite_blk4_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_4 bzWrite_blk_4 = true := by
  decide +kernel
private theorem bzWrite_blk4_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 4 bzWrite_blk_4 == some bzWrite_ir_4) = true := by
  decide +kernel
private theorem bzWrite_blk5_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_5 bzWrite_blk_5 = true := by
  decide +kernel
private theorem bzWrite_blk5_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 5 bzWrite_blk_5 == some bzWrite_ir_5) = true := by
  decide +kernel
private theorem bzWrite_blk6_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_6 bzWrite_blk_6 = true := by
  decide +kernel
private theorem bzWrite_blk6_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 6 bzWrite_blk_6 == some bzWrite_ir_6) = true := by
  decide +kernel
private theorem bzWrite_blk7_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_7 bzWrite_blk_7 = true := by
  decide +kernel
private theorem bzWrite_blk7_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 7 bzWrite_blk_7 == some bzWrite_ir_7) = true := by
  decide +kernel
private theorem bzWrite_blk8_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_8 bzWrite_blk_8 = true := by
  decide +kernel
private theorem bzWrite_blk8_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 8 bzWrite_blk_8 == some bzWrite_ir_8) = true := by
  decide +kernel
private theorem bzWrite_blk9_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_9 bzWrite_blk_9 = true := by
  decide +kernel
private theorem bzWrite_blk9_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 9 bzWrite_blk_9 == some bzWrite_ir_9) = true := by
  decide +kernel
private theorem bzWrite_blk10_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_10 bzWrite_blk_10 = true := by
  decide +kernel
private theorem bzWrite_blk10_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 10 bzWrite_blk_10 == some bzWrite_ir_10) = true := by
  decide +kernel
private theorem bzWrite_blk11_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_11 bzWrite_blk_11 = true := by
  decide +kernel
private theorem bzWrite_blk11_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 11 bzWrite_blk_11 == some bzWrite_ir_11) = true := by
  decide +kernel
private theorem bzWrite_blk12_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_12 bzWrite_blk_12 = true := by
  decide +kernel
private theorem bzWrite_blk12_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 12 bzWrite_blk_12 == some bzWrite_ir_12) = true := by
  decide +kernel
private theorem bzWrite_blk13_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_13 bzWrite_blk_13 = true := by
  decide +kernel
private theorem bzWrite_blk13_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 13 bzWrite_blk_13 == some bzWrite_ir_13) = true := by
  decide +kernel
private theorem bzWrite_blk14_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_14 bzWrite_blk_14 = true := by
  decide +kernel
private theorem bzWrite_blk14_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 14 bzWrite_blk_14 == some bzWrite_ir_14) = true := by
  decide +kernel
private theorem bzWrite_blk15_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_15 bzWrite_blk_15 = true := by
  decide +kernel
private theorem bzWrite_blk15_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 15 bzWrite_blk_15 == some bzWrite_ir_15) = true := by
  decide +kernel
private theorem bzWrite_blk16_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_16 bzWrite_blk_16 = true := by
  decide +kernel
private theorem bzWrite_blk16_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 16 bzWrite_blk_16 == some bzWrite_ir_16) = true := by
  decide +kernel
private theorem bzWrite_blk17_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_17 bzWrite_blk_17 = true := by
  decide +kernel
private theorem bzWrite_blk17_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 17 bzWrite_blk_17 == some bzWrite_ir_17) = true := by
  decide +kernel
private theorem bzWrite_blk18_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_18 bzWrite_blk_18 = true := by
  decide +kernel
private theorem bzWrite_blk18_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 18 bzWrite_blk_18 == some bzWrite_ir_18) = true := by
  decide +kernel
private theorem bzWrite_blk19_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_19 bzWrite_blk_19 = true := by
  decide +kernel
private theorem bzWrite_blk19_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 19 bzWrite_blk_19 == some bzWrite_ir_19) = true := by
  decide +kernel
private theorem bzWrite_blk20_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_20 bzWrite_blk_20 = true := by
  decide +kernel
private theorem bzWrite_blk20_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 20 bzWrite_blk_20 == some bzWrite_ir_20) = true := by
  decide +kernel
private theorem bzWrite_blk21_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_21 bzWrite_blk_21 = true := by
  decide +kernel
private theorem bzWrite_blk21_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 21 bzWrite_blk_21 == some bzWrite_ir_21) = true := by
  decide +kernel
private theorem bzWrite_blk22_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_22 bzWrite_blk_22 = true := by
  decide +kernel
private theorem bzWrite_blk22_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 22 bzWrite_blk_22 == some bzWrite_ir_22) = true := by
  decide +kernel
private theorem bzWrite_blk23_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_23 bzWrite_blk_23 = true := by
  decide +kernel
private theorem bzWrite_blk23_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 23 bzWrite_blk_23 == some bzWrite_ir_23) = true := by
  decide +kernel
private theorem bzWrite_blk24_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_24 bzWrite_blk_24 = true := by
  decide +kernel
private theorem bzWrite_blk24_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 24 bzWrite_blk_24 == some bzWrite_ir_24) = true := by
  decide +kernel
private theorem bzWrite_blk25_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_25 bzWrite_blk_25 = true := by
  decide +kernel
private theorem bzWrite_blk25_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 25 bzWrite_blk_25 == some bzWrite_ir_25) = true := by
  decide +kernel
private theorem bzWrite_blk26_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_26 bzWrite_blk_26 = true := by
  decide +kernel
private theorem bzWrite_blk26_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 26 bzWrite_blk_26 == some bzWrite_ir_26) = true := by
  decide +kernel
private theorem bzWrite_blk27_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_27 bzWrite_blk_27 = true := by
  decide +kernel
private theorem bzWrite_blk27_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 27 bzWrite_blk_27 == some bzWrite_ir_27) = true := by
  decide +kernel
private theorem bzWrite_blk28_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_28 bzWrite_blk_28 = true := by
  decide +kernel
private theorem bzWrite_blk28_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 28 bzWrite_blk_28 == some bzWrite_ir_28) = true := by
  decide +kernel
private theorem bzWrite_blk29_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_29 bzWrite_blk_29 = true := by
  decide +kernel
private theorem bzWrite_blk29_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 29 bzWrite_blk_29 == some bzWrite_ir_29) = true := by
  decide +kernel
private theorem bzWrite_blk30_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_30 bzWrite_blk_30 = true := by
  decide +kernel
private theorem bzWrite_blk30_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 30 bzWrite_blk_30 == some bzWrite_ir_30) = true := by
  decide +kernel
private theorem bzWrite_blk31_mach :
    checkFnMachBlockBytes bZ2_bzWriteAtom.relocs bzWrite_blkBytes_31 bzWrite_blk_31 = true := by
  decide +kernel
private theorem bzWrite_blk31_lift :
    (liftFnBlockFast bzWriteBlockOffs bzWriteHints 31 bzWrite_blk_31 == some bzWrite_ir_31) = true := by
  decide +kernel

theorem bzWrite_decompiled :
    checkFnDecompiled bZ2_bzWriteAtom bzWriteMachCFG bzWriteHints bzWriteIR = true :=
  checkFnDecompiled_of_perBlock bzWriteChunks bzWriteTail bzWriteBlockOffs bzWrite_meta_ok
    (ListForall2.append (.cons bzWrite_blk0_mach (.cons bzWrite_blk1_mach (.cons bzWrite_blk2_mach (.cons bzWrite_blk3_mach (.cons bzWrite_blk4_mach (.cons bzWrite_blk5_mach (.cons bzWrite_blk6_mach (.cons bzWrite_blk7_mach (.cons bzWrite_blk8_mach (.cons bzWrite_blk9_mach (.cons bzWrite_blk10_mach (.cons bzWrite_blk11_mach (.cons bzWrite_blk12_mach (.cons bzWrite_blk13_mach (.cons bzWrite_blk14_mach (.cons bzWrite_blk15_mach .nil)))))))))))))))) (.cons bzWrite_blk16_mach (.cons bzWrite_blk17_mach (.cons bzWrite_blk18_mach (.cons bzWrite_blk19_mach (.cons bzWrite_blk20_mach (.cons bzWrite_blk21_mach (.cons bzWrite_blk22_mach (.cons bzWrite_blk23_mach (.cons bzWrite_blk24_mach (.cons bzWrite_blk25_mach (.cons bzWrite_blk26_mach (.cons bzWrite_blk27_mach (.cons bzWrite_blk28_mach (.cons bzWrite_blk29_mach (.cons bzWrite_blk30_mach (.cons bzWrite_blk31_mach .nil)))))))))))))))))
    (ListForall2.append_zipIdx 16 (.cons bzWrite_blk0_lift (.cons bzWrite_blk1_lift (.cons bzWrite_blk2_lift (.cons bzWrite_blk3_lift (.cons bzWrite_blk4_lift (.cons bzWrite_blk5_lift (.cons bzWrite_blk6_lift (.cons bzWrite_blk7_lift (.cons bzWrite_blk8_lift (.cons bzWrite_blk9_lift (.cons bzWrite_blk10_lift (.cons bzWrite_blk11_lift (.cons bzWrite_blk12_lift (.cons bzWrite_blk13_lift (.cons bzWrite_blk14_lift (.cons bzWrite_blk15_lift .nil)))))))))))))))) (.cons bzWrite_blk16_lift (.cons bzWrite_blk17_lift (.cons bzWrite_blk18_lift (.cons bzWrite_blk19_lift (.cons bzWrite_blk20_lift (.cons bzWrite_blk21_lift (.cons bzWrite_blk22_lift (.cons bzWrite_blk23_lift (.cons bzWrite_blk24_lift (.cons bzWrite_blk25_lift (.cons bzWrite_blk26_lift (.cons bzWrite_blk27_lift (.cons bzWrite_blk28_lift (.cons bzWrite_blk29_lift (.cons bzWrite_blk30_lift (.cons bzWrite_blk31_lift .nil)))))))))))))))))

theorem bzWrite_all64 : bzWriteHints.allBlockIn64 = true := by
  decide +kernel

theorem bzWrite_relocs_eq : bZ2_bzWriteAtom.relocs = [{ offset := 0x4c, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0xd8, kind := .call26, target := .sym "BZ2_bzCompress" false, addend := 0 }, { offset := 0x108, kind := .call26, target := .sym "fwrite" false, addend := 0 }, { offset := 0x118, kind := .call26, target := .sym "ferror" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzCompress" false => [0xd8]
--   .sym "ferror" false => [0x4c, 0x118]
--   .sym "fwrite" false => [0x108]
theorem bzWrite_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x4c, 0xd8, 0x108, 0x118], pl.veneerAt bZ2_bzWriteAtom.id off = none) :
    ∀ r ∈ bZ2_bzWriteAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzWriteAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x4c, 0xd8, 0x108, 0x118].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzWrite_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzWriteAtom.id off = none)
    (hoffs : (bZ2_bzWriteAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzWriteAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzWrite
