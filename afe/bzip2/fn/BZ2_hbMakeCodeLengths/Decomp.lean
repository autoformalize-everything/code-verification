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
# Decompiled `LowIR` + Translation Certificate for `hbMakeCodeLengths` (`.text.BZ2_hbMakeCodeLengths`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Huffman

-- SymId 0: BZ2_bz__AssertH__fail (1 args -> 0 rets)
-- SymId 1: memset (3 args -> 1 rets)

private def hbMakeCodeLengths_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xff#8, 0x43#8, 0x11#8, 0xd1#8, 0xf3#8, 0x03#8, 0x03#8, 0x2a#8, 0xf4#8, 0x03#8, 0x02#8, 0x2a#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x5f#8, 0x04#8, 0x00#8, 0x71#8, 0xf7#8, 0x03#8, 0x02#8, 0x2a#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1#12 true },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1104#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 2#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def hbMakeCodeLengths_blkBytes_1 : List (BitVec 8) :=
  [0xe8#8, 0xa3#8, 0x20#8, 0x91#8, 0x09#8, 0x20#8, 0x80#8, 0x52#8, 0xea#8, 0x03#8, 0x17#8, 0xaa#8, 0x08#8, 0x11#8, 0x00#8, 0x91#8]

@[expose] def hbMakeCodeLengths_blk_1 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 2088#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x100#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 4#12 false }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_2 : List (BitVec 8) :=
  [0x2b#8, 0x44#8, 0x40#8, 0xb8#8, 0x6c#8, 0x5d#8, 0x18#8, 0x53#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x2b#8, 0x01#8, 0x8c#8, 0x1a#8, 0x4a#8, 0x05#8, 0x00#8, 0xf1#8, 0x0b#8, 0x45#8, 0x00#8, 0xb8#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_2 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.PostIndex (.gpr 1#5) 0x4#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 12#5) (.gpr 11#5) 24 23 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 11#5) (.gpr 9#5) (.gpr 12#5) .EQ },
      { inst := .addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.PostIndex (.gpr 8#5) 0x4#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

private def hbMakeCodeLengths_blkBytes_3 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0x9f#8, 0x06#8, 0x00#8, 0x71#8, 0xff#8, 0x3b#8, 0x10#8, 0xb9#8, 0xff#8, 0x2b#8, 0x08#8, 0xb9#8, 0xe8#8, 0x1b#8, 0x00#8, 0xb9#8, 0x0b#8, 0x19#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_3 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 20#5) 1#12 false },
      { inst := .str .W32 (.xzr) (.Offset (.sp) 0x1038#64) },
      { inst := .str .W32 (.xzr) (.Offset (.sp) 0x828#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x18#64) }
    ],
    term := some { inst := .bCond .LT 0x320#64 } }

private def hbMakeCodeLengths_blkBytes_4 : List (BitVec 8) :=
  [0xe9#8, 0xf6#8, 0x7e#8, 0xd3#8, 0x88#8, 0x7e#8, 0x40#8, 0x93#8, 0x9a#8, 0x06#8, 0x00#8, 0x11#8, 0xf8#8, 0x07#8, 0x40#8, 0x91#8, 0xf9#8, 0x63#8, 0x00#8, 0x91#8, 0x5c#8, 0xf7#8, 0x7e#8, 0xd3#8, 0xe8#8, 0xa7#8, 0x00#8, 0xa9#8, 0x18#8, 0xe3#8, 0x00#8, 0x91#8, 0xfb#8, 0xa3#8, 0x20#8, 0x91#8, 0x16#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def hbMakeCodeLengths_blk_4 : FnMachBlock :=
  { startOff := 128,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 23#5) 62 61 },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 20#5) 0 31 },
      { inst := .addSubImm .W32 .ADD (.gpr 26#5) (.gpr 20#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.sp) 1#12 true },
      { inst := .addSubImm .W64 .ADD (.gpr 25#5) (.sp) 24#12 false },
      { inst := .bitfield .W64 .UBFM (.gpr 28#5) (.gpr 26#5) 62 61 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 24#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 2088#12 false },
      { inst := .moveWide .W32 .MOVN (.gpr 22#5) 0x0#16 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_5 : List (BitVec 8) :=
  [0xe2#8, 0x0b#8, 0x40#8, 0xf9#8, 0x20#8, 0x13#8, 0x00#8, 0x91#8, 0xe1#8, 0x1f#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_5 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5) 4#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xff#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "memset" false) 3 1 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0x18#64 } }

private def hbMakeCodeLengths_blkBytes_6 : List (BitVec 8) :=
  [0xec#8, 0x03#8, 0x08#8, 0xaa#8]

@[expose] def hbMakeCodeLengths_blk_6 : FnMachBlock :=
  { startOff := 196,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_7 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x17#8, 0xeb#8, 0x09#8, 0x7b#8, 0x2c#8, 0xb8#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x60#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_7 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 24#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x4c#64 } }

private def hbMakeCodeLengths_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x6a#8, 0x7b#8, 0x69#8, 0xb8#8, 0x0b#8, 0xfd#8, 0x41#8, 0xd3#8, 0x09#8, 0x7b#8, 0x28#8, 0xb8#8, 0x0d#8, 0x7b#8, 0xab#8, 0xb8#8, 0x6c#8, 0x7b#8, 0x6d#8, 0xb8#8, 0x5f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x8a#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_8 : FnMachBlock :=
  { startOff := 216,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 27#5) (.gpr 9#5) .UXTX 2) },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 8#5) 1 63 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 24#5) (.gpr 8#5) .UXTX 2) },
      { inst := .ldr .W64 .W32 true (.gpr 13#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 27#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffd0#64 } }

private def hbMakeCodeLengths_blkBytes_9 : List (BitVec 8) :=
  [0xec#8, 0x03#8, 0x08#8, 0xaa#8]

@[expose] def hbMakeCodeLengths_blk_9 : FnMachBlock :=
  { startOff := 248,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_10 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x0c#8, 0xaa#8, 0xec#8, 0x03#8, 0x0b#8, 0xaa#8, 0x6b#8, 0xfd#8, 0x41#8, 0xd3#8, 0x0d#8, 0x7b#8, 0x2e#8, 0xb8#8, 0x0d#8, 0x7b#8, 0xab#8, 0xb8#8, 0x6e#8, 0x7b#8, 0x6d#8, 0xb8#8, 0x5f#8, 0x01#8, 0x0e#8, 0x6b#8, 0x2b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_10 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 11#5) 1 63 },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 24#5) (.gpr 14#5) .UXTX 2) },
      { inst := .ldr .W64 .W32 true (.gpr 13#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 27#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffe4#64 } }

private def hbMakeCodeLengths_blkBytes_11 : List (BitVec 8) :=
  [0xeb#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def hbMakeCodeLengths_blk_11 : FnMachBlock :=
  { startOff := 284,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffac#64 } }

private def hbMakeCodeLengths_blkBytes_12 : List (BitVec 8) :=
  [0x9f#8, 0x12#8, 0x04#8, 0x71#8, 0x63#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_12 : FnMachBlock :=
  { startOff := 288,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 20#5) 260#12 false }
    ],
    term := some { inst := .bCond .CC 0xc#64 } }

private def hbMakeCodeLengths_blkBytes_13 : List (BitVec 8) :=
  [0x20#8, 0xfa#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def hbMakeCodeLengths_blk_13 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x7d1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_14 : List (BitVec 8) :=
  [0x9f#8, 0x0a#8, 0x00#8, 0x71#8, 0x4b#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_14 : FnMachBlock :=
  { startOff := 304,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 20#5) 2#12 false }
    ],
    term := some { inst := .bCond .LT 0x1e8#64 } }

private def hbMakeCodeLengths_blkBytes_15 : List (BitVec 8) :=
  [0xee#8, 0x07#8, 0x40#8, 0xf9#8, 0xe8#8, 0x03#8, 0x17#8, 0xaa#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_15 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.Offset (.sp) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .b 0x18#64 } }

private def hbMakeCodeLengths_blkBytes_16 : List (BitVec 8) :=
  [0x0b#8, 0x05#8, 0x00#8, 0xd1#8]

@[expose] def hbMakeCodeLengths_blk_16 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 1#12 false }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_17 : List (BitVec 8) :=
  [0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xe8#8, 0x03#8, 0x0a#8, 0xaa#8, 0x0e#8, 0x7b#8, 0x2b#8, 0xb8#8, 0xcd#8, 0x0d#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_17 : FnMachBlock :=
  { startOff := 328,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 2#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 2) }
    ],
    term := some { inst := .bCond .LE 0x1b8#64 } }

private def hbMakeCodeLengths_blkBytes_18 : List (BitVec 8) :=
  [0x0c#8, 0x7b#8, 0x68#8, 0xb8#8, 0xeb#8, 0x3f#8, 0x90#8, 0xb9#8, 0x0d#8, 0x09#8, 0x00#8, 0xf1#8, 0xe9#8, 0x03#8, 0x0e#8, 0xaa#8, 0x0a#8, 0x05#8, 0x00#8, 0xd1#8, 0xec#8, 0x3f#8, 0x10#8, 0xb9#8, 0x69#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_18 : FnMachBlock :=
  { startOff := 344,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 8#5) .UXTX 2) },
      { inst := .ldr .W64 .W32 true (.gpr 11#5) (.Offset (.sp) 0x103c#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 13#5) (.gpr 8#5) 2#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.sp) 0x103c#64) }
    ],
    term := some { inst := .bCond .LS 0x6c#64 } }

private def hbMakeCodeLengths_blkBytes_19 : List (BitVec 8) :=
  [0x6e#8, 0xdb#8, 0x6c#8, 0xb8#8, 0x2f#8, 0x00#8, 0x80#8, 0x52#8, 0x50#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def hbMakeCodeLengths_blk_19 : FnMachBlock :=
  { startOff := 372,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 27#5) (.gpr 12#5) .SXTW 2) },
      { inst := .moveWide .W32 .MOVZ (.gpr 15#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 16#5) 0x2#16 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_20 : List (BitVec 8) :=
  [0x12#8, 0x7e#8, 0x40#8, 0x93#8, 0x5f#8, 0x01#8, 0x12#8, 0xeb#8, 0x4d#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_20 : FnMachBlock :=
  { startOff := 384,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 18#5) (.gpr 16#5) 0 31 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 18#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x28#64 } }

private def hbMakeCodeLengths_blkBytes_21 : List (BitVec 8) :=
  [0x51#8, 0x02#8, 0x40#8, 0xb2#8, 0x12#8, 0x7b#8, 0xb2#8, 0xb8#8, 0x00#8, 0x7b#8, 0xb1#8, 0xb8#8, 0x72#8, 0x7b#8, 0x72#8, 0xb8#8, 0x60#8, 0x7b#8, 0x60#8, 0xb8#8, 0x1f#8, 0x00#8, 0x12#8, 0x6b#8, 0x31#8, 0xb2#8, 0x90#8, 0x1a#8, 0x32#8, 0x7e#8, 0x40#8, 0x93#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_21 : FnMachBlock :=
  { startOff := 396,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 17#5) (.gpr 18#5) 0x1#64 },
      { inst := .ldr .W64 .W32 true (.gpr 18#5) (.RegOffset (.gpr 24#5) (.gpr 18#5) .UXTX 2) },
      { inst := .ldr .W64 .W32 true (.gpr 0#5) (.RegOffset (.gpr 24#5) (.gpr 17#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.RegOffset (.gpr 27#5) (.gpr 18#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.RegOffset (.gpr 27#5) (.gpr 0#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 0#5) (.gpr 18#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 17#5) (.gpr 17#5) (.gpr 16#5) .LT },
      { inst := .bitfield .W64 .SBFM (.gpr 18#5) (.gpr 17#5) 0 31 }
    ],
    term := some { inst := .b 0x8#64 } }

private def hbMakeCodeLengths_blkBytes_22 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x10#8, 0x2a#8]

@[expose] def hbMakeCodeLengths_blk_22 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 16#5) .LSL 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_23 : List (BitVec 8) :=
  [0x12#8, 0x7b#8, 0xb2#8, 0xb8#8, 0x70#8, 0x7b#8, 0x72#8, 0xb8#8, 0xdf#8, 0x01#8, 0x10#8, 0x6b#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_23 : FnMachBlock :=
  { startOff := 436,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 18#5) (.RegOffset (.gpr 24#5) (.gpr 18#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.RegOffset (.gpr 27#5) (.gpr 18#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 14#5) (.gpr 16#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def hbMakeCodeLengths_blkBytes_24 : List (BitVec 8) :=
  [0x30#8, 0x7a#8, 0x1f#8, 0x53#8, 0x12#8, 0xdb#8, 0x2f#8, 0xb8#8, 0xef#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0xc1#8, 0x30#8, 0xeb#8, 0x6c#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_24 : FnMachBlock :=
  { startOff := 452,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 17#5) 31 30 },
      { inst := .str .W32 (.gpr 18#5) (.RegOffset (.gpr 24#5) (.gpr 15#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubExt .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 16#5) .SXTW 0 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffac#64 } }

private def hbMakeCodeLengths_blkBytes_25 : List (BitVec 8) :=
  [0x07#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_25 : FnMachBlock :=
  { startOff := 472,
    insts := [
    ],
    term := some { inst := .b 0x1c#64 } }

private def hbMakeCodeLengths_blkBytes_26 : List (BitVec 8) :=
  [0xec#8, 0x3f#8, 0x10#8, 0xb9#8, 0x2d#8, 0x00#8, 0x80#8, 0x52#8, 0x0e#8, 0x7b#8, 0x6a#8, 0xb8#8, 0xee#8, 0x3f#8, 0x10#8, 0xb9#8, 0x26#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_26 : FnMachBlock :=
  { startOff := 476,
    insts := [
      { inst := .str .W32 (.gpr 12#5) (.Offset (.sp) 0x103c#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0x1#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 24#5) (.gpr 10#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.sp) 0x103c#64) }
    ],
    term := some { inst := .b 0x98#64 } }

private def hbMakeCodeLengths_blkBytes_27 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x0f#8, 0x2a#8]

@[expose] def hbMakeCodeLengths_blk_27 : FnMachBlock :=
  { startOff := 496,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 15#5) .LSL 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_28 : List (BitVec 8) :=
  [0x0c#8, 0xdb#8, 0x31#8, 0xb8#8, 0x1f#8, 0x0d#8, 0x00#8, 0xf1#8, 0x0e#8, 0x7b#8, 0x6a#8, 0xb8#8, 0xec#8, 0x3f#8, 0x50#8, 0xb9#8, 0xee#8, 0x3f#8, 0x10#8, 0xb9#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_28 : FnMachBlock :=
  { startOff := 500,
    insts := [
      { inst := .str .W32 (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 17#5) .SXTW 2) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 24#5) (.gpr 10#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.sp) 0x103c#64) },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.sp) 0x103c#64) }
    ],
    term := some { inst := .bCond .NE 0xc#64 } }

private def hbMakeCodeLengths_blkBytes_29 : List (BitVec 8) :=
  [0x2d#8, 0x00#8, 0x80#8, 0x52#8, 0x1d#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_29 : FnMachBlock :=
  { startOff := 524,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0x74#64 } }

private def hbMakeCodeLengths_blkBytes_30 : List (BitVec 8) :=
  [0x6f#8, 0xdb#8, 0x6e#8, 0xb8#8, 0x30#8, 0x00#8, 0x80#8, 0x52#8, 0x51#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def hbMakeCodeLengths_blk_30 : FnMachBlock :=
  { startOff := 532,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.RegOffset (.gpr 27#5) (.gpr 14#5) .SXTW 2) },
      { inst := .moveWide .W32 .MOVZ (.gpr 16#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 17#5) 0x2#16 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_31 : List (BitVec 8) :=
  [0x20#8, 0x7e#8, 0x40#8, 0x93#8, 0xbf#8, 0x01#8, 0x00#8, 0xeb#8, 0x4d#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_31 : FnMachBlock :=
  { startOff := 544,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 0#5) (.gpr 17#5) 0 31 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 13#5) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x28#64 } }

private def hbMakeCodeLengths_blkBytes_32 : List (BitVec 8) :=
  [0x12#8, 0x00#8, 0x40#8, 0xb2#8, 0x00#8, 0x7b#8, 0xa0#8, 0xb8#8, 0x01#8, 0x7b#8, 0xb2#8, 0xb8#8, 0x60#8, 0x7b#8, 0x60#8, 0xb8#8, 0x61#8, 0x7b#8, 0x61#8, 0xb8#8, 0x3f#8, 0x00#8, 0x00#8, 0x6b#8, 0x52#8, 0xb2#8, 0x91#8, 0x1a#8, 0x40#8, 0x7e#8, 0x40#8, 0x93#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_32 : FnMachBlock :=
  { startOff := 556,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 18#5) (.gpr 0#5) 0x1#64 },
      { inst := .ldr .W64 .W32 true (.gpr 0#5) (.RegOffset (.gpr 24#5) (.gpr 0#5) .UXTX 2) },
      { inst := .ldr .W64 .W32 true (.gpr 1#5) (.RegOffset (.gpr 24#5) (.gpr 18#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.RegOffset (.gpr 27#5) (.gpr 0#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.RegOffset (.gpr 27#5) (.gpr 1#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 1#5) (.gpr 0#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 18#5) (.gpr 18#5) (.gpr 17#5) .LT },
      { inst := .bitfield .W64 .SBFM (.gpr 0#5) (.gpr 18#5) 0 31 }
    ],
    term := some { inst := .b 0x8#64 } }

private def hbMakeCodeLengths_blkBytes_33 : List (BitVec 8) :=
  [0xf2#8, 0x03#8, 0x11#8, 0x2a#8]

@[expose] def hbMakeCodeLengths_blk_33 : FnMachBlock :=
  { startOff := 592,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 17#5) .LSL 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_34 : List (BitVec 8) :=
  [0x00#8, 0x7b#8, 0xa0#8, 0xb8#8, 0x71#8, 0x7b#8, 0x60#8, 0xb8#8, 0xff#8, 0x01#8, 0x11#8, 0x6b#8, 0xeb#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_34 : FnMachBlock :=
  { startOff := 596,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 0#5) (.RegOffset (.gpr 24#5) (.gpr 0#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.RegOffset (.gpr 27#5) (.gpr 0#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0x1c#64 } }

private def hbMakeCodeLengths_blkBytes_35 : List (BitVec 8) :=
  [0x51#8, 0x7a#8, 0x1f#8, 0x53#8, 0x00#8, 0xdb#8, 0x30#8, 0xb8#8, 0xf0#8, 0x03#8, 0x12#8, 0x2a#8, 0xbf#8, 0xc1#8, 0x31#8, 0xeb#8, 0x6a#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_35 : FnMachBlock :=
  { startOff := 612,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 17#5) (.gpr 18#5) 31 30 },
      { inst := .str .W32 (.gpr 0#5) (.RegOffset (.gpr 24#5) (.gpr 16#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .addSubExt .W64 .SUBS (.xzr) (.gpr 13#5) (.gpr 17#5) .SXTW 0 }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffac#64 } }

private def hbMakeCodeLengths_blkBytes_36 : List (BitVec 8) :=
  [0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbMakeCodeLengths_blk_36 : FnMachBlock :=
  { startOff := 632,
    insts := [
    ],
    term := some { inst := .b 0x8#64 } }

private def hbMakeCodeLengths_blkBytes_37 : List (BitVec 8) :=
  [0xf2#8, 0x03#8, 0x10#8, 0x2a#8]

@[expose] def hbMakeCodeLengths_blk_37 : FnMachBlock :=
  { startOff := 636,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 16#5) .LSL 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_38 : List (BitVec 8) :=
  [0x4d#8, 0x7e#8, 0x40#8, 0x93#8]

@[expose] def hbMakeCodeLengths_blk_38 : FnMachBlock :=
  { startOff := 640,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 13#5) (.gpr 18#5) 0 31 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_39 : List (BitVec 8) :=
  [0x6f#8, 0x7b#8, 0x6b#8, 0xb8#8, 0x70#8, 0xdb#8, 0x6c#8, 0xb8#8, 0x0e#8, 0x7b#8, 0x2d#8, 0xb8#8, 0x4d#8, 0xfd#8, 0x41#8, 0xd3#8, 0x2e#8, 0x05#8, 0x00#8, 0x91#8, 0x0e#8, 0x7b#8, 0x2a#8, 0xb8#8, 0xf1#8, 0x1d#8, 0x00#8, 0x12#8, 0x12#8, 0x1e#8, 0x00#8, 0x12#8, 0xef#8, 0x5d#8, 0x18#8, 0x12#8, 0x3f#8, 0x02#8, 0x12#8, 0x6b#8, 0x10#8, 0x5e#8, 0x18#8, 0x12#8, 0x2e#8, 0xdb#8, 0x2c#8, 0xb8#8, 0x31#8, 0x82#8, 0x92#8, 0x1a#8, 0x0f#8, 0x02#8, 0x0f#8, 0x0b#8, 0x10#8, 0x7b#8, 0xad#8, 0xb8#8, 0x31#8, 0x06#8, 0x00#8, 0x11#8, 0x2e#8, 0x7b#8, 0x2b#8, 0xb8#8, 0x2f#8, 0x02#8, 0x0f#8, 0x2a#8, 0x6f#8, 0x7b#8, 0x2e#8, 0xb8#8, 0x71#8, 0x7b#8, 0x70#8, 0xb8#8, 0x36#8, 0x7b#8, 0x2e#8, 0xb8#8, 0xff#8, 0x01#8, 0x11#8, 0x6b#8, 0x4a#8, 0xf3#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_39 : FnMachBlock :=
  { startOff := 644,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.RegOffset (.gpr 27#5) (.gpr 11#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.RegOffset (.gpr 27#5) (.gpr 12#5) .SXTW 2) },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 24#5) (.gpr 13#5) .UXTX 2) },
      { inst := .bitfield .W64 .UBFM (.gpr 13#5) (.gpr 10#5) 1 63 },
      { inst := .addSubImm .W64 .ADD (.gpr 14#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 24#5) (.gpr 10#5) .UXTX 2) },
      { inst := .logicalImm .W32 .AND (.gpr 17#5) (.gpr 15#5) 0xff000000ff#64 },
      { inst := .logicalImm .W32 .AND (.gpr 18#5) (.gpr 16#5) 0xff000000ff#64 },
      { inst := .logicalImm .W32 .AND (.gpr 15#5) (.gpr 15#5) 0xffffff00ffffff00#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 17#5) (.gpr 18#5) .LSL 0 },
      { inst := .logicalImm .W32 .AND (.gpr 16#5) (.gpr 16#5) 0xffffff00ffffff00#64 },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 25#5) (.gpr 12#5) .SXTW 2) },
      { inst := .condSelect .W32 .CSEL (.gpr 17#5) (.gpr 17#5) (.gpr 18#5) .HI },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 16#5) (.gpr 15#5) .LSL 0 },
      { inst := .ldr .W64 .W32 true (.gpr 16#5) (.RegOffset (.gpr 24#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 17#5) (.gpr 17#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 25#5) (.gpr 11#5) .UXTX 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.gpr 17#5) (.gpr 15#5) .LSL 0 },
      { inst := .str .W32 (.gpr 15#5) (.RegOffset (.gpr 27#5) (.gpr 14#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.RegOffset (.gpr 27#5) (.gpr 16#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 22#5) (.RegOffset (.gpr 25#5) (.gpr 14#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xfffffffffffffe68#64 } }

private def hbMakeCodeLengths_blkBytes_40 : List (BitVec 8) :=
  [0xec#8, 0x03#8, 0x10#8, 0x2a#8, 0x0b#8, 0x05#8, 0x00#8, 0xd1#8]

@[expose] def hbMakeCodeLengths_blk_40 : FnMachBlock :=
  { startOff := 736,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 1#12 false }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_41 : List (BitVec 8) :=
  [0xf0#8, 0x03#8, 0x0b#8, 0xaa#8, 0xeb#8, 0x03#8, 0x0d#8, 0xaa#8, 0xad#8, 0xfd#8, 0x41#8, 0xd3#8, 0x0c#8, 0x7b#8, 0x30#8, 0xb8#8, 0x0c#8, 0x7b#8, 0xad#8, 0xb8#8, 0x70#8, 0x7b#8, 0x6c#8, 0xb8#8, 0xff#8, 0x01#8, 0x10#8, 0x6b#8, 0x2b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_41 : FnMachBlock :=
  { startOff := 744,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 16#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 11#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 13#5) (.gpr 13#5) 1 63 },
      { inst := .str .W32 (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 16#5) .UXTX 2) },
      { inst := .ldr .W64 .W32 true (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 13#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.RegOffset (.gpr 27#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 16#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffe4#64 } }

private def hbMakeCodeLengths_blkBytes_42 : List (BitVec 8) :=
  [0x90#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def hbMakeCodeLengths_blk_42 : FnMachBlock :=
  { startOff := 776,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffe40#64 } }

private def hbMakeCodeLengths_blkBytes_43 : List (BitVec 8) :=
  [0x3f#8, 0x0d#8, 0x08#8, 0xf1#8, 0x6b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_43 : FnMachBlock :=
  { startOff := 780,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 9#5) 515#12 false }
    ],
    term := some { inst := .bCond .LT 0xc#64 } }

private def hbMakeCodeLengths_blkBytes_44 : List (BitVec 8) :=
  [0x40#8, 0xfa#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def hbMakeCodeLengths_blk_44 : FnMachBlock :=
  { startOff := 788,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x7d2#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_45 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def hbMakeCodeLengths_blk_45 : FnMachBlock :=
  { startOff := 796,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1#16 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_46 : List (BitVec 8) :=
  [0x0a#8, 0x00#8, 0x80#8, 0x12#8, 0xeb#8, 0x03#8, 0x09#8, 0xaa#8]

@[expose] def hbMakeCodeLengths_blk_46 : FnMachBlock :=
  { startOff := 804,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 10#5) 0x0#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 11#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_47 : List (BitVec 8) :=
  [0x2b#8, 0x7b#8, 0x6b#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0xcb#8, 0xff#8, 0xff#8, 0x36#8]

@[expose] def hbMakeCodeLengths_blk_47 : FnMachBlock :=
  { startOff := 812,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 25#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .tbz .W32 false (.gpr 11#5) 31 0xfffffffffffffff8#64 } }

private def hbMakeCodeLengths_blkBytes_48 : List (BitVec 8) :=
  [0xab#8, 0x02#8, 0x09#8, 0x8b#8, 0x5f#8, 0x01#8, 0x13#8, 0x6b#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x08#8, 0xd5#8, 0x9f#8, 0x1a#8, 0x3f#8, 0x01#8, 0x1a#8, 0xeb#8, 0x6a#8, 0xf1#8, 0x1f#8, 0x38#8, 0xa1#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_48 : FnMachBlock :=
  { startOff := 824,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 21#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 19#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.gpr 8#5) (.xzr) .LE },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 9#5) (.gpr 26#5) .LSL 0 },
      { inst := .str .B8 (.gpr 10#5) (.UnscaledOffset (.gpr 11#5) 0xffffffffffffffff#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffd4#64 } }

private def hbMakeCodeLengths_blkBytes_49 : List (BitVec 8) :=
  [0x1f#8, 0x1d#8, 0x00#8, 0x72#8, 0x20#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_49 : FnMachBlock :=
  { startOff := 852,
    insts := [
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 8#5) 0xff000000ff#64 }
    ],
    term := some { inst := .bCond .EQ 0x44#64 } }

private def hbMakeCodeLengths_blkBytes_50 : List (BitVec 8) :=
  [0x88#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def hbMakeCodeLengths_blk_50 : FnMachBlock :=
  { startOff := 860,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x4#16 0 }
    ],
    term := none }

private def hbMakeCodeLengths_blkBytes_51 : List (BitVec 8) :=
  [0x69#8, 0x6b#8, 0x68#8, 0xb8#8, 0x2a#8, 0x7d#8, 0x08#8, 0x13#8, 0x49#8, 0x7d#8, 0x49#8, 0x0b#8, 0x29#8, 0x61#8, 0x19#8, 0x53#8, 0x29#8, 0x5d#8, 0x18#8, 0x12#8, 0x29#8, 0x01#8, 0x04#8, 0x11#8, 0x69#8, 0x6b#8, 0x28#8, 0xb8#8, 0x08#8, 0x11#8, 0x00#8, 0x91#8, 0x9f#8, 0x03#8, 0x08#8, 0xeb#8, 0xe1#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def hbMakeCodeLengths_blk_51 : FnMachBlock :=
  { startOff := 864,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 27#5) (.gpr 8#5) .UXTX 0) },
      { inst := .bitfield .W32 .SBFM (.gpr 10#5) (.gpr 9#5) 8 31 },
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) .LSR 31 },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 9#5) 25 24 },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xffffff00ffffff00#64 },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 256#12 false },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 27#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 4#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 28#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffdc#64 } }

private def hbMakeCodeLengths_blkBytes_52 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0xff#8, 0x3b#8, 0x10#8, 0xb9#8, 0xff#8, 0x2b#8, 0x08#8, 0xb9#8, 0xe8#8, 0x1b#8, 0x00#8, 0xb9#8, 0x44#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def hbMakeCodeLengths_blk_52 : FnMachBlock :=
  { startOff := 904,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.xzr) (.Offset (.sp) 0x1038#64) },
      { inst := .str .W32 (.xzr) (.Offset (.sp) 0x828#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x18#64) }
    ],
    term := some { inst := .b 0xfffffffffffffd10#64 } }

private def hbMakeCodeLengths_blkBytes_53 : List (BitVec 8) :=
  [0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xff#8, 0x43#8, 0x11#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def hbMakeCodeLengths_blk_53 : FnMachBlock :=
  { startOff := 924,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1#12 true },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1104#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def hbMakeCodeLengthsMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bz__AssertH__fail" false, 1, 0), (.sym "memset" false, 3, 1)],
    blocks := (List.append (List.append [hbMakeCodeLengths_blk_0, hbMakeCodeLengths_blk_1, hbMakeCodeLengths_blk_2, hbMakeCodeLengths_blk_3, hbMakeCodeLengths_blk_4, hbMakeCodeLengths_blk_5, hbMakeCodeLengths_blk_6, hbMakeCodeLengths_blk_7, hbMakeCodeLengths_blk_8, hbMakeCodeLengths_blk_9, hbMakeCodeLengths_blk_10, hbMakeCodeLengths_blk_11, hbMakeCodeLengths_blk_12] [hbMakeCodeLengths_blk_13, hbMakeCodeLengths_blk_14, hbMakeCodeLengths_blk_15, hbMakeCodeLengths_blk_16, hbMakeCodeLengths_blk_17, hbMakeCodeLengths_blk_18, hbMakeCodeLengths_blk_19, hbMakeCodeLengths_blk_20, hbMakeCodeLengths_blk_21, hbMakeCodeLengths_blk_22, hbMakeCodeLengths_blk_23, hbMakeCodeLengths_blk_24, hbMakeCodeLengths_blk_25, hbMakeCodeLengths_blk_26]) (List.append [hbMakeCodeLengths_blk_27, hbMakeCodeLengths_blk_28, hbMakeCodeLengths_blk_29, hbMakeCodeLengths_blk_30, hbMakeCodeLengths_blk_31, hbMakeCodeLengths_blk_32, hbMakeCodeLengths_blk_33, hbMakeCodeLengths_blk_34, hbMakeCodeLengths_blk_35, hbMakeCodeLengths_blk_36, hbMakeCodeLengths_blk_37, hbMakeCodeLengths_blk_38, hbMakeCodeLengths_blk_39] [hbMakeCodeLengths_blk_40, hbMakeCodeLengths_blk_41, hbMakeCodeLengths_blk_42, hbMakeCodeLengths_blk_43, hbMakeCodeLengths_blk_44, hbMakeCodeLengths_blk_45, hbMakeCodeLengths_blk_46, hbMakeCodeLengths_blk_47, hbMakeCodeLengths_blk_48, hbMakeCodeLengths_blk_49, hbMakeCodeLengths_blk_50, hbMakeCodeLengths_blk_51, hbMakeCodeLengths_blk_52, hbMakeCodeLengths_blk_53])) }

@[expose] def hbMakeCodeLengths_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 1#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 23#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def hbMakeCodeLengths_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 15#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 18#5, .i64), (.gpr 16#5, .i64), (.gpr 14#5, .i64), (.gpr 15#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 14#5, .i64), (.gpr 15#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 18#5, .i64), (.gpr 14#5, .i64), (.gpr 15#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 15#5, .i64), (.gpr 18#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 12#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 12#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 12#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 13#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false }
]

@[expose] def hbMakeCodeLengths_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 17#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 18#5, .i64), (.gpr 16#5, .i64), (.gpr 0#5, .i64), (.gpr 13#5, .i64), (.gpr 15#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 15#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false }
]

@[expose] def hbMakeCodeLengths_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 28#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.gpr 24#5, .entrySp (-1144)), (.gpr 25#5, .entrySp (-5272)), (.gpr 27#5, .entrySp (-3208)), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-5296), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [], hasFlags := false }
]

@[expose] def hbMakeCodeLengthsHints : FnHints :=
  { layout := {
      frameSize := 5296,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .slot 0 8 8, .slot 1 16 8, .alloca 0 24 5176, .slot 2 5200 8, .slot 3 5208 8, .slot 4 5216 8, .slot 5 5224 8, .slot 6 5232 8, .slot 7 5240 8, .slot 8 5248 8, .slot 9 5256 8, .slot 10 5264 8, .slot 11 5272 8, .slot 12 5280 8, .slot 13 5288 8] },
    blockIns := (List.append (List.append hbMakeCodeLengths_blockIns_c0 hbMakeCodeLengths_blockIns_c1) (List.append hbMakeCodeLengths_blockIns_c2 hbMakeCodeLengths_blockIns_c3)),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def hbMakeCodeLengths_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .pure .trunc64to32 [1],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [5],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .zext32to64 [9],  -- %19
      .pure .zext32to64 [1],  -- %20
      .pure .zext32to64 [14],  -- %21
      .pure .zext32to64 [3],  -- %22
      .pure .zext32to64 [13],  -- %23
      .pure .zext32to64 [17]  -- %24
    ],
    term := .condBr (.flags .LT 9) 3 [5, 4, 13, 3] 1 [2, 23, 1, 13, 0] }

-- Block 1 (%0=x23, %1=x1, %2=x20, %3=x21, %4=x19)
@[expose] def hbMakeCodeLengths_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x100#32) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure .zext32to64 [2],  -- %8
      .pure (.allocaAddr 0 2068) []  -- %9
    ],
    term := .jump 2 [8, 1, 2, 0, 7, 9, 6, 5] }

-- Block 2 (%0=x1, %1=x9, %2=x10, %3=x8, %4=x20, %5=x23, %6=x21, %7=x19)
@[expose] def hbMakeCodeLengths_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 9,  -- %10
      .pure (.shl32Imm 8) [0],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .sub32 [2, 0],  -- %13
      .pure .subFlags32 [3, 1],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.csel32 .EQ) [0, 4, 1],  -- %16
      .pure (.const64 0x1#64) [],  -- %17
      .pure .sub64 [15, 0],  -- %18
      .pure .subFlags64 [16, 1],  -- %19
      .pure (.const64 0x4#64) [],  -- %20
      .pure .add64 [17, 0],  -- %21
      .store .W32 18 5  -- effect
    ],
    term := .condBr (.flags .NE 2) 2 [12, 20, 3, 0, 17, 16, 15, 14] 3 [17, 16, 15, 14] }

-- Block 3 (%0=x20, %1=x23, %2=x21, %3=x19)
@[expose] def hbMakeCodeLengths_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %4
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1],  -- %8
      .pure (.allocaAddr 0 4128) [],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 2064) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %13
      .store .W32 0 9  -- effect
    ],
    term := .condBr (.flags .LT 5) 53 [] 4 [12, 13, 11, 10] }

-- Block 4 (%0=x23, %1=x20, %2=x21, %3=x19)
@[expose] def hbMakeCodeLengths_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [3],  -- %4
      .pure (.sbfm64 0 31) [3],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .zext32to64 [0],  -- %9
      .pure (.shl64Imm 2) [0],  -- %10
      .pure (.const32 0xffffffff#32) [],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .zext32to64 [1]  -- %13
    ],
    term := .jump 5 [9, 13, 12, 8, 11, 10, 1, 0, 3] }

-- Block 5 (%0=slot1, %1=x23, %2=x20, %3=slot0, %4=x21, %5=x19, %6=x26, %7=x22, %8=x28)
@[expose] def hbMakeCodeLengths_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xff#32) [],  -- %9
      .pure (.allocaAddr 0 4) [],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 1 [1, 0, 11] 1,  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [1, 0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .jump 8 [2, 0, 16, 15, 14, 13, 12, 11, 10, 9, 17] }

-- Block 6 (%0=x8, %1=x23, %2=x9, %3=x20, %4=slot0, %5=x21, %6=x19, %7=x26, %8=x22, %9=x28, %10=slot1)
@[expose] def hbMakeCodeLengths_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11]  -- %12
    ],
    term := .jump 7 [12, 11, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 7 (%0=x8, %1=x23, %2=x12, %3=x9, %4=x20, %5=slot0, %6=x21, %7=x19, %8=x26, %9=x22, %10=x28, %11=slot1)
@[expose] def hbMakeCodeLengths_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [11, 10],  -- %12
      .pure .subFlags64 [12, 11],  -- %13
      .pure (.allocaAddr 0 4128) [],  -- %14
      .pure (.shl64Imm 2) [12],  -- %15
      .pure .add64 [1, 0],  -- %16
      .pure .trunc64to32 [13],  -- %17
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [15, 0]  -- %19
    ],
    term := .condBr (.flags .EQ 6) 12 [15, 14, 18, 13, 12, 11, 10, 9, 8] 8 [19, 0, 18, 15, 14, 13, 12, 11, 10, 9, 8] }

-- Block 8 (%0=x8, %1=x9, %2=x23, %3=x20, %4=slot0, %5=x21, %6=x19, %7=x26, %8=x22, %9=x28, %10=slot1)
@[expose] def hbMakeCodeLengths_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.allocaAddr 0 2064) [],  -- %13
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [1, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.lsr64Imm 1) [4],  -- %17
      .pure (.allocaAddr 0 4128) [],  -- %18
      .pure (.shl64Imm 2) [6],  -- %19
      .pure .add64 [1, 0],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4128) [],  -- %22
      .pure (.shl64Imm 2) [5],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .W32 true true 0,  -- %25
      .pure (.allocaAddr 0 2064) [],  -- %26
      .pure (.shl64Imm 2) [1],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure .sub32 [13, 0],  -- %30
      .pure .subFlags32 [14, 1],  -- %31
      .pure .zext32to64 [15]  -- %32
    ],
    term := .condBr (.flags .GE 1) 6 [20, 30, 31, 29, 28, 27, 26, 25, 24, 23, 22] 9 [20, 15, 7, 0, 30, 31, 29, 28, 27, 26, 25, 24, 23, 22] }

-- Block 9 (%0=x8, %1=x11, %2=x13, %3=x10, %4=x23, %5=x9, %6=x20, %7=slot0, %8=x21, %9=x19, %10=x26, %11=x22, %12=x28, %13=slot1)
@[expose] def hbMakeCodeLengths_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14]  -- %15
    ],
    term := .jump 10 [0, 14, 13, 12, 15, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 10 (%0=x12, %1=x11, %2=x13, %3=x10, %4=x8, %5=x23, %6=x9, %7=x20, %8=slot0, %9=x21, %10=x19, %11=x26, %12=x22, %13=x28, %14=slot1)
@[expose] def hbMakeCodeLengths_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 15],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 16],  -- %18
      .pure (.lsr64Imm 1) [17],  -- %19
      .pure (.allocaAddr 0 4128) [],  -- %20
      .pure (.shl64Imm 2) [4],  -- %21
      .pure .add64 [1, 0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4128) [],  -- %24
      .pure (.shl64Imm 2) [5],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 true true 0,  -- %27
      .pure (.allocaAddr 0 2064) [],  -- %28
      .pure (.shl64Imm 2) [1],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure .trunc64to32 [28],  -- %32
      .pure .sub32 [0, 1],  -- %33
      .pure .subFlags32 [1, 2]  -- %34
    ],
    term := .condBr (.flags .LT 0) 10 [16, 15, 7, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] 11 [30, 29, 16, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

-- Block 11 (%0=x8, %1=x23, %2=x12, %3=x9, %4=x20, %5=slot0, %6=x21, %7=x19, %8=x26, %9=x22, %10=x28, %11=slot1)
@[expose] def hbMakeCodeLengths_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 7 [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 12 (%0=x20, %1=slot0, %2=x23, %3=x21, %4=x19, %5=x26, %6=x22, %7=x28, %8=slot1)
@[expose] def hbMakeCodeLengths_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure (.const32 0x104#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1]  -- %12
    ],
    term := .condBr (.flags .CC 0) 14 [12, 11, 10, 9, 8, 7, 6, 5, 4] 13 [12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 13 (%0=x20, %1=slot0, %2=x23, %3=x21, %4=x19, %5=x26, %6=x22, %7=x28, %8=slot1)
@[expose] def hbMakeCodeLengths_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x7d1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 14 [10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 14 (%0=x20, %1=slot0, %2=x23, %3=x21, %4=x19, %5=x26, %6=x22, %7=x28, %8=slot1)
@[expose] def hbMakeCodeLengths_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure (.const32 0x2#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1]  -- %12
    ],
    term := .condBr (.flags .LT 0) 45 [9, 8, 7, 5, 4, 10, 12, 11, 6] 15 [11, 10, 6, 9, 8, 7, 5, 4, 12] }

-- Block 15 (%0=slot0, %1=x23, %2=x22, %3=x21, %4=x19, %5=x26, %6=x28, %7=slot1, %8=x20)
@[expose] def hbMakeCodeLengths_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8]  -- %10
    ],
    term := .jump 18 [0, 10, 8, 7, 6, 5, 4, 3, 9, 2, 10] }

-- Block 16 (%0=x8, %1=x10, %2=x14, %3=x9, %4=x22, %5=x21, %6=x19, %7=x26, %8=x28, %9=slot1, %10=x23, %11=x20, %12=slot0)
@[expose] def hbMakeCodeLengths_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %13
      .pure .sub64 [13, 0]  -- %14
    ],
    term := .jump 17 [14, 13, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 17 (%0=x8, %1=x10, %2=x11, %3=x14, %4=x9, %5=x22, %6=x21, %7=x19, %8=x26, %9=x28, %10=slot1, %11=x23, %12=x20, %13=slot0)
@[expose] def hbMakeCodeLengths_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2#64) [],  -- %14
      .pure .sub64 [14, 0],  -- %15
      .pure .subFlags64 [15, 1],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 16],  -- %18
      .pure (.allocaAddr 0 4128) [],  -- %19
      .pure (.shl64Imm 2) [17],  -- %20
      .pure .add64 [1, 0],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.flags .LE 6) 43 [18, 16, 15, 14, 13, 12, 11, 10, 9, 17] 18 [4, 19, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

-- Block 18 (%0=x8, %1=x14, %2=x22, %3=x21, %4=x19, %5=x26, %6=x28, %7=slot1, %8=x23, %9=x20, %10=slot0)
@[expose] def hbMakeCodeLengths_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4128) [],  -- %11
      .pure (.shl64Imm 2) [11],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.allocaAddr 0 4132) [],  -- %15
      .load .W32 true true 0,  -- %16
      .pure (.const64 0x2#64) [],  -- %17
      .pure .sub64 [17, 0],  -- %18
      .pure .subFlags64 [18, 1],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 19],  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .sub64 [22, 0],  -- %23
      .pure (.allocaAddr 0 4132) [],  -- %24
      .store .W32 0 10,  -- effect
      .pure .zext32to64 [10],  -- %25
      .pure .zext32to64 [11]  -- %26
    ],
    term := .condBr (.flags .LS 7) 26 [1, 3, 10, 5, 24, 26, 23, 22, 21, 20, 19, 18, 17, 16] 19 [0, 3, 26, 8, 10, 5, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

-- Block 19 (%0=x12, %1=x10, %2=x8, %3=x13, %4=x11, %5=x9, %6=x22, %7=x21, %8=x19, %9=x26, %10=x28, %11=slot1, %12=x23, %13=x20, %14=slot0)
@[expose] def hbMakeCodeLengths_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2064) [],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure .sext32to64 [0],  -- %17
      .pure (.shl64Imm 2) [0],  -- %18
      .pure .add64 [3, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure (.const32 0x2#32) [],  -- %22
      .pure .zext32to64 [0],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [3]  -- %25
    ],
    term := .jump 20 [2, 24, 1, 0, 23, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

-- Block 20 (%0=x16, %1=x10, %2=x14, %3=x15, %4=x8, %5=x12, %6=x13, %7=x11, %8=x9, %9=x22, %10=x21, %11=x19, %12=x26, %13=x28, %14=slot1, %15=x23, %16=x20, %17=slot0)
@[expose] def hbMakeCodeLengths_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [17],  -- %18
      .pure .sub64 [17, 0],  -- %19
      .pure .subFlags64 [18, 1]  -- %20
    ],
    term := .condBr (.flags .LE 0) 22 [20, 2, 18, 17, 16, 15, 19, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] 21 [2, 20, 18, 17, 16, 15, 19, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 21 (%0=x18, %1=x16, %2=x14, %3=x15, %4=x8, %5=x12, %6=x10, %7=x13, %8=x11, %9=x9, %10=x22, %11=x21, %12=x19, %13=x26, %14=x28, %15=slot1, %16=x23, %17=x20, %18=slot0)
@[expose] def hbMakeCodeLengths_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %19
      .pure .or64 [19, 0],  -- %20
      .pure (.allocaAddr 0 4128) [],  -- %21
      .pure (.shl64Imm 2) [21],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .W32 true true 0,  -- %24
      .pure (.allocaAddr 0 4128) [],  -- %25
      .pure (.shl64Imm 2) [5],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 true true 0,  -- %28
      .pure (.allocaAddr 0 2064) [],  -- %29
      .pure (.shl64Imm 2) [5],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.allocaAddr 0 2064) [],  -- %33
      .pure (.shl64Imm 2) [5],  -- %34
      .pure .add64 [1, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure .sub32 [0, 4],  -- %37
      .pure .subFlags32 [1, 5],  -- %38
      .pure .trunc64to32 [18],  -- %39
      .pure .trunc64to32 [38],  -- %40
      .pure (.csel32 .LT) [1, 0, 2],  -- %41
      .pure .zext32to64 [0],  -- %42
      .pure (.sbfm64 0 31) [0],  -- %43
      .pure .zext32to64 [2]  -- %44
    ],
    term := .jump 23 [1, 42, 41, 0, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26] }

-- Block 22 (%0=x16, %1=x18, %2=x14, %3=x15, %4=x8, %5=x12, %6=x10, %7=x13, %8=x11, %9=x9, %10=x22, %11=x21, %12=x19, %13=x26, %14=x28, %15=slot1, %16=x23, %17=x20, %18=slot0)
@[expose] def hbMakeCodeLengths_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 23 [21, 20, 19, 0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 23 (%0=x18, %1=x14, %2=x15, %3=x17, %4=x8, %5=x12, %6=x10, %7=x13, %8=x11, %9=x9, %10=x22, %11=x21, %12=x19, %13=x26, %14=x28, %15=slot1, %16=x23, %17=x20, %18=slot0)
@[expose] def hbMakeCodeLengths_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4128) [],  -- %19
      .pure (.shl64Imm 2) [19],  -- %20
      .pure .add64 [1, 0],  -- %21
      .load .W32 true true 0,  -- %22
      .pure (.allocaAddr 0 2064) [],  -- %23
      .pure (.shl64Imm 2) [1],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .sub32 [0, 1],  -- %28
      .pure .subFlags32 [1, 2]  -- %29
    ],
    term := .condBr (.flags .LT 0) 27 [27, 24, 25, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 24 [26, 27, 7, 25, 23, 24, 28, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

-- Block 24 (%0=x17, %1=x15, %2=x18, %3=x8, %4=x10, %5=x12, %6=x14, %7=x13, %8=x11, %9=x9, %10=x22, %11=x21, %12=x19, %13=x26, %14=x28, %15=slot1, %16=x23, %17=x20, %18=slot0)
@[expose] def hbMakeCodeLengths_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.shl32Imm 1) [0],  -- %20
      .pure (.allocaAddr 0 4128) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .sext32to64 [0],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [3, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [27],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure .sext32to64 [9],  -- %30
      .pure .sub64 [27, 0],  -- %31
      .pure .subFlags64 [28, 1],  -- %32
      .pure .zext32to64 [12],  -- %33
      .pure .zext32to64 [4]  -- %34
    ],
    term := .condBr (.flags .GT 2) 20 [1, 30, 28, 0, 31, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] 25 [34, 29, 31, 30, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

-- Block 25 (%0=x17, %1=x12, %2=x8, %3=x10, %4=x13, %5=x11, %6=x9, %7=x22, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 28 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 26 (%0=x12, %1=x10, %2=x11, %3=x9, %4=x22, %5=x8, %6=x21, %7=x19, %8=x26, %9=x28, %10=slot1, %11=x23, %12=x20, %13=slot0)
@[expose] def hbMakeCodeLengths_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4132) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .store .W32 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %16
      .pure (.allocaAddr 0 4128) [],  -- %17
      .pure (.shl64Imm 2) [16],  -- %18
      .pure .add64 [1, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 4132) [],  -- %21
      .store .W32 0 1,  -- effect
      .pure .zext32to64 [5],  -- %22
      .pure .zext32to64 [2]  -- %23
    ],
    term := .jump 39 [21, 23, 1, 0, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

-- Block 27 (%0=x15, %1=x12, %2=x8, %3=x10, %4=x13, %5=x11, %6=x9, %7=x22, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .zext32to64 [0]  -- %19
    ],
    term := .jump 28 [0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 28 (%0=x17, %1=x12, %2=x8, %3=x10, %4=x13, %5=x11, %6=x9, %7=x22, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4128) [],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .sext32to64 [0],  -- %18
      .pure (.shl64Imm 2) [0],  -- %19
      .pure .add64 [3, 0],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .store .W32 1 0,  -- effect
      .pure (.const64 0x3#64) [],  -- %22
      .pure .sub64 [20, 0],  -- %23
      .pure .subFlags64 [21, 1],  -- %24
      .pure (.allocaAddr 0 4128) [],  -- %25
      .pure (.shl64Imm 2) [22],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.allocaAddr 0 4132) [],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.allocaAddr 0 4132) [],  -- %31
      .store .W32 0 3,  -- effect
      .pure .zext32to64 [3],  -- %32
      .pure .zext32to64 [2],  -- %33
      .pure .zext32to64 [3],  -- %34
      .pure .zext32to64 [6]  -- %35
    ],
    term := .condBr (.flags .NE 11) 30 [3, 31, 30, 2, 32, 29, 28, 33, 27, 26, 25, 24, 23, 22, 21, 20] 29 [30, 1, 0, 32, 29, 28, 33, 27, 26, 25, 24, 23, 22, 21, 20] }

-- Block 29 (%0=x11, %1=x12, %2=x14, %3=x10, %4=x9, %5=x22, %6=x8, %7=x21, %8=x19, %9=x26, %10=x28, %11=slot1, %12=x23, %13=x20, %14=slot0)
@[expose] def hbMakeCodeLengths_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %15
      .pure .zext32to64 [0]  -- %16
    ],
    term := .jump 39 [16, 15, 0, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 30 (%0=x14, %1=x13, %2=x11, %3=x12, %4=x10, %5=x9, %6=x22, %7=x8, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2064) [],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .sext32to64 [0],  -- %18
      .pure (.shl64Imm 2) [0],  -- %19
      .pure .add64 [3, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure (.const32 0x2#32) [],  -- %23
      .pure .zext32to64 [0],  -- %24
      .pure .zext32to64 [3],  -- %25
      .pure .zext32to64 [3]  -- %26
    ],
    term := .jump 31 [2, 25, 1, 0, 24, 23, 26, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

-- Block 31 (%0=x17, %1=x13, %2=x15, %3=x16, %4=x11, %5=x12, %6=x14, %7=x10, %8=x9, %9=x22, %10=x8, %11=x21, %12=x19, %13=x26, %14=x28, %15=slot1, %16=x23, %17=x20, %18=slot0)
@[expose] def hbMakeCodeLengths_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [18],  -- %19
      .pure .sub64 [18, 0],  -- %20
      .pure .subFlags64 [19, 1]  -- %21
    ],
    term := .condBr (.flags .LE 0) 33 [21, 2, 19, 18, 20, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] 32 [2, 21, 19, 18, 20, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 32 (%0=x0, %1=x17, %2=x15, %3=x16, %4=x13, %5=x11, %6=x12, %7=x14, %8=x10, %9=x9, %10=x22, %11=x8, %12=x21, %13=x19, %14=x26, %15=x28, %16=slot1, %17=x23, %18=x20, %19=slot0)
@[expose] def hbMakeCodeLengths_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %20
      .pure .or64 [20, 0],  -- %21
      .pure (.allocaAddr 0 4128) [],  -- %22
      .pure (.shl64Imm 2) [22],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .W32 true true 0,  -- %25
      .pure (.allocaAddr 0 4128) [],  -- %26
      .pure (.shl64Imm 2) [5],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .W32 true true 0,  -- %29
      .pure (.allocaAddr 0 2064) [],  -- %30
      .pure (.shl64Imm 2) [5],  -- %31
      .pure .add64 [1, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.allocaAddr 0 2064) [],  -- %34
      .pure (.shl64Imm 2) [5],  -- %35
      .pure .add64 [1, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure .sub32 [0, 4],  -- %38
      .pure .subFlags32 [1, 5],  -- %39
      .pure .trunc64to32 [18],  -- %40
      .pure .trunc64to32 [39],  -- %41
      .pure (.csel32 .LT) [1, 0, 2],  -- %42
      .pure .zext32to64 [0],  -- %43
      .pure (.sbfm64 0 31) [0],  -- %44
      .pure .zext32to64 [2]  -- %45
    ],
    term := .jump 34 [1, 43, 42, 0, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26] }

-- Block 33 (%0=x17, %1=x0, %2=x15, %3=x16, %4=x13, %5=x11, %6=x12, %7=x14, %8=x10, %9=x9, %10=x22, %11=x8, %12=x21, %13=x19, %14=x26, %15=x28, %16=slot1, %17=x23, %18=x20, %19=slot0)
@[expose] def hbMakeCodeLengths_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure .zext32to64 [0]  -- %23
    ],
    term := .jump 34 [22, 21, 20, 0, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 34 (%0=x0, %1=x15, %2=x16, %3=x18, %4=x13, %5=x11, %6=x12, %7=x14, %8=x10, %9=x9, %10=x22, %11=x8, %12=x21, %13=x19, %14=x26, %15=x28, %16=slot1, %17=x23, %18=x20, %19=slot0)
@[expose] def hbMakeCodeLengths_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4128) [],  -- %20
      .pure (.shl64Imm 2) [20],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .W32 true true 0,  -- %23
      .pure (.allocaAddr 0 2064) [],  -- %24
      .pure (.shl64Imm 2) [1],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .sub32 [0, 1],  -- %29
      .pure .subFlags32 [1, 2]  -- %30
    ],
    term := .condBr (.flags .LT 0) 37 [28, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 35 [27, 28, 7, 26, 29, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

-- Block 35 (%0=x18, %1=x16, %2=x0, %3=x13, %4=x15, %5=x11, %6=x12, %7=x14, %8=x10, %9=x9, %10=x22, %11=x8, %12=x21, %13=x19, %14=x26, %15=x28, %16=slot1, %17=x23, %18=x20, %19=slot0)
@[expose] def hbMakeCodeLengths_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.shl32Imm 1) [0],  -- %21
      .pure (.allocaAddr 0 4128) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .sext32to64 [0],  -- %24
      .pure (.shl64Imm 2) [0],  -- %25
      .pure .add64 [3, 0],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [28],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure .sext32to64 [9],  -- %31
      .pure .sub64 [28, 0],  -- %32
      .pure .subFlags64 [29, 1],  -- %33
      .pure .zext32to64 [12],  -- %34
      .pure .zext32to64 [4]  -- %35
    ],
    term := .condBr (.flags .GE 2) 31 [1, 32, 31, 0, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] 36 [35, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

-- Block 36 (%0=x18, %1=x11, %2=x12, %3=x14, %4=x10, %5=x9, %6=x22, %7=x8, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 38 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 37 (%0=x16, %1=x11, %2=x12, %3=x14, %4=x10, %5=x9, %6=x22, %7=x8, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .zext32to64 [0]  -- %19
    ],
    term := .jump 38 [0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 38 (%0=x18, %1=x11, %2=x12, %3=x14, %4=x10, %5=x9, %6=x22, %7=x8, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [15]  -- %16
    ],
    term := .jump 39 [15, 14, 0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] }

-- Block 39 (%0=x11, %1=x12, %2=x13, %3=x14, %4=x10, %5=x9, %6=x22, %7=x8, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2064) [],  -- %16
      .pure (.shl64Imm 2) [16],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.allocaAddr 0 2064) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .sext32to64 [0],  -- %22
      .pure (.shl64Imm 2) [0],  -- %23
      .pure .add64 [3, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.allocaAddr 0 4128) [],  -- %26
      .pure (.shl64Imm 2) [24],  -- %27
      .pure .add64 [1, 0],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .store .W32 1 0,  -- effect
      .pure (.lsr64Imm 1) [25],  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [26, 0],  -- %32
      .pure (.allocaAddr 0 4128) [],  -- %33
      .pure (.shl64Imm 2) [29],  -- %34
      .pure .add64 [1, 0],  -- %35
      .pure .trunc64to32 [3],  -- %36
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %37
      .pure .and32 [18, 0],  -- %38
      .pure (.const32 0xff#32) [],  -- %39
      .pure .and32 [14, 0],  -- %40
      .pure (.const32 0xffffff00#32) [],  -- %41
      .pure .and32 [22, 0],  -- %42
      .pure .sub32 [4, 2],  -- %43
      .pure .subFlags32 [5, 3],  -- %44
      .pure (.const32 0xffffff00#32) [],  -- %45
      .pure .and32 [20, 0],  -- %46
      .pure (.allocaAddr 0 0) [],  -- %47
      .pure .trunc64to32 [46],  -- %48
      .pure .sext32to64 [0],  -- %49
      .pure (.shl64Imm 2) [0],  -- %50
      .pure .add64 [3, 0],  -- %51
      .pure .trunc64to32 [19],  -- %52
      .store .W32 1 0,  -- effect
      .pure (.csel32 .HI) [14, 12, 8],  -- %53
      .pure .add32 [7, 11],  -- %54
      .pure (.allocaAddr 0 4128) [],  -- %55
      .pure (.shl64Imm 2) [25],  -- %56
      .pure .add64 [1, 0],  -- %57
      .load .W32 true true 0,  -- %58
      .pure (.const32 0x1#32) [],  -- %59
      .pure .add32 [6, 0],  -- %60
      .pure (.allocaAddr 0 0) [],  -- %61
      .pure (.shl64Imm 2) [61],  -- %62
      .pure .add64 [1, 0],  -- %63
      .pure .trunc64to32 [31],  -- %64
      .store .W32 1 0,  -- effect
      .pure .or32 [4, 10],  -- %65
      .pure (.allocaAddr 0 2064) [],  -- %66
      .pure (.shl64Imm 2) [34],  -- %67
      .pure .add64 [1, 0],  -- %68
      .store .W32 0 3,  -- effect
      .pure (.allocaAddr 0 2064) [],  -- %69
      .pure (.shl64Imm 2) [11],  -- %70
      .pure .add64 [1, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 0) [],  -- %73
      .pure (.shl64Imm 2) [41],  -- %74
      .pure .add64 [1, 0],  -- %75
      .pure .trunc64to32 [69],  -- %76
      .store .W32 1 0,  -- effect
      .pure .sub32 [11, 4],  -- %77
      .pure .subFlags32 [12, 5],  -- %78
      .pure .zext32to64 [13]  -- %79
    ],
    term := .condBr (.flags .GE 1) 16 [72, 75, 47, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64] 40 [21, 72, 49, 0, 75, 47, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64] }

-- Block 40 (%0=x16, %1=x8, %2=x13, %3=x15, %4=x10, %5=x14, %6=x9, %7=x22, %8=x21, %9=x19, %10=x26, %11=x28, %12=slot1, %13=x23, %14=x20, %15=slot0)
@[expose] def hbMakeCodeLengths_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .sub64 [18, 0],  -- %20
      .pure .zext32to64 [2]  -- %21
    ],
    term := .jump 41 [1, 19, 0, 18, 20, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

-- Block 41 (%0=x11, %1=x13, %2=x12, %3=x15, %4=x8, %5=x10, %6=x14, %7=x9, %8=x22, %9=x21, %10=x19, %11=x26, %12=x28, %13=slot1, %14=x23, %15=x20, %16=slot0)
@[expose] def hbMakeCodeLengths_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 17],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 18],  -- %20
      .pure (.lsr64Imm 1) [19],  -- %21
      .pure (.allocaAddr 0 4128) [],  -- %22
      .pure (.shl64Imm 2) [4],  -- %23
      .pure .add64 [1, 0],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4128) [],  -- %26
      .pure (.shl64Imm 2) [5],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .W32 true true 0,  -- %29
      .pure (.allocaAddr 0 2064) [],  -- %30
      .pure (.shl64Imm 2) [1],  -- %31
      .pure .add64 [1, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .sub32 [0, 1],  -- %35
      .pure .subFlags32 [1, 2]  -- %36
    ],
    term := .condBr (.flags .LT 0) 41 [16, 15, 7, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] 42 [32, 31, 16, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

-- Block 42 (%0=x8, %1=x10, %2=x11, %3=x14, %4=x9, %5=x22, %6=x21, %7=x19, %8=x26, %9=x28, %10=slot1, %11=x23, %12=x20, %13=slot0)
@[expose] def hbMakeCodeLengths_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 17 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 43 (%0=x9, %1=x21, %2=x19, %3=x26, %4=x28, %5=slot1, %6=x23, %7=x20, %8=slot0, %9=x22)
@[expose] def hbMakeCodeLengths_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x203#64) [],  -- %10
      .pure .sub64 [10, 0],  -- %11
      .pure .subFlags64 [11, 1]  -- %12
    ],
    term := .condBr (.flags .LT 0) 45 [11, 10, 9, 8, 7, 6, 5, 4, 3] 44 [11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 44 (%0=x21, %1=x19, %2=x26, %3=x28, %4=slot1, %5=x23, %6=x20, %7=slot0, %8=x22)
@[expose] def hbMakeCodeLengths_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x7d2#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 45 [10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 45 (%0=x21, %1=x19, %2=x26, %3=x28, %4=slot1, %5=x23, %6=x20, %7=slot0, %8=x22)
@[expose] def hbMakeCodeLengths_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure .zext32to64 [2]  -- %14
    ],
    term := .jump 46 [1, 14, 13, 0, 12, 11, 10, 9, 8, 7, 6] }

-- Block 46 (%0=x9, %1=x21, %2=x19, %3=x8, %4=x26, %5=x28, %6=slot1, %7=x23, %8=x20, %9=slot0, %10=x22)
@[expose] def hbMakeCodeLengths_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure .zext32to64 [2]  -- %14
    ],
    term := .jump 47 [1, 0, 13, 14, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 47 (%0=x11, %1=x10, %2=x21, %3=x9, %4=x19, %5=x8, %6=x26, %7=x28, %8=slot1, %9=x23, %10=x20, %11=slot0, %12=x22)
@[expose] def hbMakeCodeLengths_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.shl64Imm 2) [13],  -- %14
      .pure .add64 [1, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .add32 [1, 0],  -- %19
      .pure .zext32to64 [3],  -- %20
      .pure .zext32to64 [4],  -- %21
      .pure .zext32to64 [2],  -- %22
      .pure .zext32to64 [3]  -- %23
    ],
    term := .condBr (.bitZero64 3 31) 47 [2, 1, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 48 [21, 20, 0, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

-- Block 48 (%0=x21, %1=x9, %2=x10, %3=x19, %4=x8, %5=x26, %6=x28, %7=slot1, %8=x23, %9=x20, %10=slot0, %11=x22)
@[expose] def hbMakeCodeLengths_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [11, 10],  -- %12
      .pure .trunc64to32 [10],  -- %13
      .pure .trunc64to32 [10],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1],  -- %16
      .pure (.const64 0x1#64) [],  -- %17
      .pure .add64 [16, 0],  -- %18
      .pure .trunc64to32 [14],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.csinc32 .LE) [1, 0, 4],  -- %21
      .pure .sub64 [3, 16],  -- %22
      .pure .subFlags64 [4, 17],  -- %23
      .pure (.const64 0xffffffffffffffff#64) [],  -- %24
      .pure .add64 [12, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .store .B8 1 0,  -- effect
      .pure .zext32to64 [5],  -- %27
      .pure .zext32to64 [6]  -- %28
    ],
    term := .condBr (.flags .NE 5) 46 [10, 28, 25, 1, 23, 22, 21, 20, 19, 18, 17] 49 [0, 22, 21, 20, 19, 18, 28, 25, 23, 17] }

-- Block 49 (%0=x8, %1=x28, %2=slot1, %3=x23, %4=x20, %5=slot0, %6=x21, %7=x19, %8=x26, %9=x22)
@[expose] def hbMakeCodeLengths_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0xff#32) [],  -- %11
      .pure .and32 [1, 0],  -- %12
      .pure .andFlags32 [2, 1]  -- %13
    ],
    term := .condBr (.flags .EQ 0) 53 [] 50 [12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 50 (%0=x28, %1=slot1, %2=x23, %3=x20, %4=slot0, %5=x21, %6=x19, %7=x26, %8=x22)
@[expose] def hbMakeCodeLengths_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x4#32) [],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 51 [0, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 51 (%0=x8, %1=x28, %2=slot1, %3=x23, %4=x20, %5=slot0, %6=x21, %7=x19, %8=x26, %9=x22)
@[expose] def hbMakeCodeLengths_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2064) [],  -- %10
      .pure .add64 [0, 10],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.asr32Imm 8) [0],  -- %13
      .pure (.lsr32Imm 31) [1],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.shl32Imm 7) [0],  -- %16
      .pure (.const32 0xffffff00#32) [],  -- %17
      .pure .and32 [1, 0],  -- %18
      .pure (.const32 0x100#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.allocaAddr 0 2064) [],  -- %21
      .pure .add64 [0, 21],  -- %22
      .store .W32 0 2,  -- effect
      .pure (.const64 0x4#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .pure .sub64 [23, 0],  -- %25
      .pure .subFlags64 [24, 1]  -- %26
    ],
    term := .condBr (.flags .NE 0) 51 [2, 25, 24, 23, 22, 21, 20, 19, 18, 17] 52 [24, 23, 22, 21, 20, 19, 18, 17, 25] }

-- Block 52 (%0=slot1, %1=x23, %2=x20, %3=slot0, %4=x21, %5=x19, %6=x26, %7=x22, %8=x28)
@[expose] def hbMakeCodeLengths_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %9
      .pure (.allocaAddr 0 4128) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 2064) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %14
      .store .W32 0 5  -- effect
    ],
    term := .jump 5 [14, 13, 12, 11, 10, 9, 8, 7, 6] }

-- Block 53 (no params)
@[expose] def hbMakeCodeLengths_ir_53 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def hbMakeCodeLengthsIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [5176],
    blocks := (List.append (List.append [hbMakeCodeLengths_ir_0, hbMakeCodeLengths_ir_1, hbMakeCodeLengths_ir_2, hbMakeCodeLengths_ir_3, hbMakeCodeLengths_ir_4, hbMakeCodeLengths_ir_5, hbMakeCodeLengths_ir_6, hbMakeCodeLengths_ir_7, hbMakeCodeLengths_ir_8, hbMakeCodeLengths_ir_9, hbMakeCodeLengths_ir_10, hbMakeCodeLengths_ir_11, hbMakeCodeLengths_ir_12] [hbMakeCodeLengths_ir_13, hbMakeCodeLengths_ir_14, hbMakeCodeLengths_ir_15, hbMakeCodeLengths_ir_16, hbMakeCodeLengths_ir_17, hbMakeCodeLengths_ir_18, hbMakeCodeLengths_ir_19, hbMakeCodeLengths_ir_20, hbMakeCodeLengths_ir_21, hbMakeCodeLengths_ir_22, hbMakeCodeLengths_ir_23, hbMakeCodeLengths_ir_24, hbMakeCodeLengths_ir_25, hbMakeCodeLengths_ir_26]) (List.append [hbMakeCodeLengths_ir_27, hbMakeCodeLengths_ir_28, hbMakeCodeLengths_ir_29, hbMakeCodeLengths_ir_30, hbMakeCodeLengths_ir_31, hbMakeCodeLengths_ir_32, hbMakeCodeLengths_ir_33, hbMakeCodeLengths_ir_34, hbMakeCodeLengths_ir_35, hbMakeCodeLengths_ir_36, hbMakeCodeLengths_ir_37, hbMakeCodeLengths_ir_38, hbMakeCodeLengths_ir_39] [hbMakeCodeLengths_ir_40, hbMakeCodeLengths_ir_41, hbMakeCodeLengths_ir_42, hbMakeCodeLengths_ir_43, hbMakeCodeLengths_ir_44, hbMakeCodeLengths_ir_45, hbMakeCodeLengths_ir_46, hbMakeCodeLengths_ir_47, hbMakeCodeLengths_ir_48, hbMakeCodeLengths_ir_49, hbMakeCodeLengths_ir_50, hbMakeCodeLengths_ir_51, hbMakeCodeLengths_ir_52, hbMakeCodeLengths_ir_53])) }

private def hbMakeCodeLengthsBlockOffs : List Nat := (List.append (List.append [0, 60, 76, 104, 128, 168, 196, 200, 216, 248, 252, 284, 288] [296, 304, 312, 324, 328, 344, 372, 384, 396, 432, 436, 452, 472, 476]) (List.append [496, 500, 524, 532, 544, 556, 592, 596, 612, 632, 636, 640, 644] [736, 744, 776, 780, 788, 796, 804, 812, 824, 852, 860, 864, 904, 924]))

private def hbMakeCodeLengthsChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], hbMakeCodeLengths_blkBytes_0), ([], hbMakeCodeLengths_blkBytes_1), ([], hbMakeCodeLengths_blkBytes_2), ([], hbMakeCodeLengths_blkBytes_3), ([], hbMakeCodeLengths_blkBytes_4), ([], hbMakeCodeLengths_blkBytes_5), ([], hbMakeCodeLengths_blkBytes_6), ([], hbMakeCodeLengths_blkBytes_7), ([], hbMakeCodeLengths_blkBytes_8), ([], hbMakeCodeLengths_blkBytes_9), ([], hbMakeCodeLengths_blkBytes_10), ([], hbMakeCodeLengths_blkBytes_11), ([], hbMakeCodeLengths_blkBytes_12)] [([], hbMakeCodeLengths_blkBytes_13), ([], hbMakeCodeLengths_blkBytes_14), ([], hbMakeCodeLengths_blkBytes_15), ([], hbMakeCodeLengths_blkBytes_16), ([], hbMakeCodeLengths_blkBytes_17), ([], hbMakeCodeLengths_blkBytes_18), ([], hbMakeCodeLengths_blkBytes_19), ([], hbMakeCodeLengths_blkBytes_20), ([], hbMakeCodeLengths_blkBytes_21), ([], hbMakeCodeLengths_blkBytes_22), ([], hbMakeCodeLengths_blkBytes_23), ([], hbMakeCodeLengths_blkBytes_24), ([], hbMakeCodeLengths_blkBytes_25), ([], hbMakeCodeLengths_blkBytes_26)]) (List.append [([], hbMakeCodeLengths_blkBytes_27), ([], hbMakeCodeLengths_blkBytes_28), ([], hbMakeCodeLengths_blkBytes_29), ([], hbMakeCodeLengths_blkBytes_30), ([], hbMakeCodeLengths_blkBytes_31), ([], hbMakeCodeLengths_blkBytes_32), ([], hbMakeCodeLengths_blkBytes_33), ([], hbMakeCodeLengths_blkBytes_34), ([], hbMakeCodeLengths_blkBytes_35), ([], hbMakeCodeLengths_blkBytes_36), ([], hbMakeCodeLengths_blkBytes_37), ([], hbMakeCodeLengths_blkBytes_38), ([], hbMakeCodeLengths_blkBytes_39)] [([], hbMakeCodeLengths_blkBytes_40), ([], hbMakeCodeLengths_blkBytes_41), ([], hbMakeCodeLengths_blkBytes_42), ([], hbMakeCodeLengths_blkBytes_43), ([], hbMakeCodeLengths_blkBytes_44), ([], hbMakeCodeLengths_blkBytes_45), ([], hbMakeCodeLengths_blkBytes_46), ([], hbMakeCodeLengths_blkBytes_47), ([], hbMakeCodeLengths_blkBytes_48), ([], hbMakeCodeLengths_blkBytes_49), ([], hbMakeCodeLengths_blkBytes_50), ([], hbMakeCodeLengths_blkBytes_51), ([], hbMakeCodeLengths_blkBytes_52), ([], hbMakeCodeLengths_blkBytes_53)]))

private def hbMakeCodeLengthsTail : List (BitVec 8) := []

private theorem hbMakeCodeLengths_meta_ok :
    checkFnCertMeta bZ2_hbMakeCodeLengthsAtom hbMakeCodeLengthsMachCFG hbMakeCodeLengthsHints hbMakeCodeLengthsIR hbMakeCodeLengthsChunks hbMakeCodeLengthsTail hbMakeCodeLengthsBlockOffs = true := by
  decide +kernel

private theorem hbMakeCodeLengths_blk0_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_0 hbMakeCodeLengths_blk_0 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk0_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 0 hbMakeCodeLengths_blk_0 == some hbMakeCodeLengths_ir_0) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk1_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_1 hbMakeCodeLengths_blk_1 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk1_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 1 hbMakeCodeLengths_blk_1 == some hbMakeCodeLengths_ir_1) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk2_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_2 hbMakeCodeLengths_blk_2 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk2_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 2 hbMakeCodeLengths_blk_2 == some hbMakeCodeLengths_ir_2) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk3_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_3 hbMakeCodeLengths_blk_3 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk3_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 3 hbMakeCodeLengths_blk_3 == some hbMakeCodeLengths_ir_3) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk4_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_4 hbMakeCodeLengths_blk_4 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk4_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 4 hbMakeCodeLengths_blk_4 == some hbMakeCodeLengths_ir_4) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk5_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_5 hbMakeCodeLengths_blk_5 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk5_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 5 hbMakeCodeLengths_blk_5 == some hbMakeCodeLengths_ir_5) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk6_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_6 hbMakeCodeLengths_blk_6 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk6_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 6 hbMakeCodeLengths_blk_6 == some hbMakeCodeLengths_ir_6) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk7_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_7 hbMakeCodeLengths_blk_7 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk7_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 7 hbMakeCodeLengths_blk_7 == some hbMakeCodeLengths_ir_7) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk8_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_8 hbMakeCodeLengths_blk_8 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk8_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 8 hbMakeCodeLengths_blk_8 == some hbMakeCodeLengths_ir_8) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk9_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_9 hbMakeCodeLengths_blk_9 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk9_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 9 hbMakeCodeLengths_blk_9 == some hbMakeCodeLengths_ir_9) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk10_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_10 hbMakeCodeLengths_blk_10 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk10_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 10 hbMakeCodeLengths_blk_10 == some hbMakeCodeLengths_ir_10) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk11_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_11 hbMakeCodeLengths_blk_11 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk11_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 11 hbMakeCodeLengths_blk_11 == some hbMakeCodeLengths_ir_11) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk12_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_12 hbMakeCodeLengths_blk_12 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk12_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 12 hbMakeCodeLengths_blk_12 == some hbMakeCodeLengths_ir_12) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk13_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_13 hbMakeCodeLengths_blk_13 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk13_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 13 hbMakeCodeLengths_blk_13 == some hbMakeCodeLengths_ir_13) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk14_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_14 hbMakeCodeLengths_blk_14 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk14_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 14 hbMakeCodeLengths_blk_14 == some hbMakeCodeLengths_ir_14) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk15_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_15 hbMakeCodeLengths_blk_15 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk15_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 15 hbMakeCodeLengths_blk_15 == some hbMakeCodeLengths_ir_15) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk16_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_16 hbMakeCodeLengths_blk_16 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk16_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 16 hbMakeCodeLengths_blk_16 == some hbMakeCodeLengths_ir_16) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk17_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_17 hbMakeCodeLengths_blk_17 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk17_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 17 hbMakeCodeLengths_blk_17 == some hbMakeCodeLengths_ir_17) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk18_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_18 hbMakeCodeLengths_blk_18 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk18_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 18 hbMakeCodeLengths_blk_18 == some hbMakeCodeLengths_ir_18) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk19_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_19 hbMakeCodeLengths_blk_19 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk19_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 19 hbMakeCodeLengths_blk_19 == some hbMakeCodeLengths_ir_19) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk20_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_20 hbMakeCodeLengths_blk_20 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk20_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 20 hbMakeCodeLengths_blk_20 == some hbMakeCodeLengths_ir_20) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk21_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_21 hbMakeCodeLengths_blk_21 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk21_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 21 hbMakeCodeLengths_blk_21 == some hbMakeCodeLengths_ir_21) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk22_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_22 hbMakeCodeLengths_blk_22 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk22_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 22 hbMakeCodeLengths_blk_22 == some hbMakeCodeLengths_ir_22) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk23_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_23 hbMakeCodeLengths_blk_23 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk23_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 23 hbMakeCodeLengths_blk_23 == some hbMakeCodeLengths_ir_23) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk24_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_24 hbMakeCodeLengths_blk_24 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk24_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 24 hbMakeCodeLengths_blk_24 == some hbMakeCodeLengths_ir_24) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk25_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_25 hbMakeCodeLengths_blk_25 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk25_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 25 hbMakeCodeLengths_blk_25 == some hbMakeCodeLengths_ir_25) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk26_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_26 hbMakeCodeLengths_blk_26 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk26_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 26 hbMakeCodeLengths_blk_26 == some hbMakeCodeLengths_ir_26) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk27_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_27 hbMakeCodeLengths_blk_27 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk27_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 27 hbMakeCodeLengths_blk_27 == some hbMakeCodeLengths_ir_27) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk28_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_28 hbMakeCodeLengths_blk_28 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk28_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 28 hbMakeCodeLengths_blk_28 == some hbMakeCodeLengths_ir_28) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk29_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_29 hbMakeCodeLengths_blk_29 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk29_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 29 hbMakeCodeLengths_blk_29 == some hbMakeCodeLengths_ir_29) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk30_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_30 hbMakeCodeLengths_blk_30 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk30_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 30 hbMakeCodeLengths_blk_30 == some hbMakeCodeLengths_ir_30) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk31_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_31 hbMakeCodeLengths_blk_31 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk31_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 31 hbMakeCodeLengths_blk_31 == some hbMakeCodeLengths_ir_31) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk32_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_32 hbMakeCodeLengths_blk_32 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk32_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 32 hbMakeCodeLengths_blk_32 == some hbMakeCodeLengths_ir_32) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk33_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_33 hbMakeCodeLengths_blk_33 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk33_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 33 hbMakeCodeLengths_blk_33 == some hbMakeCodeLengths_ir_33) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk34_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_34 hbMakeCodeLengths_blk_34 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk34_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 34 hbMakeCodeLengths_blk_34 == some hbMakeCodeLengths_ir_34) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk35_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_35 hbMakeCodeLengths_blk_35 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk35_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 35 hbMakeCodeLengths_blk_35 == some hbMakeCodeLengths_ir_35) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk36_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_36 hbMakeCodeLengths_blk_36 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk36_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 36 hbMakeCodeLengths_blk_36 == some hbMakeCodeLengths_ir_36) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk37_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_37 hbMakeCodeLengths_blk_37 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk37_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 37 hbMakeCodeLengths_blk_37 == some hbMakeCodeLengths_ir_37) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk38_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_38 hbMakeCodeLengths_blk_38 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk38_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 38 hbMakeCodeLengths_blk_38 == some hbMakeCodeLengths_ir_38) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk39_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_39 hbMakeCodeLengths_blk_39 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk39_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 39 hbMakeCodeLengths_blk_39 == some hbMakeCodeLengths_ir_39) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk40_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_40 hbMakeCodeLengths_blk_40 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk40_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 40 hbMakeCodeLengths_blk_40 == some hbMakeCodeLengths_ir_40) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk41_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_41 hbMakeCodeLengths_blk_41 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk41_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 41 hbMakeCodeLengths_blk_41 == some hbMakeCodeLengths_ir_41) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk42_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_42 hbMakeCodeLengths_blk_42 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk42_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 42 hbMakeCodeLengths_blk_42 == some hbMakeCodeLengths_ir_42) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk43_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_43 hbMakeCodeLengths_blk_43 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk43_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 43 hbMakeCodeLengths_blk_43 == some hbMakeCodeLengths_ir_43) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk44_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_44 hbMakeCodeLengths_blk_44 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk44_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 44 hbMakeCodeLengths_blk_44 == some hbMakeCodeLengths_ir_44) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk45_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_45 hbMakeCodeLengths_blk_45 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk45_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 45 hbMakeCodeLengths_blk_45 == some hbMakeCodeLengths_ir_45) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk46_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_46 hbMakeCodeLengths_blk_46 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk46_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 46 hbMakeCodeLengths_blk_46 == some hbMakeCodeLengths_ir_46) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk47_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_47 hbMakeCodeLengths_blk_47 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk47_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 47 hbMakeCodeLengths_blk_47 == some hbMakeCodeLengths_ir_47) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk48_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_48 hbMakeCodeLengths_blk_48 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk48_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 48 hbMakeCodeLengths_blk_48 == some hbMakeCodeLengths_ir_48) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk49_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_49 hbMakeCodeLengths_blk_49 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk49_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 49 hbMakeCodeLengths_blk_49 == some hbMakeCodeLengths_ir_49) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk50_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_50 hbMakeCodeLengths_blk_50 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk50_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 50 hbMakeCodeLengths_blk_50 == some hbMakeCodeLengths_ir_50) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk51_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_51 hbMakeCodeLengths_blk_51 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk51_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 51 hbMakeCodeLengths_blk_51 == some hbMakeCodeLengths_ir_51) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk52_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_52 hbMakeCodeLengths_blk_52 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk52_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 52 hbMakeCodeLengths_blk_52 == some hbMakeCodeLengths_ir_52) = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk53_mach :
    checkFnMachBlockBytes bZ2_hbMakeCodeLengthsAtom.relocs hbMakeCodeLengths_blkBytes_53 hbMakeCodeLengths_blk_53 = true := by
  decide +kernel
private theorem hbMakeCodeLengths_blk53_lift :
    (liftFnBlockFast hbMakeCodeLengthsBlockOffs hbMakeCodeLengthsHints 53 hbMakeCodeLengths_blk_53 == some hbMakeCodeLengths_ir_53) = true := by
  decide +kernel

theorem hbMakeCodeLengths_decompiled :
    checkFnDecompiled bZ2_hbMakeCodeLengthsAtom hbMakeCodeLengthsMachCFG hbMakeCodeLengthsHints hbMakeCodeLengthsIR = true :=
  checkFnDecompiled_of_perBlock hbMakeCodeLengthsChunks hbMakeCodeLengthsTail hbMakeCodeLengthsBlockOffs hbMakeCodeLengths_meta_ok
    (ListForall2.append (ListForall2.append (.cons hbMakeCodeLengths_blk0_mach (.cons hbMakeCodeLengths_blk1_mach (.cons hbMakeCodeLengths_blk2_mach (.cons hbMakeCodeLengths_blk3_mach (.cons hbMakeCodeLengths_blk4_mach (.cons hbMakeCodeLengths_blk5_mach (.cons hbMakeCodeLengths_blk6_mach (.cons hbMakeCodeLengths_blk7_mach (.cons hbMakeCodeLengths_blk8_mach (.cons hbMakeCodeLengths_blk9_mach (.cons hbMakeCodeLengths_blk10_mach (.cons hbMakeCodeLengths_blk11_mach (.cons hbMakeCodeLengths_blk12_mach .nil))))))))))))) (.cons hbMakeCodeLengths_blk13_mach (.cons hbMakeCodeLengths_blk14_mach (.cons hbMakeCodeLengths_blk15_mach (.cons hbMakeCodeLengths_blk16_mach (.cons hbMakeCodeLengths_blk17_mach (.cons hbMakeCodeLengths_blk18_mach (.cons hbMakeCodeLengths_blk19_mach (.cons hbMakeCodeLengths_blk20_mach (.cons hbMakeCodeLengths_blk21_mach (.cons hbMakeCodeLengths_blk22_mach (.cons hbMakeCodeLengths_blk23_mach (.cons hbMakeCodeLengths_blk24_mach (.cons hbMakeCodeLengths_blk25_mach (.cons hbMakeCodeLengths_blk26_mach .nil))))))))))))))) (ListForall2.append (.cons hbMakeCodeLengths_blk27_mach (.cons hbMakeCodeLengths_blk28_mach (.cons hbMakeCodeLengths_blk29_mach (.cons hbMakeCodeLengths_blk30_mach (.cons hbMakeCodeLengths_blk31_mach (.cons hbMakeCodeLengths_blk32_mach (.cons hbMakeCodeLengths_blk33_mach (.cons hbMakeCodeLengths_blk34_mach (.cons hbMakeCodeLengths_blk35_mach (.cons hbMakeCodeLengths_blk36_mach (.cons hbMakeCodeLengths_blk37_mach (.cons hbMakeCodeLengths_blk38_mach (.cons hbMakeCodeLengths_blk39_mach .nil))))))))))))) (.cons hbMakeCodeLengths_blk40_mach (.cons hbMakeCodeLengths_blk41_mach (.cons hbMakeCodeLengths_blk42_mach (.cons hbMakeCodeLengths_blk43_mach (.cons hbMakeCodeLengths_blk44_mach (.cons hbMakeCodeLengths_blk45_mach (.cons hbMakeCodeLengths_blk46_mach (.cons hbMakeCodeLengths_blk47_mach (.cons hbMakeCodeLengths_blk48_mach (.cons hbMakeCodeLengths_blk49_mach (.cons hbMakeCodeLengths_blk50_mach (.cons hbMakeCodeLengths_blk51_mach (.cons hbMakeCodeLengths_blk52_mach (.cons hbMakeCodeLengths_blk53_mach .nil))))))))))))))))
    (ListForall2.append_zipIdx 27 (ListForall2.append_zipIdx 13 (.cons hbMakeCodeLengths_blk0_lift (.cons hbMakeCodeLengths_blk1_lift (.cons hbMakeCodeLengths_blk2_lift (.cons hbMakeCodeLengths_blk3_lift (.cons hbMakeCodeLengths_blk4_lift (.cons hbMakeCodeLengths_blk5_lift (.cons hbMakeCodeLengths_blk6_lift (.cons hbMakeCodeLengths_blk7_lift (.cons hbMakeCodeLengths_blk8_lift (.cons hbMakeCodeLengths_blk9_lift (.cons hbMakeCodeLengths_blk10_lift (.cons hbMakeCodeLengths_blk11_lift (.cons hbMakeCodeLengths_blk12_lift .nil))))))))))))) (.cons hbMakeCodeLengths_blk13_lift (.cons hbMakeCodeLengths_blk14_lift (.cons hbMakeCodeLengths_blk15_lift (.cons hbMakeCodeLengths_blk16_lift (.cons hbMakeCodeLengths_blk17_lift (.cons hbMakeCodeLengths_blk18_lift (.cons hbMakeCodeLengths_blk19_lift (.cons hbMakeCodeLengths_blk20_lift (.cons hbMakeCodeLengths_blk21_lift (.cons hbMakeCodeLengths_blk22_lift (.cons hbMakeCodeLengths_blk23_lift (.cons hbMakeCodeLengths_blk24_lift (.cons hbMakeCodeLengths_blk25_lift (.cons hbMakeCodeLengths_blk26_lift .nil))))))))))))))) (ListForall2.append_zipIdx 40 (.cons hbMakeCodeLengths_blk27_lift (.cons hbMakeCodeLengths_blk28_lift (.cons hbMakeCodeLengths_blk29_lift (.cons hbMakeCodeLengths_blk30_lift (.cons hbMakeCodeLengths_blk31_lift (.cons hbMakeCodeLengths_blk32_lift (.cons hbMakeCodeLengths_blk33_lift (.cons hbMakeCodeLengths_blk34_lift (.cons hbMakeCodeLengths_blk35_lift (.cons hbMakeCodeLengths_blk36_lift (.cons hbMakeCodeLengths_blk37_lift (.cons hbMakeCodeLengths_blk38_lift (.cons hbMakeCodeLengths_blk39_lift .nil))))))))))))) (.cons hbMakeCodeLengths_blk40_lift (.cons hbMakeCodeLengths_blk41_lift (.cons hbMakeCodeLengths_blk42_lift (.cons hbMakeCodeLengths_blk43_lift (.cons hbMakeCodeLengths_blk44_lift (.cons hbMakeCodeLengths_blk45_lift (.cons hbMakeCodeLengths_blk46_lift (.cons hbMakeCodeLengths_blk47_lift (.cons hbMakeCodeLengths_blk48_lift (.cons hbMakeCodeLengths_blk49_lift (.cons hbMakeCodeLengths_blk50_lift (.cons hbMakeCodeLengths_blk51_lift (.cons hbMakeCodeLengths_blk52_lift (.cons hbMakeCodeLengths_blk53_lift .nil))))))))))))))))

theorem hbMakeCodeLengths_all64 : hbMakeCodeLengthsHints.allBlockIn64 = true := by
  decide +kernel

theorem hbMakeCodeLengths_relocs_eq : bZ2_hbMakeCodeLengthsAtom.relocs = [{ offset := 0xb4, kind := .call26, target := .sym "memset" false, addend := 0 }, { offset := 0x12c, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x318, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bz__AssertH__fail" false => [0x12c, 0x318]
--   .sym "memset" false => [0xb4]
theorem hbMakeCodeLengths_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0xb4, 0x12c, 0x318], pl.veneerAt bZ2_hbMakeCodeLengthsAtom.id off = none) :
    ∀ r ∈ bZ2_hbMakeCodeLengthsAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_hbMakeCodeLengthsAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_hbMakeCodeLengthsAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0xb4, 0x12c, 0x318].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem hbMakeCodeLengths_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_hbMakeCodeLengthsAtom.id off = none)
    (hoffs : (bZ2_hbMakeCodeLengthsAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_hbMakeCodeLengthsAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_hbMakeCodeLengthsAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths
