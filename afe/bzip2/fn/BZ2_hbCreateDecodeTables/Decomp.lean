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
# Decompiled `LowIR` + Translation Certificate for `hbCreateDecodeTables` (`.text.BZ2_hbCreateDecodeTables`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Huffman

private def hbCreateDecodeTables_blkBytes_0 : List (BitVec 8) :=
  [0x9f#8, 0x00#8, 0x05#8, 0x6b#8, 0xcd#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 4#5) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x78#64 } }

private def hbCreateDecodeTables_blkBytes_1 : List (BitVec 8) :=
  [0xf7#8, 0x0f#8, 0x1d#8, 0xf8#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xdf#8, 0x00#8, 0x00#8, 0x71#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0x20#8, 0xc0#8, 0x84#8, 0x3c#8, 0x20#8, 0x80#8, 0x00#8, 0xad#8, 0x20#8, 0x80#8, 0x01#8, 0xad#8, 0x20#8, 0x00#8, 0x80#8, 0x3d#8, 0x0d#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .str .X64 (.gpr 23#5) (.PreIndex (.sp) 0xffffffffffffffd0#64) },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 6#5) 0#12 false },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 1#5) 0x4c#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 1#5) 0x10#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 1#5) 0x30#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 1#5) 0x0#64) }
    ],
    term := some { inst := .bCond .LE 0xa0#64 } }

private def hbCreateDecodeTables_blkBytes_2 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x06#8, 0x2a#8]

@[expose] def hbCreateDecodeTables_blk_2 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 6#5) .LSL 0 }
    ],
    term := none }

private def hbCreateDecodeTables_blkBytes_3 : List (BitVec 8) :=
  [0x69#8, 0x14#8, 0x40#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0xf1#8, 0x29#8, 0x08#8, 0x09#8, 0x8b#8, 0x2a#8, 0x05#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0x2a#8, 0x05#8, 0x00#8, 0xb9#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_3 : FnMachBlock :=
  { startOff := 52,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.PostIndex (.gpr 3#5) 0x1#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 1#5) (.gpr 9#5) .LSL 2 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x4#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 9#5) 0x4#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

private def hbCreateDecodeTables_blkBytes_4 : List (BitVec 8) :=
  [0x36#8, 0xdc#8, 0x40#8, 0x29#8, 0x35#8, 0xd0#8, 0x41#8, 0x29#8, 0x33#8, 0x9c#8, 0x42#8, 0x29#8, 0x26#8, 0x8c#8, 0x43#8, 0x29#8, 0x22#8, 0xc8#8, 0x44#8, 0x29#8, 0x31#8, 0xc0#8, 0x45#8, 0x29#8, 0x2f#8, 0xb8#8, 0x46#8, 0x29#8, 0x2d#8, 0xb0#8, 0x47#8, 0x29#8, 0x2b#8, 0xa8#8, 0x48#8, 0x29#8, 0x29#8, 0xa0#8, 0x49#8, 0x29#8, 0x29#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbCreateDecodeTables_blk_4 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .ldp .W32 false (.gpr 22#5) (.gpr 23#5) (.Offset (.gpr 1#5) 0x4#64) },
      { inst := .ldp .W32 false (.gpr 21#5) (.gpr 20#5) (.Offset (.gpr 1#5) 0xc#64) },
      { inst := .ldp .W32 false (.gpr 19#5) (.gpr 7#5) (.Offset (.gpr 1#5) 0x14#64) },
      { inst := .ldp .W32 false (.gpr 6#5) (.gpr 3#5) (.Offset (.gpr 1#5) 0x1c#64) },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 18#5) (.Offset (.gpr 1#5) 0x24#64) },
      { inst := .ldp .W32 false (.gpr 17#5) (.gpr 16#5) (.Offset (.gpr 1#5) 0x2c#64) },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 14#5) (.Offset (.gpr 1#5) 0x34#64) },
      { inst := .ldp .W32 false (.gpr 13#5) (.gpr 12#5) (.Offset (.gpr 1#5) 0x3c#64) },
      { inst := .ldp .W32 false (.gpr 11#5) (.gpr 10#5) (.Offset (.gpr 1#5) 0x44#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 1#5) 0x4c#64) }
    ],
    term := some { inst := .b 0xa4#64 } }

private def hbCreateDecodeTables_blkBytes_5 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe9#8, 0x03#8, 0x06#8, 0x2a#8, 0xea#8, 0x03#8, 0x04#8, 0x2a#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbCreateDecodeTables_blk_5 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 4#5) .LSL 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def hbCreateDecodeTables_blkBytes_6 : List (BitVec 8) :=
  [0x5f#8, 0x01#8, 0x05#8, 0x6b#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0xa0#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_6 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff74#64 } }

private def hbCreateDecodeTables_blkBytes_7 : List (BitVec 8) :=
  [0xdf#8, 0x04#8, 0x00#8, 0x71#8, 0x8b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_7 : FnMachBlock :=
  { startOff := 152,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 6#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xfffffffffffffff0#64 } }

private def hbCreateDecodeTables_blkBytes_8 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x1f#8, 0xaa#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def hbCreateDecodeTables_blk_8 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def hbCreateDecodeTables_blkBytes_9 : List (BitVec 8) :=
  [0x6b#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0x01#8, 0x0b#8, 0xeb#8, 0xe0#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_9 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 9#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffdc#64 } }

private def hbCreateDecodeTables_blkBytes_10 : List (BitVec 8) :=
  [0x6c#8, 0x68#8, 0x6b#8, 0x38#8, 0x5f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_10 : FnMachBlock :=
  { startOff := 180,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def hbCreateDecodeTables_blkBytes_11 : List (BitVec 8) :=
  [0x4b#8, 0xd8#8, 0x28#8, 0xb8#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xf8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def hbCreateDecodeTables_blk_11 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .SXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffe0#64 } }

private def hbCreateDecodeTables_blkBytes_12 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe9#8, 0x03#8, 0x1f#8, 0x2a#8, 0xea#8, 0x03#8, 0x1f#8, 0x2a#8, 0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0xec#8, 0x03#8, 0x1f#8, 0x2a#8, 0xed#8, 0x03#8, 0x1f#8, 0x2a#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8, 0xef#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe6#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf3#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf5#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf7#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf6#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def hbCreateDecodeTables_blk_12 : FnMachBlock :=
  { startOff := 204,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def hbCreateDecodeTables_blkBytes_13 : List (BitVec 8) :=
  [0xf7#8, 0x02#8, 0x16#8, 0x0b#8, 0x9f#8, 0x00#8, 0x05#8, 0x6b#8, 0xb5#8, 0x02#8, 0x17#8, 0x0b#8, 0x36#8, 0xdc#8, 0x00#8, 0x29#8, 0x94#8, 0x02#8, 0x15#8, 0x0b#8, 0x73#8, 0x02#8, 0x14#8, 0x0b#8, 0x35#8, 0xd0#8, 0x01#8, 0x29#8, 0xe7#8, 0x00#8, 0x13#8, 0x0b#8, 0xc6#8, 0x00#8, 0x07#8, 0x0b#8, 0x33#8, 0x9c#8, 0x02#8, 0x29#8, 0x63#8, 0x00#8, 0x06#8, 0x0b#8, 0x42#8, 0x00#8, 0x03#8, 0x0b#8, 0x26#8, 0x8c#8, 0x03#8, 0x29#8, 0x52#8, 0x02#8, 0x02#8, 0x0b#8, 0x31#8, 0x02#8, 0x12#8, 0x0b#8, 0x22#8, 0xc8#8, 0x04#8, 0x29#8, 0x10#8, 0x02#8, 0x11#8, 0x0b#8, 0xef#8, 0x01#8, 0x10#8, 0x0b#8, 0x31#8, 0xc0#8, 0x05#8, 0x29#8, 0xce#8, 0x01#8, 0x0f#8, 0x0b#8, 0xad#8, 0x01#8, 0x0e#8, 0x0b#8, 0x2f#8, 0xb8#8, 0x06#8, 0x29#8, 0x8c#8, 0x01#8, 0x0d#8, 0x0b#8, 0x6b#8, 0x01#8, 0x0c#8, 0x0b#8, 0x2d#8, 0xb0#8, 0x07#8, 0x29#8, 0x4a#8, 0x01#8, 0x0b#8, 0x0b#8, 0x2b#8, 0xa8#8, 0x08#8, 0x29#8, 0x29#8, 0x01#8, 0x0a#8, 0x0b#8, 0x2a#8, 0xac#8, 0x4a#8, 0x29#8, 0x08#8, 0x01#8, 0x09#8, 0x0b#8, 0x29#8, 0xa0#8, 0x09#8, 0x29#8, 0x48#8, 0x01#8, 0x08#8, 0x0b#8, 0x69#8, 0x01#8, 0x08#8, 0x0b#8, 0x28#8, 0xa4#8, 0x0a#8, 0x29#8, 0x00#8, 0xc0#8, 0x84#8, 0x3c#8, 0x00#8, 0x80#8, 0x00#8, 0xad#8, 0x00#8, 0x80#8, 0x01#8, 0xad#8, 0x00#8, 0x00#8, 0x80#8, 0x3d#8, 0x2c#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_13 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 23#5) (.gpr 23#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 4#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 21#5) (.gpr 21#5) (.gpr 23#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 22#5) (.gpr 23#5) (.Offset (.gpr 1#5) 0x4#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 20#5) (.gpr 20#5) (.gpr 21#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 19#5) (.gpr 19#5) (.gpr 20#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 21#5) (.gpr 20#5) (.Offset (.gpr 1#5) 0xc#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 7#5) (.gpr 7#5) (.gpr 19#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 6#5) (.gpr 6#5) (.gpr 7#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 19#5) (.gpr 7#5) (.Offset (.gpr 1#5) 0x14#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 6#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 6#5) (.gpr 3#5) (.Offset (.gpr 1#5) 0x1c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 18#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 18#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 2#5) (.gpr 18#5) (.Offset (.gpr 1#5) 0x24#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 17#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 16#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 17#5) (.gpr 16#5) (.Offset (.gpr 1#5) 0x2c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 15#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 14#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 14#5) (.Offset (.gpr 1#5) 0x34#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 13#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 13#5) (.gpr 12#5) (.Offset (.gpr 1#5) 0x3c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 10#5) (.Offset (.gpr 1#5) 0x44#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 1#5) 0x54#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 1#5) 0x4c#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 1#5) 0x54#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x4c#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x30#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .bCond .GT 0x44#64 } }

private def hbCreateDecodeTables_blkBytes_14 : List (BitVec 8) :=
  [0x8a#8, 0x7c#8, 0x7e#8, 0x93#8, 0xab#8, 0x00#8, 0x04#8, 0x4b#8, 0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x49#8, 0x01#8, 0x01#8, 0x8b#8, 0x0a#8, 0x00#8, 0x0a#8, 0x8b#8, 0x29#8, 0x11#8, 0x00#8, 0x91#8]

@[expose] def hbCreateDecodeTables_blk_14 : FnMachBlock :=
  { startOff := 440,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 4#5) 62 31 },
      { inst := .addSubShift .W32 .SUB (.gpr 11#5) (.gpr 5#5) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 10#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 0#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 4#12 false }
    ],
    term := none }

private def hbCreateDecodeTables_blkBytes_15 : List (BitVec 8) :=
  [0x2d#8, 0xb1#8, 0x7f#8, 0x29#8, 0x6b#8, 0x05#8, 0x00#8, 0x71#8, 0x29#8, 0x11#8, 0x00#8, 0x91#8, 0x8c#8, 0x01#8, 0x0d#8, 0x4b#8, 0x88#8, 0x01#8, 0x08#8, 0x0b#8, 0x0c#8, 0x05#8, 0x00#8, 0x51#8, 0x08#8, 0x79#8, 0x1f#8, 0x53#8, 0x4c#8, 0x45#8, 0x00#8, 0xb8#8, 0x01#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_15 : FnMachBlock :=
  { startOff := 468,
    insts := [
      { inst := .ldp .W32 false (.gpr 13#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0xfffffffffffffffc#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 4#12 false },
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 12#5) (.gpr 13#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 12#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 1#12 false },
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 31 30 },
      { inst := .str .W32 (.gpr 12#5) (.PostIndex (.gpr 10#5) 0x4#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe0#64 } }

private def hbCreateDecodeTables_blkBytes_16 : List (BitVec 8) :=
  [0x9f#8, 0x00#8, 0x05#8, 0x6b#8, 0x0a#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_16 : FnMachBlock :=
  { startOff := 504,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 4#5) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x40#64 } }

private def hbCreateDecodeTables_blkBytes_17 : List (BitVec 8) :=
  [0x88#8, 0x7c#8, 0x7e#8, 0x93#8, 0x89#8, 0x7c#8, 0x40#8, 0x93#8, 0xaa#8, 0x7c#8, 0x40#8, 0x93#8, 0x0b#8, 0x01#8, 0x01#8, 0x8b#8, 0x08#8, 0x00#8, 0x08#8, 0x8b#8, 0x49#8, 0x01#8, 0x09#8, 0xcb#8, 0x6a#8, 0x11#8, 0x00#8, 0x91#8]

@[expose] def hbCreateDecodeTables_blk_17 : FnMachBlock :=
  { startOff := 512,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 4#5) 62 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 4#5) 0 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 5#5) 0 31 },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 8#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUB (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 11#5) 4#12 false }
    ],
    term := none }

private def hbCreateDecodeTables_blkBytes_18 : List (BitVec 8) :=
  [0x0b#8, 0x45#8, 0x40#8, 0xb8#8, 0x4c#8, 0x01#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x6b#8, 0x79#8, 0x1f#8, 0x53#8, 0x6b#8, 0x01#8, 0x0c#8, 0x4b#8, 0x6b#8, 0x09#8, 0x00#8, 0x11#8, 0x4b#8, 0x45#8, 0x00#8, 0xb8#8, 0x21#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def hbCreateDecodeTables_blk_18 : FnMachBlock :=
  { startOff := 540,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.PostIndex (.gpr 8#5) 0x4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .bitfield .W32 .UBFM (.gpr 11#5) (.gpr 11#5) 31 30 },
      { inst := .addSubShift .W32 .SUB (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 2#12 false },
      { inst := .str .W32 (.gpr 11#5) (.PostIndex (.gpr 10#5) 0x4#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe4#64 } }

private def hbCreateDecodeTables_blkBytes_19 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8, 0xf7#8, 0x07#8, 0x43#8, 0xf8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def hbCreateDecodeTables_blk_19 : FnMachBlock :=
  { startOff := 572,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.PostIndex (.sp) 0x30#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def hbCreateDecodeTablesMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := (List.append [hbCreateDecodeTables_blk_0, hbCreateDecodeTables_blk_1, hbCreateDecodeTables_blk_2, hbCreateDecodeTables_blk_3, hbCreateDecodeTables_blk_4, hbCreateDecodeTables_blk_5, hbCreateDecodeTables_blk_6, hbCreateDecodeTables_blk_7, hbCreateDecodeTables_blk_8, hbCreateDecodeTables_blk_9] [hbCreateDecodeTables_blk_10, hbCreateDecodeTables_blk_11, hbCreateDecodeTables_blk_12, hbCreateDecodeTables_blk_13, hbCreateDecodeTables_blk_14, hbCreateDecodeTables_blk_15, hbCreateDecodeTables_blk_16, hbCreateDecodeTables_blk_17, hbCreateDecodeTables_blk_18, hbCreateDecodeTables_blk_19]) }

@[expose] def hbCreateDecodeTables_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 3#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.vreg 0#5, .v128)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.vreg 0#5, .v128)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.vreg 0#5, .v128)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 10#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 5#5, .i64), (.gpr 3#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 5#5, .i64), (.gpr 3#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.vreg 0#5, .v128)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 21#5, .i64), (.gpr 1#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 7#5, .i64), (.gpr 6#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 18#5, .i64), (.gpr 17#5, .i64), (.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.vreg 0#5, .v128)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false }
]

@[expose] def hbCreateDecodeTables_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-48), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x23), (.slot 1, .savedCallee .x22), (.slot 2, .savedCallee .x21), (.slot 3, .savedCallee .x20), (.slot 4, .savedCallee .x19)], ssaLocs := [], hasFlags := false }
]

@[expose] def hbCreateDecodeTablesHints : FnHints :=
  { layout := {
      frameSize := 48,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .pad 8 8, .slot 1 16 8, .slot 2 24 8, .slot 3 32 8, .slot 4 40 8] },
    blockIns := (List.append hbCreateDecodeTables_blockIns_c0 hbCreateDecodeTables_blockIns_c1),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def hbCreateDecodeTables_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %7
      .pure .trunc64to32 [2],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .LE 0) 5 [4, 6, 5, 9, 7, 8, 10] 1 [4, 9, 6, 5, 10, 7] }

-- Block 1 (%0=x6, %1=x1, %2=x4, %3=x5, %4=x0, %5=x3)
@[expose] def hbCreateDecodeTables_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const128 0x0#128) [],  -- %6
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure (.const64 0x4c#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .storeQ 0 6,  -- effect
      .pure (.const64 0x10#64) [],  -- %13
      .pure .add64 [12, 0],  -- %14
      .storePairQ 0 8 8,  -- effect
      .pure (.const64 0x30#64) [],  -- %15
      .pure .add64 [14, 0],  -- %16
      .storePairQ 0 10 10,  -- effect
      .storeQ 15 10  -- effect
    ],
    term := .condBr (.flags .LE 6) 12 [14, 13, 15, 12, 10] 2 [16, 11, 15, 14, 13, 12, 10] }

-- Block 2 (%0=x6, %1=x3, %2=x1, %3=x4, %4=x5, %5=x0, %6=v0)
@[expose] def hbCreateDecodeTables_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .v128],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 3 [9, 0, 8, 7, 6, 5, 4] }

-- Block 3 (%0=x3, %1=x8, %2=x1, %3=x4, %4=x5, %5=x0, %6=v0)
@[expose] def hbCreateDecodeTables_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .v128],
    ops := [
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .B8 false false 8,  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .sub64 [9, 0],  -- %11
      .pure .subFlags64 [10, 1],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure (.shl64Imm 2) [0],  -- %14
      .pure .add64 [12, 0],  -- %15
      .pure (.const64 0x4#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const64 0x4#64) [],  -- %21
      .pure .add64 [6, 0],  -- %22
      .store .W32 0 2  -- effect
    ],
    term := .condBr (.flags .NE 10) 3 [14, 11, 20, 19, 18, 17, 16] 4 [20, 19, 18, 17, 16] }

-- Block 4 (%0=x1, %1=x4, %2=x5, %3=x0, %4=v0)
@[expose] def hbCreateDecodeTables_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .v128],
    ops := [
      .pure (.const64 0x4#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .trunc64to32 [0],  -- %8
      .pure (.lsr64Imm 32) [1],  -- %9
      .pure .trunc64to32 [0],  -- %10
      .pure (.const64 0xc#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.lsr64Imm 32) [1],  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.const64 0x14#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.lsr64Imm 32) [1],  -- %21
      .pure .trunc64to32 [0],  -- %22
      .pure (.const64 0x1c#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .load .X64 false true 0,  -- %25
      .pure .trunc64to32 [0],  -- %26
      .pure (.lsr64Imm 32) [1],  -- %27
      .pure .trunc64to32 [0],  -- %28
      .pure (.const64 0x24#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .load .X64 false true 0,  -- %31
      .pure .trunc64to32 [0],  -- %32
      .pure (.lsr64Imm 32) [1],  -- %33
      .pure .trunc64to32 [0],  -- %34
      .pure (.const64 0x2c#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .load .X64 false true 0,  -- %37
      .pure .trunc64to32 [0],  -- %38
      .pure (.lsr64Imm 32) [1],  -- %39
      .pure .trunc64to32 [0],  -- %40
      .pure (.const64 0x34#64) [],  -- %41
      .pure .add64 [41, 0],  -- %42
      .load .X64 false true 0,  -- %43
      .pure .trunc64to32 [0],  -- %44
      .pure (.lsr64Imm 32) [1],  -- %45
      .pure .trunc64to32 [0],  -- %46
      .pure (.const64 0x3c#64) [],  -- %47
      .pure .add64 [47, 0],  -- %48
      .load .X64 false true 0,  -- %49
      .pure .trunc64to32 [0],  -- %50
      .pure (.lsr64Imm 32) [1],  -- %51
      .pure .trunc64to32 [0],  -- %52
      .pure (.const64 0x44#64) [],  -- %53
      .pure .add64 [53, 0],  -- %54
      .load .X64 false true 0,  -- %55
      .pure .trunc64to32 [0],  -- %56
      .pure (.lsr64Imm 32) [1],  -- %57
      .pure .trunc64to32 [0],  -- %58
      .pure (.const64 0x4c#64) [],  -- %59
      .pure .add64 [59, 0],  -- %60
      .load .X64 false true 0,  -- %61
      .pure .trunc64to32 [0],  -- %62
      .pure (.lsr64Imm 32) [1],  -- %63
      .pure .trunc64to32 [0],  -- %64
      .pure .zext32to64 [54],  -- %65
      .pure .zext32to64 [57],  -- %66
      .pure .zext32to64 [52],  -- %67
      .pure .zext32to64 [51],  -- %68
      .pure .zext32to64 [48],  -- %69
      .pure .zext32to64 [47],  -- %70
      .pure .zext32to64 [44],  -- %71
      .pure .zext32to64 [43],  -- %72
      .pure .zext32to64 [40],  -- %73
      .pure .zext32to64 [39],  -- %74
      .pure .zext32to64 [36],  -- %75
      .pure .zext32to64 [35],  -- %76
      .pure .zext32to64 [32],  -- %77
      .pure .zext32to64 [31],  -- %78
      .pure .zext32to64 [28],  -- %79
      .pure .zext32to64 [27],  -- %80
      .pure .zext32to64 [24],  -- %81
      .pure .zext32to64 [23],  -- %82
      .pure .zext32to64 [20],  -- %83
      .pure .zext32to64 [19]  -- %84
    ],
    term := .jump 13 [19, 18, 83, 82, 17, 84, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 81, 80] }

-- Block 5 (%0=x6, %1=x4, %2=x5, %3=x1, %4=x3, %5=x2, %6=x0)
@[expose] def hbCreateDecodeTables_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .zext32to64 [8]  -- %18
    ],
    term := .jump 7 [18, 2, 16, 15, 14, 1, 13, 0, 17, 12] }

-- Block 6 (%0=x10, %1=x5, %2=x6, %3=x1, %4=x4, %5=x0, %6=x3, %7=x9, %8=x2, %9=x8)
@[expose] def hbCreateDecodeTables_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .add32 [1, 0],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .condBr (.flags .EQ 4) 1 [15, 14, 13, 16, 12, 11] 7 [15, 0, 16, 14, 11, 10, 9, 8, 13, 12] }

-- Block 7 (%0=x6, %1=x10, %2=x5, %3=x1, %4=x3, %5=x9, %6=x2, %7=x8, %8=x4, %9=x0)
@[expose] def hbCreateDecodeTables_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1]  -- %13
    ],
    term := .condBr (.flags .LT 0) 6 [12, 11, 13, 10, 5, 4, 9, 8, 7, 6] 8 [9, 12, 8, 7, 6, 11, 13, 10, 5, 4] }

-- Block 8 (%0=x3, %1=x10, %2=x9, %3=x2, %4=x8, %5=x5, %6=x6, %7=x1, %8=x4, %9=x0)
@[expose] def hbCreateDecodeTables_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [1, 0]  -- %12
    ],
    term := .jump 10 [12, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 9 (%0=x11, %1=x9, %2=x10, %3=x5, %4=x3, %5=x6, %6=x1, %7=x2, %8=x8, %9=x4, %10=x0)
@[expose] def hbCreateDecodeTables_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .sub64 [11, 0],  -- %13
      .pure .subFlags64 [12, 1]  -- %14
    ],
    term := .condBr (.flags .EQ 0) 6 [12, 11, 9, 8, 5, 4, 10, 13, 7, 6] 10 [10, 2, 12, 13, 7, 6, 11, 9, 8, 5, 4] }

-- Block 10 (%0=x3, %1=x11, %2=x10, %3=x9, %4=x2, %5=x8, %6=x5, %7=x6, %8=x1, %9=x4, %10=x0)
@[expose] def hbCreateDecodeTables_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [10, 9],  -- %11
      .load .B8 false false 0,  -- %12
      .pure .trunc64to32 [10],  -- %13
      .pure .sub32 [0, 1],  -- %14
      .pure .subFlags32 [1, 2]  -- %15
    ],
    term := .condBr (.flags .NE 0) 9 [14, 12, 13, 9, 15, 8, 7, 11, 10, 6, 5] 11 [11, 10, 14, 12, 13, 9, 15, 8, 7, 6, 5] }

-- Block 11 (%0=x2, %1=x8, %2=x11, %3=x9, %4=x10, %5=x5, %6=x3, %7=x6, %8=x1, %9=x4, %10=x0)
@[expose] def hbCreateDecodeTables_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %11
      .pure .sext32to64 [0],  -- %12
      .pure (.shl64Imm 2) [0],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [14],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure .zext32to64 [0]  -- %19
    ],
    term := .jump 9 [17, 16, 15, 14, 13, 12, 11, 19, 0, 10, 9] }

-- Block 12 (%0=x4, %1=x5, %2=x1, %3=x0, %4=v0)
@[expose] def hbCreateDecodeTables_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .v128],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure .zext32to64 [3],  -- %65
      .pure .zext32to64 [1],  -- %66
      .pure .zext32to64 [8],  -- %67
      .pure .zext32to64 [12],  -- %68
      .pure .zext32to64 [16],  -- %69
      .pure .zext32to64 [20],  -- %70
      .pure .zext32to64 [24],  -- %71
      .pure .zext32to64 [28],  -- %72
      .pure .zext32to64 [32],  -- %73
      .pure .zext32to64 [36],  -- %74
      .pure .zext32to64 [40],  -- %75
      .pure .zext32to64 [44],  -- %76
      .pure .zext32to64 [48],  -- %77
      .pure .zext32to64 [52],  -- %78
      .pure .zext32to64 [56],  -- %79
      .pure .zext32to64 [60],  -- %80
      .pure .zext32to64 [64],  -- %81
      .pure .zext32to64 [68],  -- %82
      .pure .zext32to64 [72],  -- %83
      .pure .zext32to64 [76]  -- %84
    ],
    term := .jump 13 [19, 18, 84, 83, 17, 82, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 81, 80] }

-- Block 13 (%0=x23, %1=x22, %2=x4, %3=x5, %4=x21, %5=x1, %6=x20, %7=x19, %8=x7, %9=x6, %10=x3, %11=x2, %12=x18, %13=x17, %14=x16, %15=x15, %16=x14, %17=x13, %18=x12, %19=x11, %20=x10, %21=x9, %22=x8, %23=x0, %24=v0)
@[expose] def hbCreateDecodeTables_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .v128],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .add32 [1, 0],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .add32 [0, 5],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure .zext32to64 [8],  -- %36
      .pure (.shl64Imm 32) [0],  -- %37
      .pure .or64 [2, 0],  -- %38
      .pure (.const64 0x4#64) [],  -- %39
      .pure .add64 [34, 0],  -- %40
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [34],  -- %41
      .pure .add32 [0, 8],  -- %42
      .pure .trunc64to32 [35],  -- %43
      .pure .add32 [0, 1],  -- %44
      .pure .zext32to64 [11],  -- %45
      .pure .zext32to64 [3],  -- %46
      .pure (.shl64Imm 32) [0],  -- %47
      .pure .or64 [2, 0],  -- %48
      .pure (.const64 0xc#64) [],  -- %49
      .pure .add64 [44, 0],  -- %50
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [42],  -- %51
      .pure .add32 [0, 7],  -- %52
      .pure .trunc64to32 [43],  -- %53
      .pure .add32 [0, 1],  -- %54
      .pure .zext32to64 [10],  -- %55
      .pure .zext32to64 [3],  -- %56
      .pure (.shl64Imm 32) [0],  -- %57
      .pure .or64 [2, 0],  -- %58
      .pure (.const64 0x14#64) [],  -- %59
      .pure .add64 [54, 0],  -- %60
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [50],  -- %61
      .pure .add32 [0, 7],  -- %62
      .pure .trunc64to32 [51],  -- %63
      .pure .add32 [0, 1],  -- %64
      .pure .zext32to64 [10],  -- %65
      .pure .zext32to64 [3],  -- %66
      .pure (.shl64Imm 32) [0],  -- %67
      .pure .or64 [2, 0],  -- %68
      .pure (.const64 0x1c#64) [],  -- %69
      .pure .add64 [64, 0],  -- %70
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [58],  -- %71
      .pure .add32 [0, 7],  -- %72
      .pure .trunc64to32 [59],  -- %73
      .pure .add32 [0, 1],  -- %74
      .pure .zext32to64 [10],  -- %75
      .pure .zext32to64 [3],  -- %76
      .pure (.shl64Imm 32) [0],  -- %77
      .pure .or64 [2, 0],  -- %78
      .pure (.const64 0x24#64) [],  -- %79
      .pure .add64 [74, 0],  -- %80
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [66],  -- %81
      .pure .add32 [0, 7],  -- %82
      .pure .trunc64to32 [67],  -- %83
      .pure .add32 [0, 1],  -- %84
      .pure .zext32to64 [10],  -- %85
      .pure .zext32to64 [3],  -- %86
      .pure (.shl64Imm 32) [0],  -- %87
      .pure .or64 [2, 0],  -- %88
      .pure (.const64 0x2c#64) [],  -- %89
      .pure .add64 [84, 0],  -- %90
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [74],  -- %91
      .pure .add32 [0, 7],  -- %92
      .pure .trunc64to32 [75],  -- %93
      .pure .add32 [0, 1],  -- %94
      .pure .zext32to64 [10],  -- %95
      .pure .zext32to64 [3],  -- %96
      .pure (.shl64Imm 32) [0],  -- %97
      .pure .or64 [2, 0],  -- %98
      .pure (.const64 0x34#64) [],  -- %99
      .pure .add64 [94, 0],  -- %100
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [82],  -- %101
      .pure .add32 [0, 7],  -- %102
      .pure .trunc64to32 [83],  -- %103
      .pure .add32 [0, 1],  -- %104
      .pure .zext32to64 [10],  -- %105
      .pure .zext32to64 [3],  -- %106
      .pure (.shl64Imm 32) [0],  -- %107
      .pure .or64 [2, 0],  -- %108
      .pure (.const64 0x3c#64) [],  -- %109
      .pure .add64 [104, 0],  -- %110
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [90],  -- %111
      .pure .add32 [0, 7],  -- %112
      .pure .zext32to64 [8],  -- %113
      .pure .zext32to64 [1],  -- %114
      .pure (.shl64Imm 32) [0],  -- %115
      .pure .or64 [2, 0],  -- %116
      .pure (.const64 0x44#64) [],  -- %117
      .pure .add64 [112, 0],  -- %118
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [97],  -- %119
      .pure .add32 [0, 7],  -- %120
      .pure (.const64 0x54#64) [],  -- %121
      .pure .add64 [116, 0],  -- %122
      .load .X64 false true 0,  -- %123
      .pure .trunc64to32 [0],  -- %124
      .pure (.lsr64Imm 32) [1],  -- %125
      .pure .trunc64to32 [0],  -- %126
      .pure .trunc64to32 [104],  -- %127
      .pure .add32 [0, 7],  -- %128
      .pure .zext32to64 [8],  -- %129
      .pure .zext32to64 [1],  -- %130
      .pure (.shl64Imm 32) [0],  -- %131
      .pure .or64 [2, 0],  -- %132
      .pure (.const64 0x4c#64) [],  -- %133
      .pure .add64 [128, 0],  -- %134
      .store .X64 0 2,  -- effect
      .pure .add32 [10, 6],  -- %135
      .pure .add32 [9, 0],  -- %136
      .pure .zext32to64 [1],  -- %137
      .pure .zext32to64 [1],  -- %138
      .pure (.shl64Imm 32) [0],  -- %139
      .pure .or64 [2, 0],  -- %140
      .pure (.const64 0x54#64) [],  -- %141
      .pure .add64 [136, 0],  -- %142
      .store .X64 0 2,  -- effect
      .pure (.const64 0x4c#64) [],  -- %143
      .pure .add64 [120, 0],  -- %144
      .storeQ 0 120,  -- effect
      .pure (.const64 0x10#64) [],  -- %145
      .pure .add64 [122, 0],  -- %146
      .storePairQ 0 122 122,  -- effect
      .pure (.const64 0x30#64) [],  -- %147
      .pure .add64 [124, 0],  -- %148
      .storePairQ 0 124 124,  -- effect
      .storeQ 125 124  -- effect
    ],
    term := .condBr (.flags .GT 117) 16 [146, 145, 143, 125] 14 [146, 145, 143, 125] }

-- Block 14 (%0=x4, %1=x5, %2=x1, %3=x0)
@[expose] def hbCreateDecodeTables_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 62 31) [3],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure .trunc64to32 [5],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .add32 [4, 0],  -- %12
      .pure .add64 [8, 10],  -- %13
      .pure .add64 [10, 9],  -- %14
      .pure (.const64 0x4#64) [],  -- %15
      .pure .add64 [2, 0],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .zext32to64 [7]  -- %18
    ],
    term := .jump 15 [2, 1, 0, 4, 18, 17, 16, 15] }

-- Block 15 (%0=x9, %1=x11, %2=x8, %3=x10, %4=x4, %5=x5, %6=x1, %7=x0)
@[expose] def hbCreateDecodeTables_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure .trunc64to32 [0],  -- %11
      .pure (.lsr64Imm 32) [1],  -- %12
      .pure .trunc64to32 [0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure (.const64 0x4#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .pure .sub32 [6, 8],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure (.shl32Imm 1) [2],  -- %25
      .pure (.const64 0x4#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .store .W32 24 3,  -- effect
      .pure .zext32to64 [11],  -- %28
      .pure .zext32to64 [3]  -- %29
    ],
    term := .condBr (.flags .NE 12) 15 [10, 1, 0, 2, 25, 24, 23, 22] 16 [25, 24, 23, 22] }

-- Block 16 (%0=x4, %1=x5, %2=x1, %3=x0)
@[expose] def hbCreateDecodeTables_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .GE 0) 19 [] 17 [7, 6, 5, 4] }

-- Block 17 (%0=x4, %1=x5, %2=x1, %3=x0)
@[expose] def hbCreateDecodeTables_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 62 31) [3],  -- %4
      .pure (.sbfm64 0 31) [4],  -- %5
      .pure (.sbfm64 0 31) [4],  -- %6
      .pure .add64 [2, 4],  -- %7
      .pure .add64 [4, 3],  -- %8
      .pure .sub64 [2, 3],  -- %9
      .pure (.const64 0x4#64) [],  -- %10
      .pure .add64 [3, 0]  -- %11
    ],
    term := .jump 18 [3, 0, 2] }

-- Block 18 (%0=x8, %1=x10, %2=x9)
@[expose] def hbCreateDecodeTables_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 4,  -- %5
      .load .W32 false false 4,  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .sub64 [5, 0],  -- %8
      .pure .subFlags64 [6, 1],  -- %9
      .pure (.shl32Imm 1) [4],  -- %10
      .pure .sub32 [0, 4],  -- %11
      .pure (.const32 0x2#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.const64 0x4#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .store .W32 14 2  -- effect
    ],
    term := .condBr (.flags .NE 6) 18 [11, 0, 7] 19 [] }

-- Block 19 (no params)
@[expose] def hbCreateDecodeTables_ir_19 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def hbCreateDecodeTablesIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := (List.append [hbCreateDecodeTables_ir_0, hbCreateDecodeTables_ir_1, hbCreateDecodeTables_ir_2, hbCreateDecodeTables_ir_3, hbCreateDecodeTables_ir_4, hbCreateDecodeTables_ir_5, hbCreateDecodeTables_ir_6, hbCreateDecodeTables_ir_7, hbCreateDecodeTables_ir_8, hbCreateDecodeTables_ir_9] [hbCreateDecodeTables_ir_10, hbCreateDecodeTables_ir_11, hbCreateDecodeTables_ir_12, hbCreateDecodeTables_ir_13, hbCreateDecodeTables_ir_14, hbCreateDecodeTables_ir_15, hbCreateDecodeTables_ir_16, hbCreateDecodeTables_ir_17, hbCreateDecodeTables_ir_18, hbCreateDecodeTables_ir_19]) }

private def hbCreateDecodeTablesBlockOffs : List Nat := (List.append [0, 8, 48, 52, 80, 124, 140, 152, 160, 168] [180, 192, 204, 284, 440, 468, 504, 512, 540, 572])

private def hbCreateDecodeTablesChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], hbCreateDecodeTables_blkBytes_0), ([], hbCreateDecodeTables_blkBytes_1), ([], hbCreateDecodeTables_blkBytes_2), ([], hbCreateDecodeTables_blkBytes_3), ([], hbCreateDecodeTables_blkBytes_4), ([], hbCreateDecodeTables_blkBytes_5), ([], hbCreateDecodeTables_blkBytes_6), ([], hbCreateDecodeTables_blkBytes_7), ([], hbCreateDecodeTables_blkBytes_8), ([], hbCreateDecodeTables_blkBytes_9)] [([], hbCreateDecodeTables_blkBytes_10), ([], hbCreateDecodeTables_blkBytes_11), ([], hbCreateDecodeTables_blkBytes_12), ([], hbCreateDecodeTables_blkBytes_13), ([], hbCreateDecodeTables_blkBytes_14), ([], hbCreateDecodeTables_blkBytes_15), ([], hbCreateDecodeTables_blkBytes_16), ([], hbCreateDecodeTables_blkBytes_17), ([], hbCreateDecodeTables_blkBytes_18), ([], hbCreateDecodeTables_blkBytes_19)])

private def hbCreateDecodeTablesTail : List (BitVec 8) := []

private theorem hbCreateDecodeTables_meta_ok :
    checkFnCertMeta bZ2_hbCreateDecodeTablesAtom hbCreateDecodeTablesMachCFG hbCreateDecodeTablesHints hbCreateDecodeTablesIR hbCreateDecodeTablesChunks hbCreateDecodeTablesTail hbCreateDecodeTablesBlockOffs = true := by
  decide +kernel

private theorem hbCreateDecodeTables_blk0_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_0 hbCreateDecodeTables_blk_0 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk0_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 0 hbCreateDecodeTables_blk_0 == some hbCreateDecodeTables_ir_0) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk1_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_1 hbCreateDecodeTables_blk_1 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk1_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 1 hbCreateDecodeTables_blk_1 == some hbCreateDecodeTables_ir_1) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk2_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_2 hbCreateDecodeTables_blk_2 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk2_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 2 hbCreateDecodeTables_blk_2 == some hbCreateDecodeTables_ir_2) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk3_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_3 hbCreateDecodeTables_blk_3 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk3_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 3 hbCreateDecodeTables_blk_3 == some hbCreateDecodeTables_ir_3) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk4_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_4 hbCreateDecodeTables_blk_4 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk4_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 4 hbCreateDecodeTables_blk_4 == some hbCreateDecodeTables_ir_4) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk5_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_5 hbCreateDecodeTables_blk_5 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk5_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 5 hbCreateDecodeTables_blk_5 == some hbCreateDecodeTables_ir_5) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk6_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_6 hbCreateDecodeTables_blk_6 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk6_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 6 hbCreateDecodeTables_blk_6 == some hbCreateDecodeTables_ir_6) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk7_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_7 hbCreateDecodeTables_blk_7 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk7_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 7 hbCreateDecodeTables_blk_7 == some hbCreateDecodeTables_ir_7) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk8_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_8 hbCreateDecodeTables_blk_8 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk8_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 8 hbCreateDecodeTables_blk_8 == some hbCreateDecodeTables_ir_8) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk9_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_9 hbCreateDecodeTables_blk_9 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk9_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 9 hbCreateDecodeTables_blk_9 == some hbCreateDecodeTables_ir_9) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk10_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_10 hbCreateDecodeTables_blk_10 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk10_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 10 hbCreateDecodeTables_blk_10 == some hbCreateDecodeTables_ir_10) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk11_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_11 hbCreateDecodeTables_blk_11 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk11_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 11 hbCreateDecodeTables_blk_11 == some hbCreateDecodeTables_ir_11) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk12_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_12 hbCreateDecodeTables_blk_12 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk12_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 12 hbCreateDecodeTables_blk_12 == some hbCreateDecodeTables_ir_12) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk13_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_13 hbCreateDecodeTables_blk_13 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk13_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 13 hbCreateDecodeTables_blk_13 == some hbCreateDecodeTables_ir_13) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk14_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_14 hbCreateDecodeTables_blk_14 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk14_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 14 hbCreateDecodeTables_blk_14 == some hbCreateDecodeTables_ir_14) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk15_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_15 hbCreateDecodeTables_blk_15 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk15_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 15 hbCreateDecodeTables_blk_15 == some hbCreateDecodeTables_ir_15) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk16_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_16 hbCreateDecodeTables_blk_16 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk16_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 16 hbCreateDecodeTables_blk_16 == some hbCreateDecodeTables_ir_16) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk17_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_17 hbCreateDecodeTables_blk_17 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk17_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 17 hbCreateDecodeTables_blk_17 == some hbCreateDecodeTables_ir_17) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk18_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_18 hbCreateDecodeTables_blk_18 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk18_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 18 hbCreateDecodeTables_blk_18 == some hbCreateDecodeTables_ir_18) = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk19_mach :
    checkFnMachBlockBytes bZ2_hbCreateDecodeTablesAtom.relocs hbCreateDecodeTables_blkBytes_19 hbCreateDecodeTables_blk_19 = true := by
  decide +kernel
private theorem hbCreateDecodeTables_blk19_lift :
    (liftFnBlockFast hbCreateDecodeTablesBlockOffs hbCreateDecodeTablesHints 19 hbCreateDecodeTables_blk_19 == some hbCreateDecodeTables_ir_19) = true := by
  decide +kernel

theorem hbCreateDecodeTables_decompiled :
    checkFnDecompiled bZ2_hbCreateDecodeTablesAtom hbCreateDecodeTablesMachCFG hbCreateDecodeTablesHints hbCreateDecodeTablesIR = true :=
  checkFnDecompiled_of_perBlock hbCreateDecodeTablesChunks hbCreateDecodeTablesTail hbCreateDecodeTablesBlockOffs hbCreateDecodeTables_meta_ok
    (ListForall2.append (.cons hbCreateDecodeTables_blk0_mach (.cons hbCreateDecodeTables_blk1_mach (.cons hbCreateDecodeTables_blk2_mach (.cons hbCreateDecodeTables_blk3_mach (.cons hbCreateDecodeTables_blk4_mach (.cons hbCreateDecodeTables_blk5_mach (.cons hbCreateDecodeTables_blk6_mach (.cons hbCreateDecodeTables_blk7_mach (.cons hbCreateDecodeTables_blk8_mach (.cons hbCreateDecodeTables_blk9_mach .nil)))))))))) (.cons hbCreateDecodeTables_blk10_mach (.cons hbCreateDecodeTables_blk11_mach (.cons hbCreateDecodeTables_blk12_mach (.cons hbCreateDecodeTables_blk13_mach (.cons hbCreateDecodeTables_blk14_mach (.cons hbCreateDecodeTables_blk15_mach (.cons hbCreateDecodeTables_blk16_mach (.cons hbCreateDecodeTables_blk17_mach (.cons hbCreateDecodeTables_blk18_mach (.cons hbCreateDecodeTables_blk19_mach .nil)))))))))))
    (ListForall2.append_zipIdx 10 (.cons hbCreateDecodeTables_blk0_lift (.cons hbCreateDecodeTables_blk1_lift (.cons hbCreateDecodeTables_blk2_lift (.cons hbCreateDecodeTables_blk3_lift (.cons hbCreateDecodeTables_blk4_lift (.cons hbCreateDecodeTables_blk5_lift (.cons hbCreateDecodeTables_blk6_lift (.cons hbCreateDecodeTables_blk7_lift (.cons hbCreateDecodeTables_blk8_lift (.cons hbCreateDecodeTables_blk9_lift .nil)))))))))) (.cons hbCreateDecodeTables_blk10_lift (.cons hbCreateDecodeTables_blk11_lift (.cons hbCreateDecodeTables_blk12_lift (.cons hbCreateDecodeTables_blk13_lift (.cons hbCreateDecodeTables_blk14_lift (.cons hbCreateDecodeTables_blk15_lift (.cons hbCreateDecodeTables_blk16_lift (.cons hbCreateDecodeTables_blk17_lift (.cons hbCreateDecodeTables_blk18_lift (.cons hbCreateDecodeTables_blk19_lift .nil)))))))))))

theorem hbCreateDecodeTables_all64 : hbCreateDecodeTablesHints.allBlockIn64 = true := by
  decide +kernel

theorem hbCreateDecodeTables_relocs_eq : bZ2_hbCreateDecodeTablesAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables
