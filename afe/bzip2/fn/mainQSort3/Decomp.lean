/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Blocksort

/-!
# Decompiled `LowIR` + Translation Certificate for `mainQSort3` (`.text.mainQSort3`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.mainQSort3

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

-- SymId 0: BZ2_bz__AssertH__fail (1 args -> 0 rets)
-- SymId 1: atom:mainSimpleSortAtomId (8 args -> 0 rets)
-- SymId 2: atom:mmed3AtomId (3 args -> 1 rets)

private def mainQSort3_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xff#8, 0x43#8, 0x13#8, 0xd1#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x33#8, 0x00#8, 0x80#8, 0x52#8, 0xfb#8, 0xe3#8, 0x0c#8, 0x91#8, 0xf4#8, 0xa3#8, 0x06#8, 0x91#8, 0xfc#8, 0x63#8, 0x00#8, 0x91#8, 0xe6#8, 0x0b#8, 0x00#8, 0xf9#8, 0xe3#8, 0x0f#8, 0x00#8, 0xb9#8, 0xe2#8, 0x03#8, 0x00#8, 0xf9#8, 0xe4#8, 0x3b#8, 0x03#8, 0xb9#8, 0xe5#8, 0xab#8, 0x01#8, 0xb9#8, 0xe8#8, 0x1b#8, 0x00#8, 0xb9#8, 0x10#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1232#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 19#5) 0x1#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 824#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.sp) 424#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 24#12 false },
      { inst := .str .X64 (.gpr 6#5) (.Offset (.sp) 0x10#64) },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.sp) 0xc#64) },
      { inst := .str .X64 (.gpr 2#5) (.Offset (.sp) 0x0#64) },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.sp) 0x338#64) },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.sp) 0x1a8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x18#64) }
    ],
    term := some { inst := .b 0x40#64 } }

private def mainQSort3_blkBytes_1 : List (BitVec 8) :=
  [0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe3#8, 0x0f#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe4#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe5#8, 0x03#8, 0x19#8, 0x2a#8, 0xe6#8, 0x03#8, 0x18#8, 0x2a#8, 0xe7#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xb9#8, 0x28#8, 0x1b#8, 0xf8#8, 0x37#8]

@[expose] def mainQSort3_blk_1 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.sp) 0xc#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 7#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom mainSimpleSortAtomId 0) 8 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 31 0x364#64 } }

private def mainQSort3_blkBytes_2 : List (BitVec 8) :=
  [0xbf#8, 0x02#8, 0x00#8, 0x71#8, 0xf3#8, 0x03#8, 0x15#8, 0x2a#8, 0xcd#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_2 : FnMachBlock :=
  { startOff := 136,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 0#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x358#64 } }

private def mainQSort3_blkBytes_3 : List (BitVec 8) :=
  [0x75#8, 0x06#8, 0x00#8, 0x51#8, 0x7f#8, 0x8a#8, 0x01#8, 0x71#8, 0x63#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_3 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 21#5) (.gpr 19#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 19#5) 98#12 false }
    ],
    term := some { inst := .bCond .CC 0xc#64 } }

private def mainQSort3_blkBytes_4 : List (BitVec 8) :=
  [0x20#8, 0x7d#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def mainQSort3_blk_4 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3e9#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 }
    ],
    term := none }

private def mainQSort3_blkBytes_5 : List (BitVec 8) :=
  [0x7a#8, 0x5b#8, 0x75#8, 0xb8#8, 0x99#8, 0x5a#8, 0x75#8, 0xb8#8, 0x98#8, 0x5b#8, 0x75#8, 0xb8#8, 0x28#8, 0x03#8, 0x1a#8, 0x4b#8, 0x1f#8, 0x51#8, 0x00#8, 0x71#8, 0xeb#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_5 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.RegOffset (.gpr 27#5) (.gpr 21#5) .UXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.RegOffset (.gpr 20#5) (.gpr 21#5) .UXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.RegOffset (.gpr 28#5) (.gpr 21#5) .UXTW 2) },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 25#5) (.gpr 26#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 20#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffff9c#64 } }

private def mainQSort3_blkBytes_6 : List (BitVec 8) :=
  [0x1f#8, 0x3f#8, 0x00#8, 0x71#8, 0xaa#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_6 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 24#5) 15#12 false }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffff94#64 } }

private def mainQSort3_blkBytes_7 : List (BitVec 8) :=
  [0x28#8, 0x03#8, 0x1a#8, 0x0b#8, 0x5c#8, 0x7f#8, 0x40#8, 0x93#8, 0xea#8, 0xda#8, 0x79#8, 0xb8#8, 0x08#8, 0x7d#8, 0x01#8, 0x13#8, 0xe9#8, 0x7a#8, 0x7c#8, 0xb8#8, 0x4a#8, 0x01#8, 0x18#8, 0x0b#8, 0xe8#8, 0xda#8, 0x68#8, 0xb8#8, 0xc1#8, 0x4a#8, 0x6a#8, 0x38#8, 0x29#8, 0x01#8, 0x18#8, 0x0b#8, 0x08#8, 0x01#8, 0x18#8, 0x0b#8, 0xc0#8, 0x4a#8, 0x69#8, 0x38#8, 0xc2#8, 0x4a#8, 0x68#8, 0x38#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xeb#8, 0x03#8, 0x19#8, 0x2a#8, 0xea#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe9#8, 0x03#8, 0x19#8, 0x2a#8, 0xec#8, 0x03#8, 0x1a#8, 0x2a#8, 0x9f#8, 0x01#8, 0x09#8, 0x6b#8, 0x6d#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_7 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 25#5) (.gpr 26#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 28#5) (.gpr 26#5) 0 31 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 23#5) (.gpr 25#5) .SXTW 2) },
      { inst := .bitfield .W32 .SBFM (.gpr 8#5) (.gpr 8#5) 1 31 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 23#5) (.gpr 28#5) .UXTX 2) },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 24#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .SXTW 2) },
      { inst := .ldr .W32 .B8 false (.gpr 1#5) (.RegOffset (.gpr 22#5) (.gpr 10#5) .UXTW 0) },
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 24#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 24#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 0#5) (.RegOffset (.gpr 22#5) (.gpr 9#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 2#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTW 0) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.atom mmed3AtomId 0) 3 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xc#64 } }

private def mainQSort3_blkBytes_8 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x0c#8, 0x2a#8, 0x21#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_8 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .b 0x84#64 } }

private def mainQSort3_blkBytes_9 : List (BitVec 8) :=
  [0x4a#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def mainQSort3_blk_9 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 10#5) 0 31 }
    ],
    term := none }

private def mainQSort3_blkBytes_10 : List (BitVec 8) :=
  [0x9f#8, 0x01#8, 0x09#8, 0x6b#8, 0x8e#8, 0x7d#8, 0x40#8, 0x93#8, 0xed#8, 0xca#8, 0x2c#8, 0x8b#8, 0x88#8, 0xc1#8, 0x89#8, 0x1a#8, 0x08#8, 0x7d#8, 0x40#8, 0x93#8, 0x08#8, 0x01#8, 0x0e#8, 0xcb#8, 0x0e#8, 0x05#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x0c#8, 0x2a#8]

@[expose] def mainQSort3_blk_10 : FnMachBlock :=
  { startOff := 288,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 9#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 14#5) (.gpr 12#5) 0 31 },
      { inst := .addSubExt .W64 .ADD (.gpr 13#5) (.gpr 23#5) (.gpr 12#5) .SXTW 2 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 12#5) (.gpr 9#5) .GT },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 8#5) 0 31 },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 14#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 14#5) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

private def mainQSort3_blkBytes_11 : List (BitVec 8) :=
  [0xaf#8, 0x01#8, 0x40#8, 0xb9#8, 0xf0#8, 0x01#8, 0x18#8, 0x0b#8, 0xd0#8, 0x4a#8, 0x70#8, 0x38#8, 0x1f#8, 0x02#8, 0x20#8, 0x6b#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_11 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 15#5) (.gpr 24#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 16#5) (.RegOffset (.gpr 22#5) (.gpr 16#5) .UXTW 0) },
      { inst := .addSubExt .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 0#5) .UXTB 0 }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

private def mainQSort3_blkBytes_12 : List (BitVec 8) :=
  [0x48#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_12 : FnMachBlock :=
  { startOff := 340,
    insts := [
    ],
    term := some { inst := .bCond .HI 0x48#64 } }

private def mainQSort3_blkBytes_13 : List (BitVec 8) :=
  [0xce#8, 0x05#8, 0x00#8, 0xf1#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xad#8, 0x11#8, 0x00#8, 0x91#8, 0xe1#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_13 : FnMachBlock :=
  { startOff := 344,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 13#5) (.gpr 13#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffdc#64 } }

private def mainQSort3_blkBytes_14 : List (BitVec 8) :=
  [0x0a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_14 : FnMachBlock :=
  { startOff := 360,
    insts := [
    ],
    term := some { inst := .b 0x28#64 } }

private def mainQSort3_blkBytes_15 : List (BitVec 8) :=
  [0xec#8, 0x7a#8, 0x6a#8, 0xb8#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0xac#8, 0x01#8, 0x00#8, 0xb9#8, 0x0c#8, 0x05#8, 0x00#8, 0x11#8, 0xef#8, 0x7a#8, 0x2a#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0xec#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_15 : FnMachBlock :=
  { startOff := 364,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 23#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 15#5) (.RegOffset (.gpr 23#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffff9c#64 } }

private def mainQSort3_blkBytes_16 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x0c#8, 0x2a#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_16 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def mainQSort3_blkBytes_17 : List (BitVec 8) :=
  [0x9f#8, 0x01#8, 0x09#8, 0x6b#8, 0x88#8, 0xc1#8, 0x89#8, 0x1a#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8]

@[expose] def mainQSort3_blk_17 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 9#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 12#5) (.gpr 9#5) .GT },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := none }

private def mainQSort3_blkBytes_18 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xcc#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_18 : FnMachBlock :=
  { startOff := 412,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x98#64 } }

private def mainQSort3_blkBytes_19 : List (BitVec 8) :=
  [0x0c#8, 0x7d#8, 0x40#8, 0x93#8, 0x6b#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def mainQSort3_blk_19 : FnMachBlock :=
  { startOff := 420,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 12#5) (.gpr 8#5) 0 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 11#5) (.gpr 11#5) 0 31 }
    ],
    term := none }

private def mainQSort3_blkBytes_20 : List (BitVec 8) :=
  [0x2e#8, 0x7d#8, 0x40#8, 0x93#8, 0xed#8, 0xca#8, 0x29#8, 0x8b#8, 0xcf#8, 0x05#8, 0x00#8, 0x91#8]

@[expose] def mainQSort3_blk_20 : FnMachBlock :=
  { startOff := 428,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 14#5) (.gpr 9#5) 0 31 },
      { inst := .addSubExt .W64 .ADD (.gpr 13#5) (.gpr 23#5) (.gpr 9#5) .SXTW 2 },
      { inst := .addSubImm .W64 .ADD (.gpr 15#5) (.gpr 14#5) 1#12 false }
    ],
    term := none }

private def mainQSort3_blkBytes_21 : List (BitVec 8) :=
  [0xb0#8, 0x01#8, 0x40#8, 0xb9#8, 0x11#8, 0x02#8, 0x18#8, 0x0b#8, 0xd1#8, 0x4a#8, 0x71#8, 0x38#8, 0x3f#8, 0x02#8, 0x20#8, 0x6b#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_21 : FnMachBlock :=
  { startOff := 440,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 16#5) (.gpr 24#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 17#5) (.RegOffset (.gpr 22#5) (.gpr 17#5) .UXTW 0) },
      { inst := .addSubExt .W32 .SUBS (.xzr) (.gpr 17#5) (.gpr 0#5) .UXTB 0 }
    ],
    term := some { inst := .bCond .EQ 0x20#64 } }

private def mainQSort3_blkBytes_22 : List (BitVec 8) :=
  [0x03#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_22 : FnMachBlock :=
  { startOff := 460,
    insts := [
    ],
    term := some { inst := .bCond .CC 0x40#64 } }

private def mainQSort3_blkBytes_23 : List (BitVec 8) :=
  [0xef#8, 0x05#8, 0x00#8, 0xd1#8, 0xad#8, 0x11#8, 0x00#8, 0xd1#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0xff#8, 0x01#8, 0x0c#8, 0xeb#8, 0xcc#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_23 : FnMachBlock :=
  { startOff := 464,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 15#5) (.gpr 15#5) 1#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 13#5) (.gpr 13#5) 4#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 15#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffd8#64 } }

private def mainQSort3_blkBytes_24 : List (BitVec 8) :=
  [0x12#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_24 : FnMachBlock :=
  { startOff := 484,
    insts := [
    ],
    term := some { inst := .b 0x48#64 } }

private def mainQSort3_blkBytes_25 : List (BitVec 8) :=
  [0xef#8, 0x7a#8, 0x6b#8, 0xb8#8, 0x2e#8, 0x05#8, 0x00#8, 0x51#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xe9#8, 0x03#8, 0x0e#8, 0x2a#8, 0xaf#8, 0x01#8, 0x00#8, 0xb9#8, 0xf0#8, 0x7a#8, 0x2b#8, 0xb8#8, 0x6b#8, 0x05#8, 0x00#8, 0xd1#8, 0x4b#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_25 : FnMachBlock :=
  { startOff := 488,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.RegOffset (.gpr 23#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 14#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .str .W32 (.gpr 15#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .str .W32 (.gpr 16#5) (.RegOffset (.gpr 23#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffa8#64 } }

private def mainQSort3_blkBytes_26 : List (BitVec 8) :=
  [0x14#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_26 : FnMachBlock :=
  { startOff := 520,
    insts := [
    ],
    term := some { inst := .b 0x50#64 } }

private def mainQSort3_blkBytes_27 : List (BitVec 8) :=
  [0xee#8, 0x7a#8, 0x6c#8, 0xb8#8, 0xf0#8, 0x7a#8, 0x2c#8, 0xb8#8, 0x0c#8, 0x05#8, 0x00#8, 0x11#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0xae#8, 0x01#8, 0x00#8, 0xb9#8, 0x9f#8, 0x01#8, 0x09#8, 0x6b#8, 0xcd#8, 0xf7#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_27 : FnMachBlock :=
  { startOff := 524,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 23#5) (.gpr 12#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 16#5) (.RegOffset (.gpr 23#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xfffffffffffffef8#64 } }

private def mainQSort3_blkBytes_28 : List (BitVec 8) :=
  [0xbb#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainQSort3_blk_28 : FnMachBlock :=
  { startOff := 552,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffeec#64 } }

private def mainQSort3_blkBytes_29 : List (BitVec 8) :=
  [0xdf#8, 0x01#8, 0x0c#8, 0xeb#8, 0xc9#8, 0xb1#8, 0x8c#8, 0x9a#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8]

@[expose] def mainQSort3_blk_29 : FnMachBlock :=
  { startOff := 556,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 14#5) (.gpr 12#5) .LSL 0 },
      { inst := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 14#5) (.gpr 12#5) .LT },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := none }

private def mainQSort3_blkBytes_30 : List (BitVec 8) :=
  [0x7f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x4a#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_30 : FnMachBlock :=
  { startOff := 568,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x28#64 } }

private def mainQSort3_blkBytes_31 : List (BitVec 8) :=
  [0xfc#8, 0x63#8, 0x00#8, 0x91#8, 0x08#8, 0x07#8, 0x00#8, 0x11#8, 0x88#8, 0x5b#8, 0x35#8, 0xb8#8, 0x7f#8, 0x8a#8, 0x01#8, 0x71#8, 0x82#8, 0xf2#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_31 : FnMachBlock :=
  { startOff := 576,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 24#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 24#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 28#5) (.gpr 21#5) .UXTW 2) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 19#5) 98#12 false }
    ],
    term := some { inst := .bCond .CS 0xfffffffffffffe50#64 } }

private def mainQSort3_blkBytes_32 : List (BitVec 8) :=
  [0x95#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainQSort3_blk_32 : FnMachBlock :=
  { startOff := 596,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffe54#64 } }

private def mainQSort3_blkBytes_33 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x0e#8, 0x2a#8, 0x7f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x0b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_33 : FnMachBlock :=
  { startOff := 600,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffe0#64 } }

private def mainQSort3_blkBytes_34 : List (BitVec 8) :=
  [0x4c#8, 0x01#8, 0x1a#8, 0x4b#8, 0x0d#8, 0x01#8, 0x0a#8, 0x4b#8, 0x9f#8, 0x01#8, 0x0d#8, 0x6b#8, 0x8e#8, 0xb1#8, 0x8d#8, 0x1a#8, 0xdf#8, 0x05#8, 0x00#8, 0x71#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_34 : FnMachBlock :=
  { startOff := 612,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 10#5) (.gpr 26#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 13#5) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 13#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 14#5) (.gpr 12#5) (.gpr 13#5) .LT },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 14#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def mainQSort3_blkBytes_35 : List (BitVec 8) :=
  [0x0d#8, 0x01#8, 0x0e#8, 0x4b#8, 0xec#8, 0x0a#8, 0x1c#8, 0x8b#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0xed#8, 0xca#8, 0x2d#8, 0x8b#8]

@[expose] def mainQSort3_blk_35 : FnMachBlock :=
  { startOff := 636,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 13#5) (.gpr 8#5) (.gpr 14#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 23#5) (.gpr 28#5) .LSL 2 },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubExt .W64 .ADD (.gpr 13#5) (.gpr 23#5) (.gpr 13#5) .SXTW 2 }
    ],
    term := none }

private def mainQSort3_blkBytes_36 : List (BitVec 8) :=
  [0xaf#8, 0x01#8, 0x40#8, 0xb9#8, 0x90#8, 0x01#8, 0x40#8, 0xb9#8, 0xce#8, 0x05#8, 0x00#8, 0x51#8, 0xdf#8, 0x05#8, 0x00#8, 0x71#8, 0x8f#8, 0x45#8, 0x00#8, 0xb8#8, 0xb0#8, 0x45#8, 0x00#8, 0xb8#8, 0x48#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_36 : FnMachBlock :=
  { startOff := 652,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 15#5) (.PostIndex (.gpr 12#5) 0x4#64) },
      { inst := .str .W32 (.gpr 16#5) (.PostIndex (.gpr 13#5) 0x4#64) }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffe8#64 } }

private def mainQSort3_blkBytes_37 : List (BitVec 8) :=
  [0x2c#8, 0x03#8, 0x0b#8, 0x4b#8, 0x69#8, 0x01#8, 0x09#8, 0x4b#8, 0x9f#8, 0x01#8, 0x09#8, 0x6b#8, 0x8d#8, 0xb1#8, 0x89#8, 0x1a#8, 0xbf#8, 0x05#8, 0x00#8, 0x71#8, 0xab#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_37 : FnMachBlock :=
  { startOff := 680,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 25#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 9#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 12#5) (.gpr 9#5) .LT },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x34#64 } }

private def mainQSort3_blkBytes_38 : List (BitVec 8) :=
  [0x2c#8, 0x03#8, 0x0d#8, 0x4b#8, 0xee#8, 0x12#8, 0x00#8, 0x91#8, 0xeb#8, 0xca#8, 0x28#8, 0x8b#8, 0xcc#8, 0xc9#8, 0x2c#8, 0x8b#8, 0xad#8, 0x05#8, 0x00#8, 0x11#8]

@[expose] def mainQSort3_blk_38 : FnMachBlock :=
  { startOff := 704,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 25#5) (.gpr 13#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 14#5) (.gpr 23#5) 4#12 false },
      { inst := .addSubExt .W64 .ADD (.gpr 11#5) (.gpr 23#5) (.gpr 8#5) .SXTW 2 },
      { inst := .addSubExt .W64 .ADD (.gpr 12#5) (.gpr 14#5) (.gpr 12#5) .SXTW 2 },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false }
    ],
    term := none }

private def mainQSort3_blkBytes_39 : List (BitVec 8) :=
  [0x8e#8, 0x01#8, 0x40#8, 0xb9#8, 0x6f#8, 0x01#8, 0x40#8, 0xb9#8, 0xad#8, 0x05#8, 0x00#8, 0x51#8, 0xbf#8, 0x05#8, 0x00#8, 0x71#8, 0x6e#8, 0x45#8, 0x00#8, 0xb8#8, 0x8f#8, 0x45#8, 0x00#8, 0xb8#8, 0x48#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainQSort3_blk_39 : FnMachBlock :=
  { startOff := 724,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.PostIndex (.gpr 11#5) 0x4#64) },
      { inst := .str .W32 (.gpr 15#5) (.PostIndex (.gpr 12#5) 0x4#64) }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffe8#64 } }

private def mainQSort3_blkBytes_40 : List (BitVec 8) :=
  [0x4a#8, 0x03#8, 0x0a#8, 0x4b#8, 0xfc#8, 0x63#8, 0x00#8, 0x91#8, 0x4e#8, 0x01#8, 0x08#8, 0x0b#8, 0x28#8, 0x03#8, 0x09#8, 0x4b#8, 0xc9#8, 0x05#8, 0x00#8, 0x51#8, 0x0a#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x01#8, 0x1a#8, 0x4b#8, 0x2b#8, 0x03#8, 0x0a#8, 0x4b#8, 0x9f#8, 0x01#8, 0x0b#8, 0x6b#8, 0xaa#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_40 : FnMachBlock :=
  { startOff := 752,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 10#5) (.gpr 26#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 24#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 10#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 25#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 9#5) (.gpr 26#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 11#5) (.gpr 25#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x14#64 } }

private def mainQSort3_blkBytes_41 : List (BitVec 8) :=
  [0x2b#8, 0x01#8, 0x1a#8, 0x4b#8, 0xe9#8, 0x03#8, 0x1a#8, 0x2a#8, 0xcd#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_41 : FnMachBlock :=
  { startOff := 792,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 11#5) (.gpr 9#5) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 14#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

private def mainQSort3_blkBytes_42 : List (BitVec 8) :=
  [0x09#8, 0x05#8, 0x00#8, 0x11#8, 0xea#8, 0x03#8, 0x1a#8, 0x2a#8, 0xed#8, 0x03#8, 0x19#8, 0x2a#8, 0xd9#8, 0x05#8, 0x00#8, 0x51#8]

@[expose] def mainQSort3_blk_42 : FnMachBlock :=
  { startOff := 808,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 25#5) (.gpr 14#5) 1#12 false }
    ],
    term := none }

private def mainQSort3_blkBytes_43 : List (BitVec 8) :=
  [0x0c#8, 0x01#8, 0x0e#8, 0x4b#8, 0x0f#8, 0x07#8, 0x00#8, 0x11#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0xca#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_43 : FnMachBlock :=
  { startOff := 824,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 8#5) (.gpr 14#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 15#5) (.gpr 24#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x18#64 } }

private def mainQSort3_blkBytes_44 : List (BitVec 8) :=
  [0x0b#8, 0x01#8, 0x0e#8, 0x4b#8, 0xf0#8, 0x03#8, 0x0e#8, 0x2a#8, 0xec#8, 0x03#8, 0x0d#8, 0x2a#8, 0xed#8, 0x03#8, 0x18#8, 0x2a#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_44 : FnMachBlock :=
  { startOff := 840,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 11#5) (.gpr 8#5) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 24#5) .LSL 0 }
    ],
    term := some { inst := .b 0x1c#64 } }

private def mainQSort3_blkBytes_45 : List (BitVec 8) :=
  [0xf0#8, 0x03#8, 0x09#8, 0x2a#8, 0xec#8, 0x03#8, 0x08#8, 0x2a#8, 0xe8#8, 0x03#8, 0x0d#8, 0x2a#8, 0x0d#8, 0x07#8, 0x00#8, 0x11#8, 0xef#8, 0x03#8, 0x18#8, 0x2a#8, 0xe9#8, 0x03#8, 0x0e#8, 0x2a#8]

@[expose] def mainQSort3_blk_45 : FnMachBlock :=
  { startOff := 860,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 24#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 14#5) .LSL 0 }
    ],
    term := none }

private def mainQSort3_blkBytes_46 : List (BitVec 8) :=
  [0x2e#8, 0x03#8, 0x0a#8, 0x4b#8, 0xdf#8, 0x01#8, 0x0b#8, 0x6b#8, 0xaa#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def mainQSort3_blk_46 : FnMachBlock :=
  { startOff := 884,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 14#5) (.gpr 25#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 14#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x14#64 } }

private def mainQSort3_blkBytes_47 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x0a#8, 0x2a#8, 0xea#8, 0x03#8, 0x19#8, 0x2a#8, 0xee#8, 0x03#8, 0x18#8, 0x2a#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainQSort3_blk_47 : FnMachBlock :=
  { startOff := 896,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 24#5) .LSL 0 }
    ],
    term := some { inst := .b 0x1c#64 } }

private def mainQSort3_blkBytes_48 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x0a#8, 0x2a#8, 0xea#8, 0x03#8, 0x08#8, 0x2a#8, 0xe8#8, 0x03#8, 0x19#8, 0x2a#8, 0xee#8, 0x03#8, 0x0f#8, 0x2a#8, 0xef#8, 0x03#8, 0x18#8, 0x2a#8]

@[expose] def mainQSort3_blk_48 : FnMachBlock :=
  { startOff := 912,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 24#5) .LSL 0 }
    ],
    term := none }

private def mainQSort3_blkBytes_49 : List (BitVec 8) :=
  [0xf1#8, 0xe3#8, 0x0c#8, 0x91#8, 0x8f#8, 0x5b#8, 0x35#8, 0xb8#8, 0xfb#8, 0xe3#8, 0x0c#8, 0x91#8, 0x30#8, 0x5a#8, 0x35#8, 0xb8#8, 0xf0#8, 0xa3#8, 0x06#8, 0x91#8, 0xf4#8, 0xa3#8, 0x06#8, 0x91#8, 0x08#8, 0x5a#8, 0x35#8, 0xb8#8, 0x68#8, 0x06#8, 0x00#8, 0x11#8, 0x75#8, 0x0a#8, 0x00#8, 0x11#8, 0x2b#8, 0x5a#8, 0x33#8, 0xb8#8, 0x0a#8, 0x5a#8, 0x33#8, 0xb8#8, 0x8e#8, 0x5b#8, 0x33#8, 0xb8#8, 0x29#8, 0x5a#8, 0x28#8, 0xb8#8, 0x0c#8, 0x5a#8, 0x28#8, 0xb8#8, 0x8d#8, 0x5b#8, 0x28#8, 0xb8#8, 0x29#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainQSort3_blk_49 : FnMachBlock :=
  { startOff := 936,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 17#5) (.sp) 824#12 false },
      { inst := .str .W32 (.gpr 15#5) (.RegOffset (.gpr 28#5) (.gpr 21#5) .UXTW 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 824#12 false },
      { inst := .str .W32 (.gpr 16#5) (.RegOffset (.gpr 17#5) (.gpr 21#5) .UXTW 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 16#5) (.sp) 424#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.sp) 424#12 false },
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 16#5) (.gpr 21#5) .UXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 19#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 21#5) (.gpr 19#5) 2#12 false },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 17#5) (.gpr 19#5) .UXTW 2) },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 16#5) (.gpr 19#5) .UXTW 2) },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 28#5) (.gpr 19#5) .UXTW 2) },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 17#5) (.gpr 8#5) .UXTW 2) },
      { inst := .str .W32 (.gpr 12#5) (.RegOffset (.gpr 16#5) (.gpr 8#5) .UXTW 2) },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 28#5) (.gpr 8#5) .UXTW 2) }
    ],
    term := some { inst := .b 0xfffffffffffffca4#64 } }

private def mainQSort3_blkBytes_50 : List (BitVec 8) :=
  [0xff#8, 0x43#8, 0x13#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def mainQSort3_blk_50 : FnMachBlock :=
  { startOff := 1000,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1232#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def mainQSort3MachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bz__AssertH__fail" false, 1, 0), (.atom mainSimpleSortAtomId 0, 8, 0), (.atom mmed3AtomId 0, 3, 1)],
    blocks := (List.append (List.append [mainQSort3_blk_0, mainQSort3_blk_1, mainQSort3_blk_2, mainQSort3_blk_3, mainQSort3_blk_4, mainQSort3_blk_5, mainQSort3_blk_6, mainQSort3_blk_7, mainQSort3_blk_8, mainQSort3_blk_9, mainQSort3_blk_10, mainQSort3_blk_11] [mainQSort3_blk_12, mainQSort3_blk_13, mainQSort3_blk_14, mainQSort3_blk_15, mainQSort3_blk_16, mainQSort3_blk_17, mainQSort3_blk_18, mainQSort3_blk_19, mainQSort3_blk_20, mainQSort3_blk_21, mainQSort3_blk_22, mainQSort3_blk_23, mainQSort3_blk_24]) (List.append [mainQSort3_blk_25, mainQSort3_blk_26, mainQSort3_blk_27, mainQSort3_blk_28, mainQSort3_blk_29, mainQSort3_blk_30, mainQSort3_blk_31, mainQSort3_blk_32, mainQSort3_blk_33, mainQSort3_blk_34, mainQSort3_blk_35, mainQSort3_blk_36, mainQSort3_blk_37] [mainQSort3_blk_38, mainQSort3_blk_39, mainQSort3_blk_40, mainQSort3_blk_41, mainQSort3_blk_42, mainQSort3_blk_43, mainQSort3_blk_44, mainQSort3_blk_45, mainQSort3_blk_46, mainQSort3_blk_47, mainQSort3_blk_48, mainQSort3_blk_49, mainQSort3_blk_50])) }

@[expose] def mainQSort3_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 12#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := true },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 15#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false }
]

@[expose] def mainQSort3_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 14#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 12#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 14#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := true },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 16#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 12#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 12#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false }
]

@[expose] def mainQSort3_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 20#5, .entrySp (-904)), (.gpr 27#5, .entrySp (-504)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 10#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 25#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 13#5, .i64), (.gpr 23#5, .i64), (.gpr 8#5, .i64), (.gpr 26#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 26#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 9#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 9#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 14#5, .i64), (.gpr 24#5, .i64), (.gpr 11#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 24#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 15#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 24#5, .i64), (.gpr 14#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false }
]

@[expose] def mainQSort3_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 15#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.gpr 28#5, .entrySp (-1304)), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.slot 0, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-1328), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [], hasFlags := false }
]

@[expose] def mainQSort3Hints : FnHints :=
  { layout := {
      frameSize := 1328,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .pad 8 4, .alloca 0 12 1220, .slot 1 1232 8, .slot 2 1240 8, .slot 3 1248 8, .slot 4 1256 8, .slot 5 1264 8, .slot 6 1272 8, .slot 7 1280 8, .slot 8 1288 8, .slot 9 1296 8, .slot 10 1304 8, .slot 11 1312 8, .slot 12 1320 8] },
    blockIns := (List.append (List.append mainQSort3_blockIns_c0 mainQSort3_blockIns_c1) (List.append mainQSort3_blockIns_c2 mainQSort3_blockIns_c3)),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def mainQSort3_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const32 0x2#32) [],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure (.allocaAddr 0 4) [],  -- %13
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure .trunc64to32 [11],  -- %15
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 812) [],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 412) [],  -- %18
      .pure .trunc64to32 [13],  -- %19
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %20
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [8]  -- %21
    ],
    term := .jump 3 [0, 19, 11, 13] }

-- Block 1 (%0=slot0, %1=x23, %2=x22, %3=x26, %4=x25, %5=x24, %6=x21)
@[expose] def mainQSort3_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [14],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [16],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 16],  -- %25
      .pure .zext32to64 [13],  -- %26
      .pure .zext32to64 [9],  -- %27
      .pure .zext32to64 [7],  -- %28
      .pure .zext32to64 [5],  -- %29
      .call 1 [19, 15, 29, 3, 2, 1, 0, 4] 0,  -- call (void)
      .load .W32 false false 21,  -- %30
      .pure .zext32to64 [0]  -- %31
    ],
    term := .condBr (.bitOne64 0 31) 50 [] 2 [25, 31, 30, 29] }

-- Block 2 (%0=x21, %1=slot0, %2=x23, %3=x22)
@[expose] def mainQSort3_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [8],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .condBr (.flags .LE 4) 50 [] 3 [0, 10, 9, 8] }

-- Block 3 (%0=x19, %1=slot0, %2=x23, %3=x22)
@[expose] def mainQSort3_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x62#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure .zext32to64 [4],  -- %11
      .pure .zext32to64 [5]  -- %12
    ],
    term := .condBr (.flags .CC 2) 5 [1, 11, 10, 9, 12] 4 [0, 11, 10, 9, 12] }

-- Block 4 (%0=x21, %1=slot0, %2=x23, %3=x22, %4=x19)
@[expose] def mainQSort3_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x3e9#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 5 [6, 5, 4, 3, 2] }

-- Block 5 (%0=x21, %1=slot0, %2=x23, %3=x22, %4=x19)
@[expose] def mainQSort3_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 812) [],  -- %5
      .pure .trunc64to32 [5],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure (.shl64Imm 2) [0],  -- %8
      .pure .add64 [3, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 412) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure (.shl64Imm 2) [0],  -- %14
      .pure .add64 [3, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.allocaAddr 0 12) [],  -- %17
      .pure .trunc64to32 [17],  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure (.shl64Imm 2) [0],  -- %20
      .pure .add64 [3, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .sub32 [6, 12],  -- %23
      .pure (.const32 0x14#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1],  -- %26
      .pure .zext32to64 [16],  -- %27
      .pure .zext32to64 [11],  -- %28
      .pure .zext32to64 [6],  -- %29
      .pure .zext32to64 [7],  -- %30
      .pure .zext32to64 [20],  -- %31
      .pure .zext32to64 [15]  -- %32
    ],
    term := .condBr (.flags .LT 6) 1 [31, 30, 29, 5, 4, 3, 32] 6 [2, 31, 30, 29, 1, 0, 32, 28] }

-- Block 6 (%0=x24, %1=slot0, %2=x23, %3=x22, %4=x26, %5=x25, %6=x21, %7=x19)
@[expose] def mainQSort3_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0xf#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .GE 0) 1 [10, 9, 8, 7, 6, 11, 5] 7 [6, 7, 9, 11, 8, 5, 4, 10] }

-- Block 7 (%0=x25, %1=x26, %2=x23, %3=x24, %4=x22, %5=x21, %6=x19, %7=slot0)
@[expose] def mainQSort3_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure (.sbfm64 0 31) [9],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .pure .sext32to64 [0],  -- %13
      .pure (.shl64Imm 2) [0],  -- %14
      .pure .add64 [12, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.asr32Imm 1) [6],  -- %17
      .pure (.shl64Imm 2) [6],  -- %18
      .pure .add64 [16, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .trunc64to32 [17],  -- %21
      .pure .add32 [5, 0],  -- %22
      .pure .sext32to64 [5],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [22, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [4],  -- %27
      .pure .add64 [23, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure .trunc64to32 [26],  -- %30
      .pure .add32 [10, 0],  -- %31
      .pure .trunc64to32 [28],  -- %32
      .pure .add32 [6, 0],  -- %33
      .pure .zext32to64 [2],  -- %34
      .pure .add64 [30, 0],  -- %35
      .load .B8 false false 0,  -- %36
      .pure .zext32to64 [3],  -- %37
      .pure .add64 [33, 0],  -- %38
      .load .B8 false false 0,  -- %39
      .pure .zext32to64 [3],  -- %40
      .pure .zext32to64 [11],  -- %41
      .pure .zext32to64 [2],  -- %42
      .call 2 [2, 1, 0] 1,  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .trunc64to32 [44],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [46],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [50],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [52],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure .sub32 [0, 3],  -- %56
      .pure .subFlags32 [1, 4],  -- %57
      .pure .zext32to64 [8],  -- %58
      .pure .zext32to64 [3],  -- %59
      .pure .zext32to64 [7],  -- %60
      .pure .zext32to64 [14],  -- %61
      .pure .zext32to64 [6],  -- %62
      .pure .zext32to64 [10],  -- %63
      .pure .zext32to64 [17],  -- %64
      .pure .zext32to64 [15]  -- %65
    ],
    term := .condBr (.flags .LE 8) 9 [7, 6, 5, 63, 62, 61, 22, 4, 64, 60, 59, 65, 54, 58] 8 [3, 2, 1, 0, 64, 62, 60, 59, 63, 65, 54, 61, 22, 58] }

-- Block 8 (%0=x12, %1=x9, %2=x11, %3=x10, %4=x26, %5=x24, %6=x21, %7=x19, %8=x23, %9=x25, %10=x28, %11=x22, %12=x0, %13=slot0)
@[expose] def mainQSort3_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .jump 18 [0, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 9 (%0=x10, %1=x12, %2=x9, %3=x23, %4=x24, %5=x22, %6=x0, %7=x11, %8=x26, %9=x21, %10=x19, %11=x25, %12=x28, %13=slot0)
@[expose] def mainQSort3_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [13]  -- %14
    ],
    term := .jump 10 [13, 12, 11, 10, 9, 8, 0, 7, 6, 5, 4, 3, 2, 1] }

-- Block 10 (%0=x12, %1=x9, %2=x23, %3=x24, %4=x22, %5=x0, %6=x10, %7=x11, %8=x26, %9=x21, %10=x19, %11=x25, %12=x28, %13=slot0)
@[expose] def mainQSort3_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure (.sbfm64 0 31) [17],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .sext32to64 [0],  -- %20
      .pure (.shl64Imm 2) [0],  -- %21
      .pure .add64 [19, 0],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure (.csel32 .GT) [1, 0, 7],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure (.sbfm64 0 31) [0],  -- %27
      .pure .sub64 [0, 9],  -- %28
      .pure (.const64 0x1#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [31],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure .zext32to64 [0]  -- %34
    ],
    term := .jump 11 [12, 31, 30, 29, 32, 28, 33, 0, 4, 27, 26, 25, 24, 34, 23, 22, 21] }

-- Block 11 (%0=x13, %1=x24, %2=x22, %3=x0, %4=x23, %5=x10, %6=x9, %7=x8, %8=x14, %9=x11, %10=x26, %11=x21, %12=x19, %13=x12, %14=x25, %15=x28, %16=slot0)
@[expose] def mainQSort3_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 16,  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .add32 [1, 0],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure .add64 [18, 0],  -- %21
      .load .B8 false false 0,  -- %22
      .pure .trunc64to32 [19],  -- %23
      .pure .zext8to32 [0],  -- %24
      .pure .sub32 [2, 0],  -- %25
      .pure .subFlags32 [3, 1],  -- %26
      .pure .zext32to64 [9]  -- %27
    ],
    term := .condBr (.flags .EQ 1) 15 [23, 22, 21, 20, 27, 0, 26, 25, 24, 18, 17, 16, 15, 13, 12, 11] 12 [20, 21, 19, 27, 18, 22, 26, 25, 24, 17, 16, 15, 23, 14, 13, 12, 11, 1] }

-- Block 12 (%0=x8, %1=x9, %2=x14, %3=x13, %4=x11, %5=x10, %6=x24, %7=x22, %8=x0, %9=x26, %10=x21, %11=x19, %12=x23, %13=x12, %14=x25, %15=x28, %16=slot0, %17=flags)
@[expose] def mainQSort3_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .flags],
    ops := [
    ],
    term := .condBr (.flags .HI 0) 18 [17, 16, 13, 12, 8, 11, 7, 6, 5, 3, 2, 10, 9, 1] 13 [15, 17, 14, 11, 10, 9, 5, 12, 16, 4, 13, 8, 7, 6, 3, 2, 1] }

-- Block 13 (%0=x14, %1=x8, %2=x13, %3=x24, %4=x22, %5=x0, %6=x23, %7=x10, %8=x9, %9=x12, %10=x11, %11=x26, %12=x21, %13=x19, %14=x25, %15=x28, %16=slot0)
@[expose] def mainQSort3_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %17
      .pure .sub64 [17, 0],  -- %18
      .pure .subFlags64 [18, 1],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure (.const64 0x4#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .pure .zext32to64 [2]  -- %25
    ],
    term := .condBr (.flags .NE 6) 11 [1, 22, 21, 20, 19, 18, 17, 0, 7, 15, 14, 13, 12, 16, 11, 10, 9] 14 [16, 17, 15, 18, 14, 22, 13, 12, 19, 11, 10, 21, 20, 9] }

-- Block 14 (%0=x12, %1=x9, %2=x11, %3=x10, %4=x26, %5=x24, %6=x21, %7=x19, %8=x23, %9=x25, %10=x28, %11=x22, %12=x0, %13=slot0)
@[expose] def mainQSort3_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 17 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 15 (%0=x23, %1=x10, %2=x9, %3=x8, %4=x13, %5=x15, %6=x24, %7=x22, %8=x0, %9=x11, %10=x26, %11=x21, %12=x19, %13=x25, %14=x28, %15=slot0)
@[expose] def mainQSort3_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [14],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .store .W32 18 4,  -- effect
      .pure .trunc64to32 [19],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure (.shl64Imm 2) [24],  -- %26
      .pure .add64 [26, 0],  -- %27
      .pure .trunc64to32 [22],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %29
      .pure .add64 [28, 0],  -- %30
      .pure .zext32to64 [5],  -- %31
      .pure .zext32to64 [6]  -- %32
    ],
    term := .condBr (.flags .GT 10) 10 [1, 30, 32, 26, 25, 24, 2, 23, 22, 21, 20, 19, 18, 17] 16 [0, 30, 23, 2, 22, 26, 21, 20, 32, 19, 18, 25, 24, 17] }

-- Block 16 (%0=x12, %1=x9, %2=x11, %3=x10, %4=x26, %5=x24, %6=x21, %7=x19, %8=x23, %9=x25, %10=x28, %11=x22, %12=x0, %13=slot0)
@[expose] def mainQSort3_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .jump 18 [0, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 17 (%0=x12, %1=x9, %2=x11, %3=x10, %4=x26, %5=x24, %6=x21, %7=x19, %8=x23, %9=x25, %10=x28, %11=x22, %12=x0, %13=slot0)
@[expose] def mainQSort3_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure .trunc64to32 [17],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.csel32 .GT) [1, 0, 2],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure .zext32to64 [0]  -- %23
    ],
    term := .jump 18 [0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

-- Block 18 (%0=x8, %1=x9, %2=x11, %3=x10, %4=x26, %5=x24, %6=x21, %7=x19, %8=x23, %9=x25, %10=x28, %11=x22, %12=x0, %13=slot0)
@[expose] def mainQSort3_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1]  -- %17
    ],
    term := .condBr (.flags .GT 0) 30 [15, 14, 13, 17, 12, 11, 10, 8, 16, 9, 7, 4, 6] 19 [17, 15, 16, 9, 12, 6, 5, 14, 11, 10, 13, 8, 7, 4] }

-- Block 19 (%0=x8, %1=x11, %2=x9, %3=x23, %4=x24, %5=x22, %6=x0, %7=x10, %8=x21, %9=x19, %10=x26, %11=x25, %12=x28, %13=slot0)
@[expose] def mainQSort3_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [13],  -- %14
      .pure (.sbfm64 0 31) [13]  -- %15
    ],
    term := .jump 20 [13, 12, 11, 10, 9, 0, 15, 1, 8, 7, 6, 5, 4, 3, 2] }

-- Block 20 (%0=x9, %1=x23, %2=x24, %3=x22, %4=x0, %5=x11, %6=x8, %7=x12, %8=x10, %9=x21, %10=x19, %11=x26, %12=x25, %13=x28, %14=slot0)
@[expose] def mainQSort3_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [14],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure .sext32to64 [0],  -- %17
      .pure (.shl64Imm 2) [0],  -- %18
      .pure .add64 [17, 0],  -- %19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .add64 [5, 0]  -- %21
    ],
    term := .jump 21 [2, 19, 18, 17, 20, 16, 21, 15, 14, 0, 13, 12, 11, 10, 6, 9, 8, 7] }

-- Block 21 (%0=x13, %1=x24, %2=x22, %3=x0, %4=x23, %5=x11, %6=x9, %7=x8, %8=x12, %9=x15, %10=x10, %11=x21, %12=x19, %13=x26, %14=x14, %15=x25, %16=x28, %17=slot0)
@[expose] def mainQSort3_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 17,  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure .zext32to64 [0],  -- %21
      .pure .add64 [19, 0],  -- %22
      .load .B8 false false 0,  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure .zext8to32 [0],  -- %25
      .pure .sub32 [2, 0],  -- %26
      .pure .subFlags32 [3, 1],  -- %27
      .pure .zext32to64 [9],  -- %28
      .pure .zext32to64 [10]  -- %29
    ],
    term := .condBr (.flags .EQ 2) 25 [25, 24, 23, 22, 29, 1, 28, 27, 26, 19, 18, 17, 16, 21, 14, 13, 12] 22 [25, 21, 0, 22, 23, 29, 20, 19, 28, 27, 26, 24, 15, 16, 18, 17, 14, 13, 12, 2] }

-- Block 22 (%0=x23, %1=x12, %2=x16, %3=x8, %4=x9, %5=x13, %6=x15, %7=x10, %8=x24, %9=x22, %10=x0, %11=x11, %12=x14, %13=x26, %14=x21, %15=x19, %16=x25, %17=x28, %18=slot0, %19=flags)
@[expose] def mainQSort3_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .flags],
    ops := [
    ],
    term := .condBr (.flags .CC 0) 27 [19, 18, 17, 16, 15, 14, 12, 11, 10, 9, 8, 6, 5, 4, 3, 2, 1] 23 [13, 14, 15, 18, 11, 10, 9, 19, 8, 16, 7, 12, 6, 5, 4, 3, 2, 1] }

-- Block 23 (%0=x15, %1=x13, %2=x9, %3=x12, %4=x24, %5=x22, %6=x0, %7=x23, %8=x11, %9=x8, %10=x14, %11=x10, %12=x26, %13=x21, %14=x19, %15=x25, %16=x28, %17=slot0)
@[expose] def mainQSort3_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %18
      .pure .sub64 [18, 0],  -- %19
      .pure (.const64 0x4#64) [],  -- %20
      .pure .sub64 [19, 0],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .sub64 [5, 21],  -- %25
      .pure .subFlags64 [6, 22],  -- %26
      .pure .zext32to64 [2]  -- %27
    ],
    term := .condBr (.flags .GT 1) 21 [6, 23, 22, 21, 20, 19, 0, 18, 24, 8, 16, 14, 13, 15, 17, 12, 11, 10] 24 [17, 24, 19, 16, 15, 18, 23, 14, 13, 12, 20, 11, 10, 22] }

-- Block 24 (%0=x14, %1=x12, %2=x11, %3=x10, %4=x26, %5=x8, %6=x24, %7=x21, %8=x19, %9=x25, %10=x23, %11=x28, %12=slot0, %13=x22)
@[expose] def mainQSort3_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 29 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 25 (%0=x23, %1=x11, %2=x9, %3=x8, %4=x13, %5=x16, %6=x24, %7=x22, %8=x0, %9=x10, %10=x21, %11=x19, %12=x26, %13=x12, %14=x25, %15=x28, %16=slot0)
@[expose] def mainQSort3_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [15],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .trunc64to32 [19],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .or32 [0, 5],  -- %28
      .store .W32 24 9,  -- effect
      .pure (.shl64Imm 2) [27],  -- %29
      .pure .add64 [29, 0],  -- %30
      .pure .trunc64to32 [25],  -- %31
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %32
      .pure .sub64 [31, 0],  -- %33
      .pure .zext32to64 [5],  -- %34
      .pure .zext32to64 [12]  -- %35
    ],
    term := .condBr (.flags .LT 9) 20 [1, 35, 29, 28, 27, 2, 32, 22, 26, 25, 24, 23, 21, 20, 19] 26 [0, 2, 26, 29, 25, 24, 23, 32, 21, 35, 20, 19, 28] }

-- Block 26 (%0=x14, %1=x11, %2=x10, %3=x24, %4=x21, %5=x19, %6=x26, %7=x8, %8=x25, %9=x23, %10=x28, %11=slot0, %12=x22)
@[expose] def mainQSort3_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 33 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 27 (%0=x23, %1=x12, %2=x16, %3=x8, %4=x9, %5=x13, %6=x10, %7=x24, %8=x22, %9=x0, %10=x11, %11=x26, %12=x21, %13=x19, %14=x25, %15=x28, %16=slot0)
@[expose] def mainQSort3_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [15],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.shl64Imm 2) [18],  -- %20
      .pure .add64 [20, 0],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [19],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .trunc64to32 [21],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .store .W32 23 9,  -- effect
      .pure .sub32 [3, 0],  -- %29
      .pure .subFlags32 [4, 1],  -- %30
      .pure .zext32to64 [5],  -- %31
      .pure .zext32to64 [3],  -- %32
      .pure .zext32to64 [7],  -- %33
      .pure .zext32to64 [5]  -- %34
    ],
    term := .condBr (.flags .LE 4) 9 [28, 3, 2, 34, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18] 28 [1, 0, 24, 28, 23, 27, 22, 21, 34, 20, 19, 26, 25, 18] }

-- Block 28 (%0=x12, %1=x9, %2=x11, %3=x10, %4=x26, %5=x24, %6=x21, %7=x19, %8=x23, %9=x25, %10=x28, %11=x22, %12=x0, %13=slot0)
@[expose] def mainQSort3_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 8 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 29 (%0=x14, %1=x12, %2=x11, %3=x10, %4=x26, %5=x8, %6=x24, %7=x21, %8=x19, %9=x25, %10=x23, %11=x28, %12=slot0, %13=x22)
@[expose] def mainQSort3_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [13, 12],  -- %14
      .pure .subFlags64 [14, 13],  -- %15
      .pure (.csel64 .LT) [15, 14, 0],  -- %16
      .pure .trunc64to32 [0],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .zext32to64 [0]  -- %20
    ],
    term := .jump 30 [18, 17, 16, 15, 14, 13, 12, 11, 0, 10, 9, 8, 7] }

-- Block 30 (%0=x11, %1=x10, %2=x26, %3=x8, %4=x24, %5=x21, %6=x19, %7=x25, %8=x9, %9=x23, %10=x28, %11=slot0, %12=x22)
@[expose] def mainQSort3_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .GE 0) 34 [15, 14, 13, 9, 16, 8, 7, 6, 12, 11, 10, 5, 4] 31 [12, 11, 10, 5, 7, 4] }

-- Block 31 (%0=x24, %1=x21, %2=x19, %3=slot0, %4=x23, %5=x22)
@[expose] def mainQSort3_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure (.allocaAddr 0 12) [],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .zext32to64 [0],  -- %11
      .pure (.shl64Imm 2) [0],  -- %12
      .pure .add64 [3, 0],  -- %13
      .store .W32 0 5,  -- effect
      .pure .trunc64to32 [11],  -- %14
      .pure (.const32 0x62#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1]  -- %17
    ],
    term := .condBr (.flags .CS 0) 4 [16, 14, 13, 12, 15] 32 [16, 14, 13, 12, 15] }

-- Block 32 (%0=x21, %1=slot0, %2=x23, %3=x22, %4=x19)
@[expose] def mainQSort3_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 5 [4, 3, 2, 1, 0] }

-- Block 33 (%0=x14, %1=x11, %2=x10, %3=x24, %4=x21, %5=x19, %6=x26, %7=x8, %8=x25, %9=x23, %10=x28, %11=slot0, %12=x22)
@[expose] def mainQSort3_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure .zext32to64 [4]  -- %20
    ],
    term := .condBr (.flags .LT 1) 31 [17, 16, 15, 9, 11, 8] 34 [18, 14, 13, 12, 19, 0, 11, 10, 17, 16, 15, 9, 8] }

-- Block 34 (%0=x10, %1=x26, %2=x8, %3=x25, %4=x11, %5=x9, %6=x23, %7=x28, %8=x24, %9=x21, %10=x19, %11=slot0, %12=x22)
@[expose] def mainQSort3_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure (.csel32 .LT) [5, 2, 0],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure .zext32to64 [3]  -- %25
    ],
    term := .condBr (.flags .LT 1) 37 [22, 21, 20, 24, 25, 23, 19, 17, 16, 15, 14, 13] 35 [23, 0, 19, 18, 22, 21, 20, 24, 25, 17, 16, 15, 14, 13] }

-- Block 35 (%0=x8, %1=x14, %2=x23, %3=x28, %4=x25, %5=x11, %6=x9, %7=x26, %8=x10, %9=x24, %10=x21, %11=x19, %12=slot0, %13=x22)
@[expose] def mainQSort3_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure (.shl64Imm 2) [13],  -- %17
      .pure .add64 [15, 0],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .sext32to64 [5],  -- %22
      .pure (.shl64Imm 2) [0],  -- %23
      .pure .add64 [21, 0],  -- %24
      .pure .zext32to64 [3]  -- %25
    ],
    term := .jump 36 [1, 7, 0, 21, 20, 19, 18, 17, 25, 23, 16, 15, 14, 13, 12] }

-- Block 36 (%0=x13, %1=x12, %2=x14, %3=x25, %4=x11, %5=x9, %6=x26, %7=x10, %8=x8, %9=x23, %10=x24, %11=x21, %12=x19, %13=slot0, %14=x22)
@[expose] def mainQSort3_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 14,  -- %15
      .load .W32 false false 14,  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .pure (.const64 0x4#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .store .W32 23 9,  -- effect
      .pure (.const64 0x4#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .store .W32 26 10,  -- effect
      .pure .zext32to64 [7]  -- %27
    ],
    term := .condBr (.flags .HI 5) 36 [1, 3, 0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] 37 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] }

-- Block 37 (%0=x25, %1=x11, %2=x9, %3=x26, %4=x10, %5=x8, %6=x23, %7=x24, %8=x21, %9=x19, %10=slot0, %11=x22)
@[expose] def mainQSort3_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1],  -- %19
      .pure (.csel32 .LT) [5, 2, 0],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure .zext32to64 [6],  -- %24
      .pure .zext32to64 [4],  -- %25
      .pure .zext32to64 [8]  -- %26
    ],
    term := .condBr (.flags .LT 3) 40 [23, 22, 21, 26, 2, 19, 18, 17, 16, 20, 15] 38 [26, 1, 20, 21, 23, 22, 0, 19, 18, 17, 16, 15] }

-- Block 38 (%0=x25, %1=x13, %2=x23, %3=x8, %4=x26, %5=x10, %6=x9, %7=x24, %8=x21, %9=x19, %10=slot0, %11=x22)
@[expose] def mainQSort3_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure (.const64 0x4#64) [],  -- %15
      .pure .add64 [13, 0],  -- %16
      .pure .trunc64to32 [13],  -- %17
      .pure .sext32to64 [0],  -- %18
      .pure (.shl64Imm 2) [0],  -- %19
      .pure .add64 [17, 0],  -- %20
      .pure .sext32to64 [6],  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [6, 0],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 39 [4, 7, 0, 23, 22, 24, 27, 21, 20, 19, 18, 17, 25, 16] }

-- Block 39 (%0=x12, %1=x11, %2=x13, %3=x26, %4=x10, %5=x8, %6=x25, %7=x9, %8=x24, %9=x21, %10=x19, %11=slot0, %12=x23, %13=x22)
@[expose] def mainQSort3_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 13,  -- %14
      .load .W32 false false 13,  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .subFlags32 [2, 1],  -- %21
      .pure (.const64 0x4#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .store .W32 22 9,  -- effect
      .pure (.const64 0x4#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .store .W32 25 10,  -- effect
      .pure .zext32to64 [7]  -- %26
    ],
    term := .condBr (.flags .HI 5) 39 [1, 3, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] 40 [23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] }

-- Block 40 (%0=x26, %1=x10, %2=x8, %3=x25, %4=x9, %5=x24, %6=x21, %7=x19, %8=slot0, %9=x23, %10=x22)
@[expose] def mainQSort3_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .sub32 [4, 0],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [3, 0],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .pure .sub32 [3, 0],  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure .sub32 [0, 3],  -- %26
      .pure .sub32 [2, 0],  -- %27
      .pure .subFlags32 [3, 1],  -- %28
      .pure .zext32to64 [10],  -- %29
      .pure .zext32to64 [14],  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [11],  -- %32
      .pure .zext32to64 [17],  -- %33
      .pure .zext32to64 [15],  -- %34
      .pure .zext32to64 [12]  -- %35
    ],
    term := .condBr (.flags .GE 7) 42 [6, 35, 32, 5, 30, 4, 29, 28, 27, 26, 25] 41 [3, 35, 2, 1, 30, 32, 0, 29, 28, 27, 26, 25] }

-- Block 41 (%0=x9, %1=x26, %2=x14, %3=x8, %4=x24, %5=x25, %6=x10, %7=x21, %8=x19, %9=slot0, %10=x23, %11=x22)
@[expose] def mainQSort3_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .zext32to64 [6],  -- %21
      .pure .zext32to64 [4],  -- %22
      .pure .zext32to64 [2]  -- %23
    ],
    term := .jump 43 [20, 21, 19, 2, 1, 0, 18, 17, 16, 15, 14, 13, 12] }

-- Block 42 (%0=x8, %1=x26, %2=x25, %3=x14, %4=x24, %5=x11, %6=x21, %7=x19, %8=slot0, %9=x23, %10=x22)
@[expose] def mainQSort3_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .zext32to64 [9],  -- %23
      .pure .zext32to64 [4],  -- %24
      .pure .zext32to64 [2],  -- %25
      .pure .zext32to64 [9]  -- %26
    ],
    term := .jump 43 [26, 23, 22, 21, 3, 2, 1, 0, 20, 19, 18, 17, 16] }

-- Block 43 (%0=x8, %1=x14, %2=x24, %3=x11, %4=x9, %5=x13, %6=x25, %7=x10, %8=x21, %9=x19, %10=slot0, %11=x23, %12=x22)
@[expose] def mainQSort3_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .sub32 [0, 4],  -- %20
      .pure .subFlags32 [1, 5],  -- %21
      .pure .zext32to64 [3]  -- %22
    ],
    term := .condBr (.flags .GE 1) 45 [18, 22, 17, 20, 21, 16, 15, 19, 14, 13, 12, 11, 10] 44 [22, 21, 17, 20, 16, 15, 0, 14, 13, 18, 12, 11, 10] }

-- Block 44 (%0=x8, %1=x14, %2=x13, %3=x24, %4=x25, %5=x10, %6=x15, %7=x21, %8=x19, %9=x9, %10=slot0, %11=x23, %12=x22)
@[expose] def mainQSort3_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [19],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .zext32to64 [9],  -- %25
      .pure .zext32to64 [7],  -- %26
      .pure .zext32to64 [5],  -- %27
      .pure .zext32to64 [3]  -- %28
    ],
    term := .jump 46 [24, 23, 3, 2, 28, 22, 25, 21, 20, 19, 1, 0, 18, 17, 16] }

-- Block 45 (%0=x9, %1=x8, %2=x13, %3=x24, %4=x14, %5=x25, %6=x10, %7=x11, %8=x21, %9=x19, %10=slot0, %11=x23, %12=x22)
@[expose] def mainQSort3_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [22],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [24],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure .zext32to64 [15],  -- %31
      .pure .zext32to64 [10],  -- %32
      .pure .zext32to64 [5],  -- %33
      .pure .zext32to64 [3],  -- %34
      .pure .zext32to64 [16],  -- %35
      .pure .zext32to64 [11]  -- %36
    ],
    term := .jump 46 [31, 30, 29, 5, 4, 3, 33, 28, 27, 2, 1, 0, 26, 25, 24] }

-- Block 46 (%0=x25, %1=x10, %2=x11, %3=x16, %4=x8, %5=x15, %6=x24, %7=x21, %8=x19, %9=x9, %10=x12, %11=x13, %12=slot0, %13=x23, %14=x22)
@[expose] def mainQSort3_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .subFlags32 [2, 1]  -- %20
    ],
    term := .condBr (.flags .GE 0) 48 [17, 19, 16, 20, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 47 [19, 20, 14, 13, 15, 17, 16, 12, 11, 10, 9, 8, 7, 6] }

-- Block 47 (%0=x10, %1=x25, %2=x24, %3=x21, %4=x15, %5=x16, %6=x8, %7=x19, %8=x9, %9=x12, %10=x13, %11=slot0, %12=x23, %13=x22)
@[expose] def mainQSort3_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure .zext32to64 [6],  -- %23
      .pure .zext32to64 [4],  -- %24
      .pure .zext32to64 [2]  -- %25
    ],
    term := .jump 49 [22, 21, 20, 19, 18, 2, 1, 0, 17, 16, 15, 14, 13, 12] }

-- Block 48 (%0=x16, %1=x10, %2=x8, %3=x25, %4=x15, %5=x24, %6=x21, %7=x19, %8=x9, %9=x12, %10=x13, %11=slot0, %12=x23, %13=x22)
@[expose] def mainQSort3_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [22],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [24],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure .zext32to64 [0],  -- %32
      .pure .zext32to64 [13],  -- %33
      .pure .zext32to64 [8],  -- %34
      .pure .zext32to64 [18],  -- %35
      .pure .zext32to64 [13],  -- %36
      .pure .zext32to64 [8]  -- %37
    ],
    term := .jump 49 [31, 5, 4, 3, 30, 2, 1, 0, 29, 28, 27, 26, 25, 24] }

-- Block 49 (%0=x21, %1=x15, %2=x16, %3=x8, %4=x19, %5=x11, %6=x10, %7=x14, %8=x9, %9=x12, %10=x13, %11=slot0, %12=x23, %13=x22)
@[expose] def mainQSort3_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure (.shl64Imm 2) [0],  -- %17
      .pure .add64 [3, 0],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 812) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .zext32to64 [0],  -- %22
      .pure (.shl64Imm 2) [0],  -- %23
      .pure .add64 [3, 0],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 412) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure (.shl64Imm 2) [0],  -- %29
      .pure .add64 [3, 0],  -- %30
      .pure .trunc64to32 [27],  -- %31
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [27],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .add32 [1, 0],  -- %34
      .pure .trunc64to32 [30],  -- %35
      .pure (.const32 0x2#32) [],  -- %36
      .pure .add32 [1, 0],  -- %37
      .pure (.allocaAddr 0 812) [],  -- %38
      .pure .trunc64to32 [34],  -- %39
      .pure .zext32to64 [0],  -- %40
      .pure (.shl64Imm 2) [0],  -- %41
      .pure .add64 [3, 0],  -- %42
      .pure .trunc64to32 [37],  -- %43
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 412) [],  -- %44
      .pure .trunc64to32 [40],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure (.shl64Imm 2) [0],  -- %47
      .pure .add64 [3, 0],  -- %48
      .pure .trunc64to32 [42],  -- %49
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %50
      .pure .trunc64to32 [46],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure (.shl64Imm 2) [0],  -- %53
      .pure .add64 [3, 0],  -- %54
      .pure .trunc64to32 [47],  -- %55
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 812) [],  -- %56
      .pure .zext32to64 [22],  -- %57
      .pure (.shl64Imm 2) [0],  -- %58
      .pure .add64 [2, 0],  -- %59
      .pure .trunc64to32 [51],  -- %60
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 412) [],  -- %61
      .pure .zext32to64 [27],  -- %62
      .pure (.shl64Imm 2) [0],  -- %63
      .pure .add64 [2, 0],  -- %64
      .pure .trunc64to32 [55],  -- %65
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %66
      .pure .zext32to64 [32],  -- %67
      .pure (.shl64Imm 2) [0],  -- %68
      .pure .add64 [2, 0],  -- %69
      .pure .trunc64to32 [59],  -- %70
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [33]  -- %71
    ],
    term := .jump 2 [0, 60, 59, 58] }

-- Block 50 (no params)
@[expose] def mainQSort3_ir_50 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def mainQSort3IR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [1220],
    blocks := (List.append (List.append [mainQSort3_ir_0, mainQSort3_ir_1, mainQSort3_ir_2, mainQSort3_ir_3, mainQSort3_ir_4, mainQSort3_ir_5, mainQSort3_ir_6, mainQSort3_ir_7, mainQSort3_ir_8, mainQSort3_ir_9, mainQSort3_ir_10, mainQSort3_ir_11] [mainQSort3_ir_12, mainQSort3_ir_13, mainQSort3_ir_14, mainQSort3_ir_15, mainQSort3_ir_16, mainQSort3_ir_17, mainQSort3_ir_18, mainQSort3_ir_19, mainQSort3_ir_20, mainQSort3_ir_21, mainQSort3_ir_22, mainQSort3_ir_23, mainQSort3_ir_24]) (List.append [mainQSort3_ir_25, mainQSort3_ir_26, mainQSort3_ir_27, mainQSort3_ir_28, mainQSort3_ir_29, mainQSort3_ir_30, mainQSort3_ir_31, mainQSort3_ir_32, mainQSort3_ir_33, mainQSort3_ir_34, mainQSort3_ir_35, mainQSort3_ir_36, mainQSort3_ir_37] [mainQSort3_ir_38, mainQSort3_ir_39, mainQSort3_ir_40, mainQSort3_ir_41, mainQSort3_ir_42, mainQSort3_ir_43, mainQSort3_ir_44, mainQSort3_ir_45, mainQSort3_ir_46, mainQSort3_ir_47, mainQSort3_ir_48, mainQSort3_ir_49, mainQSort3_ir_50])) }

private def mainQSort3BlockOffs : List Nat := (List.append (List.append [0, 88, 136, 148, 160, 168, 192, 200, 276, 284, 288, 320] [340, 344, 360, 364, 392, 400, 412, 420, 428, 440, 460, 464, 484]) (List.append [488, 520, 524, 552, 556, 568, 576, 596, 600, 612, 636, 652, 680] [704, 724, 752, 792, 808, 824, 840, 860, 884, 896, 912, 936, 1000]))

private def mainQSort3Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], mainQSort3_blkBytes_0), ([], mainQSort3_blkBytes_1), ([], mainQSort3_blkBytes_2), ([], mainQSort3_blkBytes_3), ([], mainQSort3_blkBytes_4), ([], mainQSort3_blkBytes_5), ([], mainQSort3_blkBytes_6), ([], mainQSort3_blkBytes_7), ([], mainQSort3_blkBytes_8), ([], mainQSort3_blkBytes_9), ([], mainQSort3_blkBytes_10), ([], mainQSort3_blkBytes_11)] [([], mainQSort3_blkBytes_12), ([], mainQSort3_blkBytes_13), ([], mainQSort3_blkBytes_14), ([], mainQSort3_blkBytes_15), ([], mainQSort3_blkBytes_16), ([], mainQSort3_blkBytes_17), ([], mainQSort3_blkBytes_18), ([], mainQSort3_blkBytes_19), ([], mainQSort3_blkBytes_20), ([], mainQSort3_blkBytes_21), ([], mainQSort3_blkBytes_22), ([], mainQSort3_blkBytes_23), ([], mainQSort3_blkBytes_24)]) (List.append [([], mainQSort3_blkBytes_25), ([], mainQSort3_blkBytes_26), ([], mainQSort3_blkBytes_27), ([], mainQSort3_blkBytes_28), ([], mainQSort3_blkBytes_29), ([], mainQSort3_blkBytes_30), ([], mainQSort3_blkBytes_31), ([], mainQSort3_blkBytes_32), ([], mainQSort3_blkBytes_33), ([], mainQSort3_blkBytes_34), ([], mainQSort3_blkBytes_35), ([], mainQSort3_blkBytes_36), ([], mainQSort3_blkBytes_37)] [([], mainQSort3_blkBytes_38), ([], mainQSort3_blkBytes_39), ([], mainQSort3_blkBytes_40), ([], mainQSort3_blkBytes_41), ([], mainQSort3_blkBytes_42), ([], mainQSort3_blkBytes_43), ([], mainQSort3_blkBytes_44), ([], mainQSort3_blkBytes_45), ([], mainQSort3_blkBytes_46), ([], mainQSort3_blkBytes_47), ([], mainQSort3_blkBytes_48), ([], mainQSort3_blkBytes_49), ([], mainQSort3_blkBytes_50)]))

private def mainQSort3Tail : List (BitVec 8) := []

private theorem mainQSort3_meta_ok :
    checkFnCertMeta mainQSort3Atom mainQSort3MachCFG mainQSort3Hints mainQSort3IR mainQSort3Chunks mainQSort3Tail mainQSort3BlockOffs = true := by
  decide +kernel

private theorem mainQSort3_blk0_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_0 mainQSort3_blk_0 = true := by
  decide +kernel
private theorem mainQSort3_blk0_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 0 mainQSort3_blk_0 == some mainQSort3_ir_0) = true := by
  decide +kernel
private theorem mainQSort3_blk1_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_1 mainQSort3_blk_1 = true := by
  decide +kernel
private theorem mainQSort3_blk1_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 1 mainQSort3_blk_1 == some mainQSort3_ir_1) = true := by
  decide +kernel
private theorem mainQSort3_blk2_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_2 mainQSort3_blk_2 = true := by
  decide +kernel
private theorem mainQSort3_blk2_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 2 mainQSort3_blk_2 == some mainQSort3_ir_2) = true := by
  decide +kernel
private theorem mainQSort3_blk3_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_3 mainQSort3_blk_3 = true := by
  decide +kernel
private theorem mainQSort3_blk3_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 3 mainQSort3_blk_3 == some mainQSort3_ir_3) = true := by
  decide +kernel
private theorem mainQSort3_blk4_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_4 mainQSort3_blk_4 = true := by
  decide +kernel
private theorem mainQSort3_blk4_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 4 mainQSort3_blk_4 == some mainQSort3_ir_4) = true := by
  decide +kernel
private theorem mainQSort3_blk5_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_5 mainQSort3_blk_5 = true := by
  decide +kernel
private theorem mainQSort3_blk5_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 5 mainQSort3_blk_5 == some mainQSort3_ir_5) = true := by
  decide +kernel
private theorem mainQSort3_blk6_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_6 mainQSort3_blk_6 = true := by
  decide +kernel
private theorem mainQSort3_blk6_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 6 mainQSort3_blk_6 == some mainQSort3_ir_6) = true := by
  decide +kernel
private theorem mainQSort3_blk7_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_7 mainQSort3_blk_7 = true := by
  decide +kernel
private theorem mainQSort3_blk7_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 7 mainQSort3_blk_7 == some mainQSort3_ir_7) = true := by
  decide +kernel
private theorem mainQSort3_blk8_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_8 mainQSort3_blk_8 = true := by
  decide +kernel
private theorem mainQSort3_blk8_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 8 mainQSort3_blk_8 == some mainQSort3_ir_8) = true := by
  decide +kernel
private theorem mainQSort3_blk9_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_9 mainQSort3_blk_9 = true := by
  decide +kernel
private theorem mainQSort3_blk9_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 9 mainQSort3_blk_9 == some mainQSort3_ir_9) = true := by
  decide +kernel
private theorem mainQSort3_blk10_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_10 mainQSort3_blk_10 = true := by
  decide +kernel
private theorem mainQSort3_blk10_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 10 mainQSort3_blk_10 == some mainQSort3_ir_10) = true := by
  decide +kernel
private theorem mainQSort3_blk11_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_11 mainQSort3_blk_11 = true := by
  decide +kernel
private theorem mainQSort3_blk11_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 11 mainQSort3_blk_11 == some mainQSort3_ir_11) = true := by
  decide +kernel
private theorem mainQSort3_blk12_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_12 mainQSort3_blk_12 = true := by
  decide +kernel
private theorem mainQSort3_blk12_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 12 mainQSort3_blk_12 == some mainQSort3_ir_12) = true := by
  decide +kernel
private theorem mainQSort3_blk13_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_13 mainQSort3_blk_13 = true := by
  decide +kernel
private theorem mainQSort3_blk13_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 13 mainQSort3_blk_13 == some mainQSort3_ir_13) = true := by
  decide +kernel
private theorem mainQSort3_blk14_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_14 mainQSort3_blk_14 = true := by
  decide +kernel
private theorem mainQSort3_blk14_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 14 mainQSort3_blk_14 == some mainQSort3_ir_14) = true := by
  decide +kernel
private theorem mainQSort3_blk15_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_15 mainQSort3_blk_15 = true := by
  decide +kernel
private theorem mainQSort3_blk15_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 15 mainQSort3_blk_15 == some mainQSort3_ir_15) = true := by
  decide +kernel
private theorem mainQSort3_blk16_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_16 mainQSort3_blk_16 = true := by
  decide +kernel
private theorem mainQSort3_blk16_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 16 mainQSort3_blk_16 == some mainQSort3_ir_16) = true := by
  decide +kernel
private theorem mainQSort3_blk17_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_17 mainQSort3_blk_17 = true := by
  decide +kernel
private theorem mainQSort3_blk17_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 17 mainQSort3_blk_17 == some mainQSort3_ir_17) = true := by
  decide +kernel
private theorem mainQSort3_blk18_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_18 mainQSort3_blk_18 = true := by
  decide +kernel
private theorem mainQSort3_blk18_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 18 mainQSort3_blk_18 == some mainQSort3_ir_18) = true := by
  decide +kernel
private theorem mainQSort3_blk19_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_19 mainQSort3_blk_19 = true := by
  decide +kernel
private theorem mainQSort3_blk19_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 19 mainQSort3_blk_19 == some mainQSort3_ir_19) = true := by
  decide +kernel
private theorem mainQSort3_blk20_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_20 mainQSort3_blk_20 = true := by
  decide +kernel
private theorem mainQSort3_blk20_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 20 mainQSort3_blk_20 == some mainQSort3_ir_20) = true := by
  decide +kernel
private theorem mainQSort3_blk21_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_21 mainQSort3_blk_21 = true := by
  decide +kernel
private theorem mainQSort3_blk21_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 21 mainQSort3_blk_21 == some mainQSort3_ir_21) = true := by
  decide +kernel
private theorem mainQSort3_blk22_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_22 mainQSort3_blk_22 = true := by
  decide +kernel
private theorem mainQSort3_blk22_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 22 mainQSort3_blk_22 == some mainQSort3_ir_22) = true := by
  decide +kernel
private theorem mainQSort3_blk23_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_23 mainQSort3_blk_23 = true := by
  decide +kernel
private theorem mainQSort3_blk23_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 23 mainQSort3_blk_23 == some mainQSort3_ir_23) = true := by
  decide +kernel
private theorem mainQSort3_blk24_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_24 mainQSort3_blk_24 = true := by
  decide +kernel
private theorem mainQSort3_blk24_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 24 mainQSort3_blk_24 == some mainQSort3_ir_24) = true := by
  decide +kernel
private theorem mainQSort3_blk25_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_25 mainQSort3_blk_25 = true := by
  decide +kernel
private theorem mainQSort3_blk25_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 25 mainQSort3_blk_25 == some mainQSort3_ir_25) = true := by
  decide +kernel
private theorem mainQSort3_blk26_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_26 mainQSort3_blk_26 = true := by
  decide +kernel
private theorem mainQSort3_blk26_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 26 mainQSort3_blk_26 == some mainQSort3_ir_26) = true := by
  decide +kernel
private theorem mainQSort3_blk27_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_27 mainQSort3_blk_27 = true := by
  decide +kernel
private theorem mainQSort3_blk27_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 27 mainQSort3_blk_27 == some mainQSort3_ir_27) = true := by
  decide +kernel
private theorem mainQSort3_blk28_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_28 mainQSort3_blk_28 = true := by
  decide +kernel
private theorem mainQSort3_blk28_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 28 mainQSort3_blk_28 == some mainQSort3_ir_28) = true := by
  decide +kernel
private theorem mainQSort3_blk29_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_29 mainQSort3_blk_29 = true := by
  decide +kernel
private theorem mainQSort3_blk29_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 29 mainQSort3_blk_29 == some mainQSort3_ir_29) = true := by
  decide +kernel
private theorem mainQSort3_blk30_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_30 mainQSort3_blk_30 = true := by
  decide +kernel
private theorem mainQSort3_blk30_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 30 mainQSort3_blk_30 == some mainQSort3_ir_30) = true := by
  decide +kernel
private theorem mainQSort3_blk31_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_31 mainQSort3_blk_31 = true := by
  decide +kernel
private theorem mainQSort3_blk31_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 31 mainQSort3_blk_31 == some mainQSort3_ir_31) = true := by
  decide +kernel
private theorem mainQSort3_blk32_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_32 mainQSort3_blk_32 = true := by
  decide +kernel
private theorem mainQSort3_blk32_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 32 mainQSort3_blk_32 == some mainQSort3_ir_32) = true := by
  decide +kernel
private theorem mainQSort3_blk33_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_33 mainQSort3_blk_33 = true := by
  decide +kernel
private theorem mainQSort3_blk33_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 33 mainQSort3_blk_33 == some mainQSort3_ir_33) = true := by
  decide +kernel
private theorem mainQSort3_blk34_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_34 mainQSort3_blk_34 = true := by
  decide +kernel
private theorem mainQSort3_blk34_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 34 mainQSort3_blk_34 == some mainQSort3_ir_34) = true := by
  decide +kernel
private theorem mainQSort3_blk35_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_35 mainQSort3_blk_35 = true := by
  decide +kernel
private theorem mainQSort3_blk35_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 35 mainQSort3_blk_35 == some mainQSort3_ir_35) = true := by
  decide +kernel
private theorem mainQSort3_blk36_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_36 mainQSort3_blk_36 = true := by
  decide +kernel
private theorem mainQSort3_blk36_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 36 mainQSort3_blk_36 == some mainQSort3_ir_36) = true := by
  decide +kernel
private theorem mainQSort3_blk37_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_37 mainQSort3_blk_37 = true := by
  decide +kernel
private theorem mainQSort3_blk37_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 37 mainQSort3_blk_37 == some mainQSort3_ir_37) = true := by
  decide +kernel
private theorem mainQSort3_blk38_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_38 mainQSort3_blk_38 = true := by
  decide +kernel
private theorem mainQSort3_blk38_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 38 mainQSort3_blk_38 == some mainQSort3_ir_38) = true := by
  decide +kernel
private theorem mainQSort3_blk39_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_39 mainQSort3_blk_39 = true := by
  decide +kernel
private theorem mainQSort3_blk39_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 39 mainQSort3_blk_39 == some mainQSort3_ir_39) = true := by
  decide +kernel
private theorem mainQSort3_blk40_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_40 mainQSort3_blk_40 = true := by
  decide +kernel
private theorem mainQSort3_blk40_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 40 mainQSort3_blk_40 == some mainQSort3_ir_40) = true := by
  decide +kernel
private theorem mainQSort3_blk41_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_41 mainQSort3_blk_41 = true := by
  decide +kernel
private theorem mainQSort3_blk41_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 41 mainQSort3_blk_41 == some mainQSort3_ir_41) = true := by
  decide +kernel
private theorem mainQSort3_blk42_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_42 mainQSort3_blk_42 = true := by
  decide +kernel
private theorem mainQSort3_blk42_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 42 mainQSort3_blk_42 == some mainQSort3_ir_42) = true := by
  decide +kernel
private theorem mainQSort3_blk43_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_43 mainQSort3_blk_43 = true := by
  decide +kernel
private theorem mainQSort3_blk43_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 43 mainQSort3_blk_43 == some mainQSort3_ir_43) = true := by
  decide +kernel
private theorem mainQSort3_blk44_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_44 mainQSort3_blk_44 = true := by
  decide +kernel
private theorem mainQSort3_blk44_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 44 mainQSort3_blk_44 == some mainQSort3_ir_44) = true := by
  decide +kernel
private theorem mainQSort3_blk45_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_45 mainQSort3_blk_45 = true := by
  decide +kernel
private theorem mainQSort3_blk45_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 45 mainQSort3_blk_45 == some mainQSort3_ir_45) = true := by
  decide +kernel
private theorem mainQSort3_blk46_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_46 mainQSort3_blk_46 = true := by
  decide +kernel
private theorem mainQSort3_blk46_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 46 mainQSort3_blk_46 == some mainQSort3_ir_46) = true := by
  decide +kernel
private theorem mainQSort3_blk47_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_47 mainQSort3_blk_47 = true := by
  decide +kernel
private theorem mainQSort3_blk47_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 47 mainQSort3_blk_47 == some mainQSort3_ir_47) = true := by
  decide +kernel
private theorem mainQSort3_blk48_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_48 mainQSort3_blk_48 = true := by
  decide +kernel
private theorem mainQSort3_blk48_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 48 mainQSort3_blk_48 == some mainQSort3_ir_48) = true := by
  decide +kernel
private theorem mainQSort3_blk49_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_49 mainQSort3_blk_49 = true := by
  decide +kernel
private theorem mainQSort3_blk49_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 49 mainQSort3_blk_49 == some mainQSort3_ir_49) = true := by
  decide +kernel
private theorem mainQSort3_blk50_mach :
    checkFnMachBlockBytes mainQSort3Atom.relocs mainQSort3_blkBytes_50 mainQSort3_blk_50 = true := by
  decide +kernel
private theorem mainQSort3_blk50_lift :
    (liftFnBlockFast mainQSort3BlockOffs mainQSort3Hints 50 mainQSort3_blk_50 == some mainQSort3_ir_50) = true := by
  decide +kernel

theorem mainQSort3_decompiled :
    checkFnDecompiled mainQSort3Atom mainQSort3MachCFG mainQSort3Hints mainQSort3IR = true :=
  checkFnDecompiled_of_perBlock mainQSort3Chunks mainQSort3Tail mainQSort3BlockOffs mainQSort3_meta_ok
    (ListForall2.append (ListForall2.append (.cons mainQSort3_blk0_mach (.cons mainQSort3_blk1_mach (.cons mainQSort3_blk2_mach (.cons mainQSort3_blk3_mach (.cons mainQSort3_blk4_mach (.cons mainQSort3_blk5_mach (.cons mainQSort3_blk6_mach (.cons mainQSort3_blk7_mach (.cons mainQSort3_blk8_mach (.cons mainQSort3_blk9_mach (.cons mainQSort3_blk10_mach (.cons mainQSort3_blk11_mach .nil)))))))))))) (.cons mainQSort3_blk12_mach (.cons mainQSort3_blk13_mach (.cons mainQSort3_blk14_mach (.cons mainQSort3_blk15_mach (.cons mainQSort3_blk16_mach (.cons mainQSort3_blk17_mach (.cons mainQSort3_blk18_mach (.cons mainQSort3_blk19_mach (.cons mainQSort3_blk20_mach (.cons mainQSort3_blk21_mach (.cons mainQSort3_blk22_mach (.cons mainQSort3_blk23_mach (.cons mainQSort3_blk24_mach .nil)))))))))))))) (ListForall2.append (.cons mainQSort3_blk25_mach (.cons mainQSort3_blk26_mach (.cons mainQSort3_blk27_mach (.cons mainQSort3_blk28_mach (.cons mainQSort3_blk29_mach (.cons mainQSort3_blk30_mach (.cons mainQSort3_blk31_mach (.cons mainQSort3_blk32_mach (.cons mainQSort3_blk33_mach (.cons mainQSort3_blk34_mach (.cons mainQSort3_blk35_mach (.cons mainQSort3_blk36_mach (.cons mainQSort3_blk37_mach .nil))))))))))))) (.cons mainQSort3_blk38_mach (.cons mainQSort3_blk39_mach (.cons mainQSort3_blk40_mach (.cons mainQSort3_blk41_mach (.cons mainQSort3_blk42_mach (.cons mainQSort3_blk43_mach (.cons mainQSort3_blk44_mach (.cons mainQSort3_blk45_mach (.cons mainQSort3_blk46_mach (.cons mainQSort3_blk47_mach (.cons mainQSort3_blk48_mach (.cons mainQSort3_blk49_mach (.cons mainQSort3_blk50_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 25 (ListForall2.append_zipIdx 12 (.cons mainQSort3_blk0_lift (.cons mainQSort3_blk1_lift (.cons mainQSort3_blk2_lift (.cons mainQSort3_blk3_lift (.cons mainQSort3_blk4_lift (.cons mainQSort3_blk5_lift (.cons mainQSort3_blk6_lift (.cons mainQSort3_blk7_lift (.cons mainQSort3_blk8_lift (.cons mainQSort3_blk9_lift (.cons mainQSort3_blk10_lift (.cons mainQSort3_blk11_lift .nil)))))))))))) (.cons mainQSort3_blk12_lift (.cons mainQSort3_blk13_lift (.cons mainQSort3_blk14_lift (.cons mainQSort3_blk15_lift (.cons mainQSort3_blk16_lift (.cons mainQSort3_blk17_lift (.cons mainQSort3_blk18_lift (.cons mainQSort3_blk19_lift (.cons mainQSort3_blk20_lift (.cons mainQSort3_blk21_lift (.cons mainQSort3_blk22_lift (.cons mainQSort3_blk23_lift (.cons mainQSort3_blk24_lift .nil)))))))))))))) (ListForall2.append_zipIdx 38 (.cons mainQSort3_blk25_lift (.cons mainQSort3_blk26_lift (.cons mainQSort3_blk27_lift (.cons mainQSort3_blk28_lift (.cons mainQSort3_blk29_lift (.cons mainQSort3_blk30_lift (.cons mainQSort3_blk31_lift (.cons mainQSort3_blk32_lift (.cons mainQSort3_blk33_lift (.cons mainQSort3_blk34_lift (.cons mainQSort3_blk35_lift (.cons mainQSort3_blk36_lift (.cons mainQSort3_blk37_lift .nil))))))))))))) (.cons mainQSort3_blk38_lift (.cons mainQSort3_blk39_lift (.cons mainQSort3_blk40_lift (.cons mainQSort3_blk41_lift (.cons mainQSort3_blk42_lift (.cons mainQSort3_blk43_lift (.cons mainQSort3_blk44_lift (.cons mainQSort3_blk45_lift (.cons mainQSort3_blk46_lift (.cons mainQSort3_blk47_lift (.cons mainQSort3_blk48_lift (.cons mainQSort3_blk49_lift (.cons mainQSort3_blk50_lift .nil)))))))))))))))

theorem mainQSort3_all64 : mainQSort3Hints.allBlockIn64 = true := by
  decide +kernel

theorem mainQSort3_relocs_eq : mainQSort3Atom.relocs = [{ offset := 0x7c, kind := .call26, target := .atom mainSimpleSortAtomId 0, addend := 0 }, { offset := 0xa4, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0xf8, kind := .call26, target := .atom mmed3AtomId 0, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom mainSimpleSortAtomId 0 => [0x7c]
--   .atom mmed3AtomId 0 => [0xf8]
--   .sym "BZ2_bz__AssertH__fail" false => [0xa4]
theorem mainQSort3_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x7c, 0xa4, 0xf8], pl.veneerAt mainQSort3Atom.id off = none) :
    ∀ r ∈ mainQSort3Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt mainQSort3Atom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (mainQSort3Atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x7c, 0xa4, 0xf8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem mainQSort3_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt mainQSort3Atom.id off = none)
    (hoffs : (mainQSort3Atom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ mainQSort3Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt mainQSort3Atom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.mainQSort3
