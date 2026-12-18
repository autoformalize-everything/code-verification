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
# Decompiled `LowIR` + Translation Certificate for `fallbackSort` (`.text.fallbackSort`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.fallbackSort

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

-- SymId 0: BZ2_bz__AssertH__fail (1 args -> 0 rets)
-- SymId 1: atom:fallbackQSort3AtomId (4 args -> 0 rets)
-- SymId 2: fprintf (8 args -> 0 rets)
-- SymId 3: fwrite (4 args -> 1 rets)
-- SymId 4: memcpy (3 args -> 1 rets)
-- SymId 5: memset (3 args -> 1 rets)
-- SymId 6: stderr (0 args -> 0 rets)
-- SymId 7: atom:str1_1_off78AtomId (0 args -> 0 rets)
-- SymId 8: atom:str1_1_off8fAtomId (0 args -> 0 rets)
-- SymId 9: atom:str1_1_offa7AtomId (0 args -> 0 rets)
-- SymId 10: atom:str1_1_off5cAtomId (0 args -> 0 rets)

private def fallbackSort_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xff#8, 0x43#8, 0x20#8, 0xd1#8, 0xf5#8, 0x03#8, 0x03#8, 0x2a#8, 0xf7#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x9f#8, 0x10#8, 0x00#8, 0x71#8, 0xe4#8, 0x03#8, 0x00#8, 0xb9#8, 0xca#8, 0x21#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 2064#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 4#5) 4#12 false },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.sp) 0x0#64) }
    ],
    term := some { inst := .bCond .GE 0x438#64 } }

private def fallbackSort_blkBytes_1 : List (BitVec 8) :=
  [0xe0#8, 0x13#8, 0x10#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x82#8, 0x80#8, 0x80#8, 0x52#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xf6#8, 0x13#8, 0x10#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x06#8, 0x00#8, 0x71#8, 0x2b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_1 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 1028#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x404#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.sp) 1028#12 false },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memset" false) 3 1 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x24#64 } }

private def fallbackSort_blkBytes_2 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x18#8, 0xaa#8, 0xe9#8, 0x03#8, 0x13#8, 0xaa#8]

@[expose] def fallbackSort_blk_2 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := none }

private def fallbackSort_blkBytes_3 : List (BitVec 8) :=
  [0x2a#8, 0x15#8, 0x40#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0xf1#8, 0xcb#8, 0x7a#8, 0x6a#8, 0xb8#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0xcb#8, 0x7a#8, 0x2a#8, 0xb8#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_3 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.PostIndex (.gpr 9#5) 0x1#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 22#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 22#5) (.gpr 10#5) .UXTX 2) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def fallbackSort_blkBytes_4 : List (BitVec 8) :=
  [0xe0#8, 0x13#8, 0x00#8, 0x91#8, 0xe1#8, 0x13#8, 0x10#8, 0x91#8, 0x02#8, 0x80#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x07#8, 0x44#8, 0xb9#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xca#8, 0x12#8, 0x00#8, 0x91#8]

@[expose] def fallbackSort_blk_4 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 4#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 1028#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x400#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x404#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 22#5) 4#12 false }
    ],
    term := none }

private def fallbackSort_blkBytes_5 : List (BitVec 8) :=
  [0x4b#8, 0x69#8, 0x68#8, 0xb8#8, 0x69#8, 0x01#8, 0x09#8, 0x0b#8, 0x49#8, 0x69#8, 0x28#8, 0xb8#8, 0x08#8, 0x11#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x10#8, 0xf1#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_5 : FnMachBlock :=
  { startOff := 152,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 4#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1024#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def fallbackSort_blkBytes_6 : List (BitVec 8) :=
  [0xf0#8, 0x03#8, 0x40#8, 0xb9#8, 0xbf#8, 0x06#8, 0x00#8, 0x71#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_6 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def fallbackSort_blkBytes_7 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x13#8, 0x10#8, 0x91#8]

@[expose] def fallbackSort_blk_7 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 1028#12 false }
    ],
    term := none }

private def fallbackSort_blkBytes_8 : List (BitVec 8) :=
  [0x6a#8, 0x6a#8, 0x68#8, 0x38#8, 0x2b#8, 0x79#8, 0xaa#8, 0xb8#8, 0x6b#8, 0x05#8, 0x00#8, 0xd1#8, 0x2b#8, 0x79#8, 0x2a#8, 0xb8#8, 0x88#8, 0x7a#8, 0x2b#8, 0xb8#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x03#8, 0x08#8, 0xeb#8, 0x21#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_8 : FnMachBlock :=
  { startOff := 196,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W64 .W32 true (.gpr 11#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 20#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 24#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe4#64 } }

private def fallbackSort_blkBytes_9 : List (BitVec 8) :=
  [0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSort_blk_9 : FnMachBlock :=
  { startOff := 228,
    insts := [
    ],
    term := some { inst := .b 0xc#64 } }

private def fallbackSort_blkBytes_10 : List (BitVec 8) :=
  [0xbf#8, 0xfe#8, 0x00#8, 0x31#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_10 : FnMachBlock :=
  { startOff := 232,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 21#5) 63#12 false }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def fallbackSort_blkBytes_11 : List (BitVec 8) :=
  [0xa8#8, 0x7e#8, 0x00#8, 0x11#8, 0xbf#8, 0x02#8, 0x00#8, 0x71#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x08#8, 0x41#8, 0x95#8, 0x1a#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x08#8, 0x7d#8, 0x05#8, 0x13#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x7d#8, 0x7e#8, 0xd3#8, 0x02#8, 0x11#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf0#8, 0x03#8, 0x40#8, 0xb9#8]

@[expose] def fallbackSort_blk_11 : FnMachBlock :=
  { startOff := 240,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 21#5) 31#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 21#5) .MI },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bitfield .W32 .SBFM (.gpr 8#5) (.gpr 8#5) 5 31 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 62 31 },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 4#12 false },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memset" false) 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x0#64) }
    ],
    term := none }

private def fallbackSort_blkBytes_12 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x13#8, 0x10#8, 0x91#8, 0x2a#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def fallbackSort_blk_12 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 1028#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1#16 0 }
    ],
    term := none }

private def fallbackSort_blkBytes_13 : List (BitVec 8) :=
  [0x2b#8, 0x69#8, 0x68#8, 0xb8#8, 0x08#8, 0x11#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x10#8, 0xf1#8, 0x6c#8, 0x7d#8, 0x05#8, 0x13#8, 0x4b#8, 0x21#8, 0xcb#8, 0x1a#8, 0xed#8, 0xda#8, 0x6c#8, 0xb8#8, 0x6b#8, 0x01#8, 0x0d#8, 0x2a#8, 0xeb#8, 0xda#8, 0x2c#8, 0xb8#8, 0x01#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_13 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 4#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1024#12 false },
      { inst := .bitfield .W32 .SBFM (.gpr 12#5) (.gpr 11#5) 5 31 },
      { inst := .dataProc2 .W32 .LSLV (.gpr 11#5) (.gpr 10#5) (.gpr 11#5) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 23#5) (.gpr 12#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 11#5) (.gpr 13#5) .LSL 0 },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 23#5) (.gpr 12#5) .SXTW 2) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe0#64 } }

private def fallbackSort_blkBytes_14 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def fallbackSort_blk_14 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1#16 0 }
    ],
    term := none }

private def fallbackSort_blkBytes_15 : List (BitVec 8) :=
  [0xaa#8, 0x02#8, 0x08#8, 0x0b#8, 0x08#8, 0x09#8, 0x00#8, 0x11#8, 0x4b#8, 0x7d#8, 0x05#8, 0x13#8, 0x2c#8, 0x21#8, 0xca#8, 0x1a#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0x4e#8, 0x7d#8, 0x05#8, 0x13#8, 0x2a#8, 0x21#8, 0xca#8, 0x1a#8, 0x1f#8, 0x01#8, 0x01#8, 0x71#8, 0xed#8, 0xda#8, 0x6b#8, 0xb8#8, 0xac#8, 0x01#8, 0x0c#8, 0x2a#8, 0xec#8, 0xda#8, 0x2b#8, 0xb8#8, 0xeb#8, 0xda#8, 0x6e#8, 0xb8#8, 0x6a#8, 0x01#8, 0x2a#8, 0x0a#8, 0xea#8, 0xda#8, 0x2e#8, 0xb8#8, 0x41#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_15 : FnMachBlock :=
  { startOff := 340,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 21#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 2#12 false },
      { inst := .bitfield .W32 .SBFM (.gpr 11#5) (.gpr 10#5) 5 31 },
      { inst := .dataProc2 .W32 .LSLV (.gpr 12#5) (.gpr 9#5) (.gpr 10#5) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .bitfield .W32 .SBFM (.gpr 14#5) (.gpr 10#5) 5 31 },
      { inst := .dataProc2 .W32 .LSLV (.gpr 10#5) (.gpr 9#5) (.gpr 10#5) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 64#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 23#5) (.gpr 11#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.gpr 13#5) (.gpr 12#5) .LSL 0 },
      { inst := .str .W32 (.gpr 12#5) (.RegOffset (.gpr 23#5) (.gpr 11#5) .SXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 23#5) (.gpr 14#5) .SXTW 2) },
      { inst := .logicalShift .W32 .BIC (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 0 },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 23#5) (.gpr 14#5) .SXTW 2) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffc8#64 } }

private def fallbackSort_blkBytes_16 : List (BitVec 8) :=
  [0x39#8, 0x00#8, 0x80#8, 0x52#8, 0x3a#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def fallbackSort_blk_16 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 25#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 26#5) 0x1#16 0 }
    ],
    term := none }

private def fallbackSort_blkBytes_17 : List (BitVec 8) :=
  [0x1f#8, 0x12#8, 0x00#8, 0x71#8, 0xaa#8, 0x0e#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_17 : FnMachBlock :=
  { startOff := 408,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 16#5) 4#12 false }
    ],
    term := some { inst := .bCond .GE 0x1d4#64 } }

private def fallbackSort_blkBytes_18 : List (BitVec 8) :=
  [0xbf#8, 0x06#8, 0x00#8, 0x71#8, 0x0b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_18 : FnMachBlock :=
  { startOff := 416,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x40#64 } }

private def fallbackSort_blkBytes_19 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def fallbackSort_blk_19 : FnMachBlock :=
  { startOff := 424,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def fallbackSort_blkBytes_20 : List (BitVec 8) :=
  [0x0a#8, 0x7d#8, 0x05#8, 0x53#8, 0x8b#8, 0x7a#8, 0x68#8, 0xb8#8, 0xea#8, 0x7a#8, 0x6a#8, 0xb8#8, 0x6b#8, 0x01#8, 0x1a#8, 0x4b#8, 0x4a#8, 0x25#8, 0xc8#8, 0x1a#8, 0x5f#8, 0x01#8, 0x00#8, 0x72#8, 0x0a#8, 0x7f#8, 0x8b#8, 0x0a#8, 0x29#8, 0x01#8, 0x88#8, 0x1a#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x4a#8, 0x01#8, 0x0b#8, 0x0b#8, 0x1f#8, 0x03#8, 0x08#8, 0xeb#8, 0x69#8, 0xda#8, 0x2a#8, 0xb8#8, 0x81#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_20 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 10#5) (.gpr 8#5) 5 31 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 20#5) (.gpr 8#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 23#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUB (.gpr 11#5) (.gpr 11#5) (.gpr 26#5) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 10#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 10#5) 0x100000001#64 },
      { inst := .logicalShift .W32 .AND (.gpr 10#5) (.gpr 24#5) (.gpr 11#5) .ASR 31 },
      { inst := .condSelect .W32 .CSEL (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .EQ },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 24#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 19#5) (.gpr 10#5) .SXTW 2) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffd0#64 } }

private def fallbackSort_blkBytes_21 : List (BitVec 8) :=
  [0xf6#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def fallbackSort_blk_21 : FnMachBlock :=
  { startOff := 484,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def fallbackSort_blkBytes_22 : List (BitVec 8) :=
  [0xc8#8, 0x7e#8, 0x05#8, 0x13#8, 0x2a#8, 0x23#8, 0xd6#8, 0x1a#8, 0xe9#8, 0x03#8, 0x16#8, 0x2a#8, 0xdf#8, 0x12#8, 0x00#8, 0x72#8, 0xe8#8, 0xda#8, 0x68#8, 0xb8#8, 0x48#8, 0x01#8, 0x08#8, 0x0a#8, 0x60#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_22 : FnMachBlock :=
  { startOff := 492,
    insts := [
      { inst := .bitfield .W32 .SBFM (.gpr 8#5) (.gpr 22#5) 5 31 },
      { inst := .dataProc2 .W32 .LSLV (.gpr 10#5) (.gpr 25#5) (.gpr 22#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 22#5) 0x1f0000001f#64 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .SXTW 2) },
      { inst := .logicalShift .W32 .AND (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xc#64 } }

private def fallbackSort_blkBytes_23 : List (BitVec 8) :=
  [0x36#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0xff#8, 0xff#8, 0x35#8]

@[expose] def fallbackSort_blk_23 : FnMachBlock :=
  { startOff := 520,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 22#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0xffffffffffffffe0#64 } }

private def fallbackSort_blkBytes_24 : List (BitVec 8) :=
  [0x28#8, 0x02#8, 0x00#8, 0x34#8]

@[expose] def fallbackSort_blk_24 : FnMachBlock :=
  { startOff := 528,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x44#64 } }

private def fallbackSort_blkBytes_25 : List (BitVec 8) :=
  [0x2a#8, 0x05#8, 0x00#8, 0x51#8]

@[expose] def fallbackSort_blk_25 : FnMachBlock :=
  { startOff := 532,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 9#5) 1#12 false }
    ],
    term := none }

private def fallbackSort_blkBytes_26 : List (BitVec 8) :=
  [0x28#8, 0x7d#8, 0x05#8, 0x13#8, 0x29#8, 0x81#8, 0x00#8, 0x11#8, 0xeb#8, 0xda#8, 0x68#8, 0xb8#8, 0xe8#8, 0x03#8, 0x0a#8, 0x2a#8, 0x4a#8, 0x81#8, 0x00#8, 0x11#8, 0x7f#8, 0x05#8, 0x00#8, 0x31#8, 0x40#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_26 : FnMachBlock :=
  { startOff := 536,
    insts := [
      { inst := .bitfield .W32 .SBFM (.gpr 8#5) (.gpr 9#5) 5 31 },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 32#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 32#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffe8#64 } }

private def fallbackSort_blkBytes_27 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x09#8, 0x7d#8, 0x05#8, 0x13#8, 0xe9#8, 0xda#8, 0x69#8, 0xb8#8, 0x29#8, 0x25#8, 0xc8#8, 0x1a#8, 0x89#8, 0xff#8, 0x07#8, 0x37#8]

@[expose] def fallbackSort_blk_27 : FnMachBlock :=
  { startOff := 564,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .bitfield .W32 .SBFM (.gpr 9#5) (.gpr 8#5) 5 31 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 23#5) (.gpr 9#5) .SXTW 2) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 9#5) 0 0xfffffffffffffff0#64 } }

private def fallbackSort_blkBytes_28 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x15#8, 0x6b#8, 0xad#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_28 : FnMachBlock :=
  { startOff := 584,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x14#64 } }

private def fallbackSort_blkBytes_29 : List (BitVec 8) :=
  [0x41#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSort_blk_29 : FnMachBlock :=
  { startOff := 592,
    insts := [
    ],
    term := some { inst := .b 0x104#64 } }

private def fallbackSort_blkBytes_30 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x09#8, 0x2a#8, 0x1f#8, 0x01#8, 0x15#8, 0x6b#8, 0xcc#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_30 : FnMachBlock :=
  { startOff := 596,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xf8#64 } }

private def fallbackSort_blkBytes_31 : List (BitVec 8) :=
  [0x0c#8, 0x81#8, 0x00#8, 0x51#8, 0x1c#8, 0x05#8, 0x00#8, 0x51#8, 0x0d#8, 0x05#8, 0x00#8, 0x51#8, 0xeb#8, 0x03#8, 0x08#8, 0x2a#8]

@[expose] def fallbackSort_blk_31 : FnMachBlock :=
  { startOff := 608,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 32#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 28#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

private def fallbackSort_blkBytes_32 : List (BitVec 8) :=
  [0x69#8, 0x7d#8, 0x05#8, 0x13#8, 0x2f#8, 0x23#8, 0xcb#8, 0x1a#8, 0x7f#8, 0x11#8, 0x00#8, 0x72#8, 0xea#8, 0x03#8, 0x0d#8, 0x2a#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0xee#8, 0xda#8, 0x69#8, 0xb8#8, 0xe9#8, 0x03#8, 0x0c#8, 0x2a#8, 0xee#8, 0x01#8, 0x0e#8, 0x0a#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_32 : FnMachBlock :=
  { startOff := 624,
    insts := [
      { inst := .bitfield .W32 .SBFM (.gpr 9#5) (.gpr 11#5) 5 31 },
      { inst := .dataProc2 .W32 .LSLV (.gpr 15#5) (.gpr 25#5) (.gpr 11#5) },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 11#5) 0x1f0000001f#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 23#5) (.gpr 9#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .logicalShift .W32 .AND (.gpr 14#5) (.gpr 15#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x10#64 } }

private def fallbackSort_blkBytes_33 : List (BitVec 8) :=
  [0x2c#8, 0x05#8, 0x00#8, 0x11#8, 0x4d#8, 0x05#8, 0x00#8, 0x11#8, 0xae#8, 0xfe#8, 0xff#8, 0x34#8]

@[expose] def fallbackSort_blk_33 : FnMachBlock :=
  { startOff := 660,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .cbz .W32 false (.gpr 14#5) 0xffffffffffffffd4#64 } }

private def fallbackSort_blkBytes_34 : List (BitVec 8) :=
  [0x6e#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def fallbackSort_blk_34 : FnMachBlock :=
  { startOff := 672,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 14#5) 0xc#64 } }

private def fallbackSort_blkBytes_35 : List (BitVec 8) :=
  [0x76#8, 0x05#8, 0x00#8, 0x51#8, 0x0c#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSort_blk_35 : FnMachBlock :=
  { startOff := 676,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 22#5) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .b 0x30#64 } }

private def fallbackSort_blkBytes_36 : List (BitVec 8) :=
  [0x29#8, 0x81#8, 0x00#8, 0x11#8, 0xf6#8, 0x03#8, 0x0a#8, 0x2a#8, 0x4a#8, 0x81#8, 0x00#8, 0x11#8, 0x2b#8, 0x7d#8, 0x05#8, 0x13#8, 0xeb#8, 0xda#8, 0x6b#8, 0xb8#8, 0x6b#8, 0xff#8, 0xff#8, 0x34#8]

@[expose] def fallbackSort_blk_36 : FnMachBlock :=
  { startOff := 684,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 32#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 32#12 false },
      { inst := .bitfield .W32 .SBFM (.gpr 11#5) (.gpr 9#5) 5 31 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 23#5) (.gpr 11#5) .SXTW 2) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0xffffffffffffffec#64 } }

private def fallbackSort_blkBytes_37 : List (BitVec 8) :=
  [0xd6#8, 0x06#8, 0x00#8, 0x11#8, 0xc9#8, 0x7e#8, 0x05#8, 0x13#8, 0xe9#8, 0xda#8, 0x69#8, 0xb8#8, 0x29#8, 0x25#8, 0xd6#8, 0x1a#8, 0x89#8, 0xff#8, 0x07#8, 0x36#8]

@[expose] def fallbackSort_blk_37 : FnMachBlock :=
  { startOff := 708,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 22#5) (.gpr 22#5) 1#12 false },
      { inst := .bitfield .W32 .SBFM (.gpr 9#5) (.gpr 22#5) 5 31 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 23#5) (.gpr 9#5) .SXTW 2) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 9#5) (.gpr 22#5) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 9#5) 0 0xfffffffffffffff0#64 } }

private def fallbackSort_blkBytes_38 : List (BitVec 8) :=
  [0xdf#8, 0x02#8, 0x15#8, 0x6b#8, 0xcc#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_38 : FnMachBlock :=
  { startOff := 728,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 22#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x78#64 } }

private def fallbackSort_blkBytes_39 : List (BitVec 8) :=
  [0xdf#8, 0x02#8, 0x08#8, 0x6b#8, 0x4d#8, 0xf8#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_39 : FnMachBlock :=
  { startOff := 736,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 22#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xffffffffffffff08#64 } }

private def fallbackSort_blkBytes_40 : List (BitVec 8) :=
  [0x68#8, 0x03#8, 0x08#8, 0x4b#8, 0xc3#8, 0x06#8, 0x00#8, 0x51#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x08#8, 0x01#8, 0x16#8, 0x0b#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1c#8, 0x2a#8, 0x1b#8, 0x05#8, 0x00#8, 0x11#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xca#8, 0x3c#8, 0x8b#8, 0x09#8, 0x00#8, 0x80#8, 0x12#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSort_blk_40 : FnMachBlock :=
  { startOff := 744,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 27#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 3#5) (.gpr 22#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 27#5) (.gpr 8#5) 1#12 false },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom fallbackQSort3AtomId 0) 4 0 },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 20#5) (.gpr 28#5) .SXTW 2 },
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x0#16 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def fallbackSort_blkBytes_41 : List (BitVec 8) :=
  [0x9c#8, 0x07#8, 0x00#8, 0x11#8, 0xdf#8, 0x02#8, 0x1c#8, 0x6b#8, 0x80#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_41 : FnMachBlock :=
  { startOff := 788,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 28#5) (.gpr 28#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 22#5) (.gpr 28#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x30#64 } }

private def fallbackSort_blkBytes_42 : List (BitVec 8) :=
  [0x0a#8, 0x45#8, 0x40#8, 0xb8#8, 0x6a#8, 0x7a#8, 0x6a#8, 0xb8#8, 0x3f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x40#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_42 : FnMachBlock :=
  { startOff := 800,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.PostIndex (.gpr 8#5) 0x4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 19#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffe8#64 } }

private def fallbackSort_blkBytes_43 : List (BitVec 8) :=
  [0x89#8, 0x7f#8, 0x05#8, 0x13#8, 0x2b#8, 0x23#8, 0xdc#8, 0x1a#8, 0xec#8, 0xda#8, 0x69#8, 0xb8#8, 0x8b#8, 0x01#8, 0x0b#8, 0x2a#8, 0xeb#8, 0xda#8, 0x29#8, 0xb8#8, 0xe9#8, 0x03#8, 0x0a#8, 0x2a#8, 0xf3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def fallbackSort_blk_43 : FnMachBlock :=
  { startOff := 816,
    insts := [
      { inst := .bitfield .W32 .SBFM (.gpr 9#5) (.gpr 28#5) 5 31 },
      { inst := .dataProc2 .W32 .LSLV (.gpr 11#5) (.gpr 25#5) (.gpr 28#5) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 23#5) (.gpr 9#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 0 },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 23#5) (.gpr 9#5) .SXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffffcc#64 } }

private def fallbackSort_blkBytes_44 : List (BitVec 8) :=
  [0xf0#8, 0x03#8, 0x40#8, 0xb9#8, 0xa7#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def fallbackSort_blk_44 : FnMachBlock :=
  { startOff := 844,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x0#64) }
    ],
    term := some { inst := .b 0xfffffffffffffe9c#64 } }

private def fallbackSort_blkBytes_45 : List (BitVec 8) :=
  [0x5a#8, 0x7b#8, 0x1f#8, 0x53#8, 0x1f#8, 0x12#8, 0x00#8, 0x71#8, 0xea#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_45 : FnMachBlock :=
  { startOff := 852,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 26#5) (.gpr 26#5) 31 30 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 16#5) 4#12 false }
    ],
    term := some { inst := .bCond .GE 0x3c#64 } }

private def fallbackSort_blkBytes_46 : List (BitVec 8) :=
  [0x5f#8, 0x03#8, 0x15#8, 0x6b#8, 0xcc#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_46 : FnMachBlock :=
  { startOff := 864,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 26#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x78#64 } }

private def fallbackSort_blkBytes_47 : List (BitVec 8) :=
  [0x9b#8, 0xf1#8, 0xff#8, 0x35#8]

@[expose] def fallbackSort_blk_47 : FnMachBlock :=
  { startOff := 872,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 27#5) 0xfffffffffffffe30#64 } }

private def fallbackSort_blkBytes_48 : List (BitVec 8) :=
  [0x1c#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSort_blk_48 : FnMachBlock :=
  { startOff := 876,
    insts := [
    ],
    term := some { inst := .b 0x70#64 } }

private def fallbackSort_blkBytes_49 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1a#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf0#8, 0x03#8, 0x40#8, 0xb9#8, 0xbf#8, 0x06#8, 0x00#8, 0x71#8, 0xca#8, 0xf0#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_49 : FnMachBlock :=
  { startOff := 880,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 6 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 7 (.atom str1_1_off78AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 6 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "fprintf" false) 8 0 },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .GE 0xfffffffffffffe18#64 } }

private def fallbackSort_blkBytes_50 : List (BitVec 8) :=
  [0x94#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def fallbackSort_blk_50 : FnMachBlock :=
  { startOff := 916,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffe50#64 } }

private def fallbackSort_blkBytes_51 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1b#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf0#8, 0x03#8, 0x40#8, 0xb9#8, 0x5f#8, 0x03#8, 0x15#8, 0x6b#8, 0x4c#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_51 : FnMachBlock :=
  { startOff := 920,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 6 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 8 (.atom str1_1_off8fAtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 6 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "fprintf" false) 8 0 },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 26#5) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x8#64 } }

private def fallbackSort_blkBytes_52 : List (BitVec 8) :=
  [0xfb#8, 0xee#8, 0xff#8, 0x35#8]

@[expose] def fallbackSort_blk_52 : FnMachBlock :=
  { startOff := 956,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 27#5) 0xfffffffffffffddc#64 } }

private def fallbackSort_blkBytes_53 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x01#8, 0x40#8, 0xf9#8, 0x21#8, 0x04#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def fallbackSort_blk_53 : FnMachBlock :=
  { startOff := 960,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 6 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 9 (.atom str1_1_offa7AtomId 0) 0 (.gpr 0#5) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 6 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x21#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fwrite" false) 4 1 }
    ],
    term := none }

private def fallbackSort_blkBytes_54 : List (BitVec 8) :=
  [0xbf#8, 0x06#8, 0x00#8, 0x71#8, 0x6b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_54 : FnMachBlock :=
  { startOff := 988,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x4c#64 } }

private def fallbackSort_blkBytes_55 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x13#8, 0x00#8, 0x91#8]

@[expose] def fallbackSort_blk_55 : FnMachBlock :=
  { startOff := 996,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 4#12 false }
    ],
    term := none }

private def fallbackSort_blkBytes_56 : List (BitVec 8) :=
  [0x4a#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def fallbackSort_blk_56 : FnMachBlock :=
  { startOff := 1008,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 10#5) 0 31 }
    ],
    term := none }

private def fallbackSort_blkBytes_57 : List (BitVec 8) :=
  [0x2b#8, 0x79#8, 0x6a#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0xcb#8, 0xff#8, 0xff#8, 0x34#8]

@[expose] def fallbackSort_blk_57 : FnMachBlock :=
  { startOff := 1012,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0xfffffffffffffff8#64 } }

private def fallbackSort_blkBytes_58 : List (BitVec 8) :=
  [0x2c#8, 0x09#8, 0x0a#8, 0x8b#8, 0x8d#8, 0x7a#8, 0x68#8, 0xb8#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x1f#8, 0x01#8, 0x18#8, 0xeb#8, 0x4a#8, 0x05#8, 0x00#8, 0xd1#8, 0x8b#8, 0xc1#8, 0x1f#8, 0xb8#8, 0x6a#8, 0x6a#8, 0x2d#8, 0x38#8, 0x81#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def fallbackSort_blk_58 : FnMachBlock :=
  { startOff := 1024,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 9#5) (.gpr 10#5) .LSL 2 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 20#5) (.gpr 8#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 24#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffffc#64) },
      { inst := .str .B8 (.gpr 10#5) (.RegOffset (.gpr 19#5) (.gpr 13#5) .UXTX 0) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffd0#64 } }

private def fallbackSort_blkBytes_59 : List (BitVec 8) :=
  [0x5f#8, 0x01#8, 0x04#8, 0xf1#8, 0x2a#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackSort_blk_59 : FnMachBlock :=
  { startOff := 1060,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 10#5) 256#12 false }
    ],
    term := some { inst := .bCond .GE 0x24#64 } }

private def fallbackSort_blkBytes_60 : List (BitVec 8) :=
  [0xff#8, 0x43#8, 0x20#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def fallbackSort_blk_60 : FnMachBlock :=
  { startOff := 1068,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 2064#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def fallbackSort_blkBytes_61 : List (BitVec 8) :=
  [0xa0#8, 0x7d#8, 0x80#8, 0x52#8, 0xff#8, 0x43#8, 0x20#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSort_blk_61 : FnMachBlock :=
  { startOff := 1100,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3ed#16 0 },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 2064#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 } }

private def fallbackSort_blkBytes_62 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x01#8, 0x40#8, 0xf9#8, 0x61#8, 0x03#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xec#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def fallbackSort_blk_62 : FnMachBlock :=
  { startOff := 1136,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 6 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off5cAtomId 0) 0 (.gpr 0#5) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 6 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1b#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fwrite" false) 4 1 }
    ],
    term := some { inst := .b 0xfffffffffffffbb0#64 } }

@[expose] def fallbackSortMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bz__AssertH__fail" false, 1, 0), (.atom fallbackQSort3AtomId 0, 4, 0), (.sym "fprintf" false, 8, 0), (.sym "fwrite" false, 4, 1), (.sym "memcpy" false, 3, 1), (.sym "memset" false, 3, 1), (.sym "stderr" false, 0, 0), (.atom str1_1_off78AtomId 0, 0, 0), (.atom str1_1_off8fAtomId 0, 0, 0), (.atom str1_1_offa7AtomId 0, 0, 0), (.atom str1_1_off5cAtomId 0, 0, 0)],
    blocks := (List.append (List.append [fallbackSort_blk_0, fallbackSort_blk_1, fallbackSort_blk_2, fallbackSort_blk_3, fallbackSort_blk_4, fallbackSort_blk_5, fallbackSort_blk_6, fallbackSort_blk_7, fallbackSort_blk_8, fallbackSort_blk_9, fallbackSort_blk_10, fallbackSort_blk_11, fallbackSort_blk_12, fallbackSort_blk_13, fallbackSort_blk_14] [fallbackSort_blk_15, fallbackSort_blk_16, fallbackSort_blk_17, fallbackSort_blk_18, fallbackSort_blk_19, fallbackSort_blk_20, fallbackSort_blk_21, fallbackSort_blk_22, fallbackSort_blk_23, fallbackSort_blk_24, fallbackSort_blk_25, fallbackSort_blk_26, fallbackSort_blk_27, fallbackSort_blk_28, fallbackSort_blk_29, fallbackSort_blk_30]) (List.append [fallbackSort_blk_31, fallbackSort_blk_32, fallbackSort_blk_33, fallbackSort_blk_34, fallbackSort_blk_35, fallbackSort_blk_36, fallbackSort_blk_37, fallbackSort_blk_38, fallbackSort_blk_39, fallbackSort_blk_40, fallbackSort_blk_41, fallbackSort_blk_42, fallbackSort_blk_43, fallbackSort_blk_44, fallbackSort_blk_45, fallbackSort_blk_46] [fallbackSort_blk_47, fallbackSort_blk_48, fallbackSort_blk_49, fallbackSort_blk_50, fallbackSort_blk_51, fallbackSort_blk_52, fallbackSort_blk_53, fallbackSort_blk_54, fallbackSort_blk_55, fallbackSort_blk_56, fallbackSort_blk_57, fallbackSort_blk_58, fallbackSort_blk_59, fallbackSort_blk_60, fallbackSort_blk_61, fallbackSort_blk_62])) }

@[expose] def fallbackSort_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 22#5, .entrySp (-1132)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 22#5, .entrySp (-1132)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 22#5, .entrySp (-1132)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 10#5, .entrySp (-1128)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 9#5, .entrySp (-1132)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 9#5, .entrySp (-1132)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def fallbackSort_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 16#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 16#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 16#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 23#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false }
]

@[expose] def fallbackSort_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 25#5, .i64), (.gpr 13#5, .i64), (.gpr 23#5, .i64), (.gpr 12#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 11#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 23#5, .i64), (.gpr 11#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 27#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 16#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64)], hasFlags := false }
]

@[expose] def fallbackSort_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 16#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 16#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 9#5, .entrySp (-2156)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 9#5, .entrySp (-2156)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.gpr 9#5, .entrySp (-2156)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64)], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-2160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def fallbackSortHints : FnHints :=
  { layout := {
      frameSize := 2160,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 2064, .slot 0 2064 8, .slot 1 2072 8, .slot 2 2080 8, .slot 3 2088 8, .slot 4 2096 8, .slot 5 2104 8, .slot 6 2112 8, .slot 7 2120 8, .slot 8 2128 8, .slot 9 2136 8, .slot 10 2144 8, .slot 11 2152 8] },
    blockIns := (List.append (List.append fallbackSort_blockIns_c0 fallbackSort_blockIns_c1) (List.append fallbackSort_blockIns_c2 fallbackSort_blockIns_c3)),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4)
@[expose] def fallbackSort_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .pure .trunc64to32 [2],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 6],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure .trunc64to32 [9],  -- %14
      .pure (.const32 0x4#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure (.allocaAddr 0 0) [],  -- %18
      .pure .trunc64to32 [14],  -- %19
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [12],  -- %20
      .pure .zext32to64 [13]  -- %21
    ],
    term := .condBr (.flags .GE 4) 62 [1, 10, 12, 8] 1 [0, 10, 12, 8] }

-- Block 1 (%0=x21, %1=x19, %2=x23, %3=x20)
@[expose] def fallbackSort_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const32 0x404#32) [],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [8],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.allocaAddr 0 1028) [],  -- %11
      .pure .zext32to64 [5],  -- %12
      .pure .zext32to64 [5],  -- %13
      .call 5 [2, 1, 0] 1,  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure .zext32to64 [8],  -- %19
      .pure .zext32to64 [9]  -- %20
    ],
    term := .condBr (.flags .LT 2) 4 [20, 18, 19, 17, 1] 2 [0, 19, 20, 18, 17] }

-- Block 2 (%0=x24, %1=x19, %2=x21, %3=x23, %4=x20)
@[expose] def fallbackSort_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6]  -- %8
    ],
    term := .jump 3 [0, 2, 6, 5, 7, 4, 8] }

-- Block 3 (%0=x9, %1=x8, %2=x21, %3=x23, %4=x19, %5=x20, %6=x24)
@[expose] def fallbackSort_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .B8 false false 8,  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .sub64 [9, 0],  -- %11
      .pure .subFlags64 [10, 1],  -- %12
      .pure (.allocaAddr 0 1028) [],  -- %13
      .pure .zext32to64 [4],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [2, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .add32 [1, 0],  -- %19
      .pure (.allocaAddr 0 1028) [],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [2, 0],  -- %23
      .store .W32 0 4  -- effect
    ],
    term := .condBr (.flags .NE 11) 3 [15, 12, 21, 20, 19, 18, 17] 4 [21, 20, 19, 18, 17] }

-- Block 4 (%0=x21, %1=x23, %2=x19, %3=x20, %4=x24)
@[expose] def fallbackSort_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x400#32) [],  -- %5
      .pure (.allocaAddr 0 4) [],  -- %6
      .pure (.allocaAddr 0 1028) [],  -- %7
      .pure .zext32to64 [2],  -- %8
      .call 4 [2, 1, 0] 1,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x404#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [1, 0],  -- %16
      .pure .zext32to64 [3]  -- %17
    ],
    term := .jump 5 [1, 0, 17, 16, 15, 14, 13] }

-- Block 5 (%0=x8, %1=x9, %2=x21, %3=x23, %4=x19, %5=x20, %6=x24)
@[expose] def fallbackSort_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1032) [],  -- %7
      .pure .add64 [0, 7],  -- %8
      .load .W32 false false 0,  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure (.allocaAddr 0 1032) [],  -- %12
      .pure .add64 [0, 12],  -- %13
      .store .W32 0 2,  -- effect
      .pure (.const64 0x4#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure (.const64 0x400#64) [],  -- %16
      .pure .sub64 [1, 0],  -- %17
      .pure .subFlags64 [2, 1],  -- %18
      .pure .zext32to64 [7]  -- %19
    ],
    term := .condBr (.flags .NE 1) 5 [4, 0, 17, 16, 15, 14, 13] 6 [17, 16, 15, 14, 13] }

-- Block 6 (%0=x21, %1=x23, %2=x19, %3=x20, %4=x24)
@[expose] def fallbackSort_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %5
      .load .W32 false false 0,  -- %6
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure .zext32to64 [4]  -- %11
    ],
    term := .condBr (.flags .LT 1) 10 [11, 10, 0, 8, 7, 9] 7 [9, 8, 7, 11, 10] }

-- Block 7 (%0=x19, %1=x20, %2=x24, %3=x21, %4=x23)
@[expose] def fallbackSort_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [1, 0]  -- %7
    ],
    term := .jump 8 [7, 0, 6, 5, 4, 3] }

-- Block 8 (%0=x19, %1=x8, %2=x20, %3=x24, %4=x21, %5=x23)
@[expose] def fallbackSort_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .load .B8 false false 0,  -- %7
      .pure (.allocaAddr 0 1028) [],  -- %8
      .pure .zext32to64 [1],  -- %9
      .pure (.shl64Imm 2) [0],  -- %10
      .pure .add64 [2, 0],  -- %11
      .load .W32 true true 0,  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .sub64 [1, 0],  -- %14
      .pure (.allocaAddr 0 1028) [],  -- %15
      .pure .zext32to64 [8],  -- %16
      .pure (.shl64Imm 2) [0],  -- %17
      .pure .add64 [2, 0],  -- %18
      .pure .trunc64to32 [4],  -- %19
      .store .W32 1 0,  -- effect
      .pure (.shl64Imm 2) [5],  -- %20
      .pure .add64 [18, 0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .pure .sub64 [21, 0],  -- %25
      .pure .subFlags64 [22, 1]  -- %26
    ],
    term := .condBr (.flags .NE 0) 8 [26, 2, 24, 23, 22, 21] 9 [22, 21, 24, 23, 26] }

-- Block 9 (%0=x21, %1=x23, %2=x20, %3=x24, %4=x19)
@[expose] def fallbackSort_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 11 [4, 3, 2, 1, 0] }

-- Block 10 (%0=x21, %1=x23, %2=x16, %3=x20, %4=x24, %5=x19)
@[expose] def fallbackSort_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x3f#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .addFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .LT 0) 12 [8, 9, 7, 6, 5, 4] 11 [9, 8, 6, 5, 4] }

-- Block 11 (%0=x21, %1=x23, %2=x20, %3=x24, %4=x19)
@[expose] def fallbackSort_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x1f#32) [],  -- %6
      .pure .add32 [1, 0],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure (.csel32 .MI) [7, 0, 3],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.asr32Imm 5) [3],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .zext32to64 [0],  -- %22
      .pure (.ubfm64 62 31) [0],  -- %23
      .pure (.const64 0x4#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .pure .zext32to64 [7],  -- %26
      .call 5 [13, 0, 1] 1,  -- %27
      .pure (.allocaAddr 0 0) [],  -- %28
      .load .W32 false false 0,  -- %29
      .pure .zext32to64 [0]  -- %30
    ],
    term := .jump 12 [29, 30, 0, 28, 27, 26] }

-- Block 12 (%0=x23, %1=x21, %2=x16, %3=x20, %4=x24, %5=x19)
@[expose] def fallbackSort_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [1, 0],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 13 [2, 0, 10, 9, 8, 7, 6, 5] }

-- Block 13 (%0=x8, %1=x10, %2=x23, %3=x21, %4=x16, %5=x20, %6=x24, %7=x19)
@[expose] def fallbackSort_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1028) [],  -- %8
      .pure .add64 [0, 8],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0x4#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.const64 0x400#64) [],  -- %13
      .pure .sub64 [1, 0],  -- %14
      .pure .subFlags64 [2, 1],  -- %15
      .pure (.asr32Imm 5) [5],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .shl32 [0, 7],  -- %18
      .pure .sext32to64 [2],  -- %19
      .pure (.shl64Imm 2) [0],  -- %20
      .pure .add64 [18, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .or32 [4, 0],  -- %23
      .pure .sext32to64 [7],  -- %24
      .pure (.shl64Imm 2) [0],  -- %25
      .pure .add64 [23, 0],  -- %26
      .store .W32 0 3  -- effect
    ],
    term := .condBr (.flags .NE 11) 13 [14, 25, 24, 23, 22, 21, 20, 19] 14 [23, 24, 22, 21, 20, 19] }

-- Block 14 (%0=x21, %1=x23, %2=x16, %3=x20, %4=x24, %5=x19)
@[expose] def fallbackSort_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1]  -- %11
    ],
    term := .jump 15 [11, 1, 0, 10, 9, 8, 7, 6] }

-- Block 15 (%0=x21, %1=x8, %2=x9, %3=x23, %4=x16, %5=x20, %6=x24, %7=x19)
@[expose] def fallbackSort_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure (.const32 0x2#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.asr32Imm 5) [3],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .pure .shl32 [0, 5],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [7, 0],  -- %18
      .pure (.asr32Imm 5) [0],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure .shl32 [0, 2],  -- %21
      .pure (.const32 0x40#32) [],  -- %22
      .pure .sub32 [9, 0],  -- %23
      .pure .subFlags32 [10, 1],  -- %24
      .pure .sext32to64 [10],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [23, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure .or32 [0, 12],  -- %29
      .pure .sext32to64 [15],  -- %30
      .pure (.shl64Imm 2) [0],  -- %31
      .pure .add64 [28, 0],  -- %32
      .store .W32 0 3,  -- effect
      .pure .sext32to64 [13],  -- %33
      .pure (.shl64Imm 2) [0],  -- %34
      .pure .add64 [31, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure .bic32 [0, 15],  -- %37
      .pure .sext32to64 [18],  -- %38
      .pure (.shl64Imm 2) [0],  -- %39
      .pure .add64 [36, 0],  -- %40
      .store .W32 0 3,  -- effect
      .pure .zext32to64 [27]  -- %41
    ],
    term := .condBr (.flags .NE 17) 15 [41, 0, 39, 38, 37, 36, 35, 34] 16 [37, 41, 36, 38, 35, 34] }

-- Block 16 (%0=x16, %1=x21, %2=x20, %3=x23, %4=x24, %5=x19)
@[expose] def fallbackSort_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .pure .zext32to64 [2]  -- %9
    ],
    term := .jump 17 [9, 1, 8, 7, 6, 5, 4, 0] }

-- Block 17 (%0=x16, %1=x26, %2=x21, %3=x20, %4=x23, %5=x24, %6=x19, %7=x25)
@[expose] def fallbackSort_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x4#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .GE 0) 49 [10, 9, 8, 7, 6, 5, 4] 18 [9, 4, 7, 8, 10, 6, 5, 11] }

-- Block 18 (%0=x21, %1=x25, %2=x23, %3=x20, %4=x26, %5=x24, %6=x19, %7=x16)
@[expose] def fallbackSort_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .LT 0) 21 [10, 9, 11, 7, 4, 8, 6, 5] 19 [8, 9, 7, 6, 5, 10, 11, 4] }

-- Block 19 (%0=x20, %1=x23, %2=x26, %3=x24, %4=x19, %5=x25, %6=x21, %7=x16)
@[expose] def fallbackSort_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 20 [4, 14, 13, 12, 11, 0, 10, 9, 8, 7] }

-- Block 20 (%0=x8, %1=x20, %2=x23, %3=x26, %4=x24, %5=x9, %6=x19, %7=x25, %8=x21, %9=x16)
@[expose] def fallbackSort_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.lsr32Imm 5) [0],  -- %11
      .pure (.shl64Imm 2) [11],  -- %12
      .pure .add64 [11, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure (.shl64Imm 2) [0],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .sub32 [5, 0],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .lsr32 [3, 0],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .and32 [1, 0],  -- %24
      .pure .andFlags32 [2, 1],  -- %25
      .pure .trunc64to32 [21],  -- %26
      .pure (.asr32Imm 31) [6],  -- %27
      .pure .and32 [1, 0],  -- %28
      .pure .trunc64to32 [23],  -- %29
      .pure .trunc64to32 [29],  -- %30
      .pure (.csel32 .EQ) [1, 0, 5],  -- %31
      .pure (.const64 0x1#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .pure .add32 [5, 13],  -- %34
      .pure .sub64 [30, 1],  -- %35
      .pure .subFlags64 [31, 2],  -- %36
      .pure .sext32to64 [2],  -- %37
      .pure (.shl64Imm 2) [0],  -- %38
      .pure .add64 [32, 0],  -- %39
      .store .W32 0 8,  -- effect
      .pure .zext32to64 [8]  -- %40
    ],
    term := .condBr (.flags .NE 4) 20 [7, 39, 38, 37, 36, 0, 34, 33, 32, 31] 21 [33, 38, 32, 37, 31, 39, 36, 34] }

-- Block 21 (%0=x25, %1=x23, %2=x21, %3=x26, %4=x16, %5=x20, %6=x24, %7=x19)
@[expose] def fallbackSort_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [3],  -- %14
      .pure .zext32to64 [1]  -- %15
    ],
    term := .jump 22 [1, 15, 14, 13, 12, 11, 0, 10, 9, 8] }

-- Block 22 (%0=x22, %1=x25, %2=x23, %3=x21, %4=x26, %5=x16, %6=x27, %7=x20, %8=x24, %9=x19)
@[expose] def fallbackSort_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.asr32Imm 5) [0],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure .shl32 [1, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure .trunc64to32 [17],  -- %18
      .pure (.const32 0x1f#32) [],  -- %19
      .pure .and32 [1, 0],  -- %20
      .pure .andFlags32 [2, 1],  -- %21
      .pure .sext32to64 [10],  -- %22
      .pure (.shl64Imm 2) [0],  -- %23
      .pure .add64 [21, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure .and32 [11, 0],  -- %26
      .pure .zext32to64 [0],  -- %27
      .pure .zext32to64 [10],  -- %28
      .pure .zext32to64 [11],  -- %29
      .pure .zext32to64 [3]  -- %30
    ],
    term := .condBr (.flags .EQ 9) 24 [3, 2, 27, 26, 25, 28, 24, 29, 23, 22, 21] 23 [1, 0, 29, 28, 27, 26, 25, 24, 23, 22, 21] }

-- Block 23 (%0=x9, %1=x8, %2=x25, %3=x23, %4=x21, %5=x26, %6=x16, %7=x27, %8=x20, %9=x24, %10=x19)
@[expose] def fallbackSort_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .zext32to64 [1]  -- %15
    ],
    term := .condBr (.neZero32 1) 22 [0, 13, 12, 11, 10, 9, 8, 7, 6, 5] 24 [14, 15, 11, 10, 9, 12, 8, 13, 7, 6, 5] }

-- Block 24 (%0=x8, %1=x9, %2=x21, %3=x26, %4=x16, %5=x23, %6=x27, %7=x25, %8=x20, %9=x24, %10=x19)
@[expose] def fallbackSort_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10]  -- %11
    ],
    term := .condBr (.eqZero32 0) 30 [10, 9, 8, 7, 5, 4, 6, 3, 2, 1] 25 [10, 6, 9, 4, 8, 7, 5, 3, 1, 2] }

-- Block 25 (%0=x9, %1=x23, %2=x21, %3=x25, %4=x26, %5=x16, %6=x27, %7=x20, %8=x19, %9=x24)
@[expose] def fallbackSort_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .zext32to64 [0]  -- %13
    ],
    term := .jump 26 [13, 12, 0, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 26 (%0=x9, %1=x23, %2=x10, %3=x21, %4=x25, %5=x26, %6=x16, %7=x27, %8=x20, %9=x19, %10=x24)
@[expose] def fallbackSort_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.asr32Imm 5) [0],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x20#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .sext32to64 [3],  -- %16
      .pure (.shl64Imm 2) [0],  -- %17
      .pure .add64 [16, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure (.const32 0x20#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .add32 [7, 0],  -- %27
      .pure .addFlags32 [8, 1],  -- %28
      .pure .zext32to64 [13],  -- %29
      .pure .zext32to64 [4],  -- %30
      .pure .zext32to64 [8]  -- %31
    ],
    term := .condBr (.flags .EQ 3) 26 [2, 30, 1, 28, 27, 26, 25, 24, 23, 22, 21] 27 [0, 30, 28, 27, 26, 25, 24, 23, 22, 21] }

-- Block 27 (%0=x8, %1=x23, %2=x21, %3=x25, %4=x26, %5=x16, %6=x27, %7=x20, %8=x19, %9=x24)
@[expose] def fallbackSort_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure (.asr32Imm 5) [0],  -- %13
      .pure .sext32to64 [0],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [14, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .lsr32 [0, 5],  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure .zext32to64 [7],  -- %20
      .pure .zext32to64 [8]  -- %21
    ],
    term := .condBr (.bitOne64 2 0) 27 [1, 20, 19, 18, 17, 16, 15, 14, 13, 12] 28 [0, 19, 18, 20, 17, 16, 15, 14, 13, 12] }

-- Block 28 (%0=x8, %1=x21, %2=x25, %3=x23, %4=x26, %5=x16, %6=x27, %7=x20, %8=x19, %9=x24)
@[expose] def fallbackSort_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1]  -- %13
    ],
    term := .condBr (.flags .LE 0) 31 [13, 11, 10, 12, 9, 8, 7, 6, 5, 4] 29 [9, 8, 7, 12, 6, 10, 4, 5, 11] }

-- Block 29 (%0=x26, %1=x16, %2=x27, %3=x21, %4=x20, %5=x23, %6=x24, %7=x19, %8=x25)
@[expose] def fallbackSort_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 45 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 30 (%0=x9, %1=x21, %2=x26, %3=x16, %4=x27, %5=x25, %6=x23, %7=x20, %8=x24, %9=x19)
@[expose] def fallbackSort_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure .zext32to64 [3]  -- %16
    ],
    term := .condBr (.flags .GT 1) 45 [14, 13, 12, 15, 9, 10, 8, 7, 11] 31 [0, 11, 10, 15, 14, 13, 12, 9, 7, 8] }

-- Block 31 (%0=x8, %1=x25, %2=x23, %3=x21, %4=x26, %5=x16, %6=x27, %7=x20, %8=x19, %9=x24)
@[expose] def fallbackSort_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x20#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .zext32to64 [0],  -- %22
      .pure .zext32to64 [4],  -- %23
      .pure .zext32to64 [11],  -- %24
      .pure .zext32to64 [9]  -- %25
    ],
    term := .jump 32 [3, 24, 2, 23, 1, 22, 21, 20, 25, 19, 18, 17, 0, 16] }

-- Block 32 (%0=x11, %1=x25, %2=x13, %3=x23, %4=x12, %5=x21, %6=x26, %7=x16, %8=x8, %9=x27, %10=x20, %11=x19, %12=x28, %13=x24)
@[expose] def fallbackSort_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure (.asr32Imm 5) [0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .shl32 [1, 0],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x1f#32) [],  -- %20
      .pure .and32 [1, 0],  -- %21
      .pure .andFlags32 [2, 1],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .sext32to64 [13],  -- %29
      .pure (.shl64Imm 2) [0],  -- %30
      .pure .add64 [27, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure .and32 [17, 3],  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure .zext32to64 [2],  -- %38
      .pure .zext32to64 [13],  -- %39
      .pure .zext32to64 [11],  -- %40
      .pure .zext32to64 [5],  -- %41
      .pure .zext32to64 [16],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure .zext32to64 [15]  -- %44
    ],
    term := .condBr (.flags .EQ 22) 34 [7, 6, 5, 41, 4, 39, 38, 37, 36, 35, 43, 34, 33, 32, 31] 33 [3, 2, 1, 0, 43, 41, 39, 38, 37, 36, 35, 34, 33, 32, 31] }

-- Block 33 (%0=x9, %1=x10, %2=x14, %3=x11, %4=x25, %5=x23, %6=x21, %7=x26, %8=x16, %9=x8, %10=x27, %11=x20, %12=x19, %13=x28, %14=x24)
@[expose] def fallbackSort_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .zext32to64 [1],  -- %22
      .pure .zext32to64 [5]  -- %23
    ],
    term := .condBr (.eqZero32 2) 32 [20, 19, 1, 18, 0, 17, 16, 15, 14, 13, 12, 11, 10, 9] 34 [21, 23, 22, 18, 20, 17, 16, 15, 14, 13, 19, 12, 11, 10, 9] }

-- Block 34 (%0=x14, %1=x9, %2=x10, %3=x23, %4=x11, %5=x21, %6=x26, %7=x16, %8=x8, %9=x27, %10=x25, %11=x20, %12=x19, %13=x28, %14=x24)
@[expose] def fallbackSort_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14]  -- %15
    ],
    term := .condBr (.eqZero32 0) 36 [14, 13, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] 35 [11, 10, 9, 8, 7, 6, 5, 12, 4, 3, 2, 1] }

-- Block 35 (%0=x11, %1=x21, %2=x26, %3=x16, %4=x8, %5=x27, %6=x25, %7=x23, %8=x20, %9=x19, %10=x28, %11=x24)
@[expose] def fallbackSort_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .zext32to64 [0]  -- %15
    ],
    term := .jump 38 [0, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 36 (%0=x9, %1=x10, %2=x23, %3=x21, %4=x26, %5=x16, %6=x8, %7=x27, %8=x25, %9=x20, %10=x19, %11=x28, %12=x24)
@[expose] def fallbackSort_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x20#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.const32 0x20#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure (.asr32Imm 5) [6],  -- %22
      .pure .sext32to64 [0],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [22, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [11],  -- %27
      .pure .zext32to64 [6],  -- %28
      .pure .zext32to64 [10]  -- %29
    ],
    term := .condBr (.eqZero32 3) 36 [2, 1, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] 37 [0, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

-- Block 37 (%0=x22, %1=x23, %2=x21, %3=x26, %4=x16, %5=x8, %6=x27, %7=x25, %8=x20, %9=x19, %10=x28, %11=x24)
@[expose] def fallbackSort_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure (.asr32Imm 5) [0],  -- %15
      .pure .sext32to64 [0],  -- %16
      .pure (.shl64Imm 2) [0],  -- %17
      .pure .add64 [16, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure .lsr32 [0, 5],  -- %20
      .pure .zext32to64 [0],  -- %21
      .pure .zext32to64 [7],  -- %22
      .pure .zext32to64 [8]  -- %23
    ],
    term := .condBr (.bitZero64 2 0) 37 [1, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] 38 [0, 21, 20, 19, 18, 17, 16, 22, 15, 14, 13, 12] }

-- Block 38 (%0=x22, %1=x21, %2=x26, %3=x16, %4=x8, %5=x27, %6=x25, %7=x23, %8=x20, %9=x19, %10=x28, %11=x24)
@[expose] def fallbackSort_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1]  -- %15
    ],
    term := .condBr (.flags .GT 0) 45 [13, 12, 10, 14, 7, 8, 4, 6, 9] 39 [15, 11, 9, 8, 10, 7, 6, 5, 14, 13, 12, 4] }

-- Block 39 (%0=x22, %1=x8, %2=x25, %3=x23, %4=x27, %5=x20, %6=x19, %7=x28, %8=x21, %9=x26, %10=x16, %11=x24)
@[expose] def fallbackSort_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1]  -- %15
    ],
    term := .condBr (.flags .LE 0) 22 [15, 13, 12, 7, 6, 5, 11, 10, 4, 9] 40 [11, 14, 15, 10, 9, 8, 13, 12, 7, 6, 4] }

-- Block 40 (%0=x27, %1=x8, %2=x22, %3=x20, %4=x19, %5=x28, %6=x25, %7=x23, %8=x21, %9=x26, %10=x24)
@[expose] def fallbackSort_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 14],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .add32 [6, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 17],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [18],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .add32 [6, 0],  -- %27
      .pure .zext32to64 [2],  -- %28
      .pure .zext32to64 [12],  -- %29
      .call 1 [11, 7, 1, 0] 0,  -- call (void)
      .pure .trunc64to32 [24],  -- %30
      .pure .sext32to64 [0],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [29, 0],  -- %33
      .pure (.const32 0xffffffff#32) [],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure .zext32to64 [8]  -- %36
    ],
    term := .jump 42 [3, 32, 1, 31, 34, 30, 29, 28, 27, 0, 33, 26] }

-- Block 41 (%0=x28, %1=x22, %2=x8, %3=x19, %4=x9, %5=x25, %6=x23, %7=x21, %8=x26, %9=x27, %10=x20, %11=x24)
@[expose] def fallbackSort_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [0, 1],  -- %16
      .pure .subFlags32 [1, 2],  -- %17
      .pure .zext32to64 [3]  -- %18
    ],
    term := .condBr (.flags .EQ 1) 44 [17, 13, 12, 11, 10, 9, 8, 7, 15] 42 [16, 15, 14, 0, 17, 13, 12, 11, 10, 9, 8, 7] }

-- Block 42 (%0=x8, %1=x19, %2=x9, %3=x28, %4=x22, %5=x25, %6=x23, %7=x21, %8=x26, %9=x27, %10=x20, %11=x24)
@[expose] def fallbackSort_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 false false 13,  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 2) [0],  -- %16
      .pure .add64 [15, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .sub32 [0, 1],  -- %20
      .pure .subFlags32 [1, 2],  -- %21
      .pure .zext32to64 [3]  -- %22
    ],
    term := .condBr (.flags .EQ 1) 41 [19, 18, 9, 21, 20, 17, 16, 15, 14, 13, 12, 11] 43 [19, 17, 16, 0, 18, 9, 21, 15, 14, 13, 12, 11] }

-- Block 43 (%0=x28, %1=x25, %2=x23, %3=x10, %4=x22, %5=x8, %6=x19, %7=x21, %8=x26, %9=x27, %10=x20, %11=x24)
@[expose] def fallbackSort_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.asr32Imm 5) [0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .shl32 [1, 0],  -- %16
      .pure .sext32to64 [3],  -- %17
      .pure (.shl64Imm 2) [0],  -- %18
      .pure .add64 [16, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .or32 [0, 4],  -- %21
      .pure .sext32to64 [8],  -- %22
      .pure (.shl64Imm 2) [0],  -- %23
      .pure .add64 [21, 0],  -- %24
      .store .W32 0 3,  -- effect
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [22],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 41 [28, 24, 23, 22, 0, 27, 26, 21, 20, 19, 18, 17] }

-- Block 44 (%0=x22, %1=x25, %2=x23, %3=x21, %4=x26, %5=x27, %6=x20, %7=x24, %8=x19)
@[expose] def fallbackSort_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .jump 22 [11, 10, 9, 8, 7, 0, 6, 5, 4, 3] }

-- Block 45 (%0=x26, %1=x16, %2=x27, %3=x21, %4=x20, %5=x23, %6=x24, %7=x19, %8=x25)
@[expose] def fallbackSort_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure (.shl32Imm 1) [0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure (.const32 0x4#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .subFlags32 [2, 1],  -- %14
      .pure .zext32to64 [4],  -- %15
      .pure .zext32to64 [5]  -- %16
    ],
    term := .condBr (.flags .GE 2) 51 [14, 1, 13, 12, 11, 10, 9, 8] 46 [0, 13, 14, 15, 12, 10, 9, 11, 8] }

-- Block 46 (%0=x26, %1=x21, %2=x27, %3=x16, %4=x20, %5=x24, %6=x19, %7=x23, %8=x25)
@[expose] def fallbackSort_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1]  -- %12
    ],
    term := .condBr (.flags .GT 0) 54 [11, 8, 7, 6] 47 [10, 9, 12, 11, 8, 5, 7, 6, 4] }

-- Block 47 (%0=x27, %1=x16, %2=x26, %3=x21, %4=x20, %5=x23, %6=x24, %7=x19, %8=x25)
@[expose] def fallbackSort_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8]  -- %9
    ],
    term := .condBr (.neZero32 0) 17 [8, 7, 6, 5, 4, 3, 2, 1] 48 [6, 5, 3, 2] }

-- Block 48 (%0=x21, %1=x20, %2=x24, %3=x19)
@[expose] def fallbackSort_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 54 [3, 2, 1, 0] }

-- Block 49 (%0=x26, %1=x21, %2=x20, %3=x23, %4=x24, %5=x19, %6=x25)
@[expose] def fallbackSort_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %7
      .pure (.symAddr 6 0) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .zext32to64 [0],  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .undef64,  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .call 2 [9, 11, 5, 4, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure .zext32to64 [4],  -- %25
      .pure .zext32to64 [5]  -- %26
    ],
    term := .condBr (.flags .GE 2) 19 [24, 23, 26, 22, 21, 20, 25, 1] 50 [20, 23, 25, 26, 0, 24, 22, 21] }

-- Block 50 (%0=x25, %1=x23, %2=x21, %3=x26, %4=x16, %5=x20, %6=x24, %7=x19)
@[expose] def fallbackSort_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 21 [7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 51 (%0=x27, %1=x26, %2=x21, %3=x20, %4=x23, %5=x24, %6=x19, %7=x25)
@[expose] def fallbackSort_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 8 0) [],  -- %8
      .pure (.symAddr 6 0) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0],  -- %14
      .undef64,  -- %15
      .undef64,  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64,  -- %19
      .call 2 [9, 11, 5, 4, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure .zext32to64 [4]  -- %26
    ],
    term := .condBr (.flags .GT 1) 53 [24, 23, 21, 20] 52 [26, 0, 25, 24, 23, 22, 21, 20, 19] }

-- Block 52 (%0=x27, %1=x16, %2=x26, %3=x21, %4=x20, %5=x23, %6=x24, %7=x19, %8=x25)
@[expose] def fallbackSort_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8]  -- %9
    ],
    term := .condBr (.neZero32 0) 17 [8, 7, 6, 5, 4, 3, 2, 1] 53 [6, 5, 3, 2] }

-- Block 53 (%0=x21, %1=x20, %2=x24, %3=x19)
@[expose] def fallbackSort_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 9 0) [],  -- %4
      .pure (.symAddr 6 0) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const32 0x21#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [1],  -- %9
      .pure .zext32to64 [1],  -- %10
      .call 3 [6, 1, 0, 4] 1  -- %11
    ],
    term := .jump 54 [11, 10, 9, 8] }

-- Block 54 (%0=x21, %1=x20, %2=x24, %3=x19)
@[expose] def fallbackSort_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .LT 0) 60 [] 55 [6, 5, 4] }

-- Block 55 (%0=x20, %1=x24, %2=x19)
@[expose] def fallbackSort_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [1, 0]  -- %8
    ],
    term := .jump 56 [0, 8, 3, 7, 6] }

-- Block 56 (%0=x10, %1=x20, %2=x8, %3=x24, %4=x19)
@[expose] def fallbackSort_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [4]  -- %5
    ],
    term := .jump 57 [0, 4, 3, 2, 1] }

-- Block 57 (%0=x10, %1=x20, %2=x8, %3=x24, %4=x19)
@[expose] def fallbackSort_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %5
      .pure (.shl64Imm 2) [5],  -- %6
      .pure .add64 [1, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const64 0x1#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .zext32to64 [2]  -- %11
    ],
    term := .condBr (.eqZero32 3) 57 [1, 10, 9, 8, 7] 58 [1, 10, 9, 0, 8, 7] }

-- Block 58 (%0=x10, %1=x20, %2=x8, %3=x11, %4=x24, %5=x19)
@[expose] def fallbackSort_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %6
      .pure (.shl64Imm 2) [6],  -- %7
      .pure .add64 [1, 0],  -- %8
      .pure (.shl64Imm 2) [6],  -- %9
      .pure .add64 [8, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .add64 [10, 0],  -- %13
      .pure .trunc64to32 [10],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .sub64 [3, 12],  -- %17
      .pure .subFlags64 [4, 13],  -- %18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .sub64 [19, 0],  -- %20
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %21
      .pure .add64 [13, 0],  -- %22
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [11],  -- %23
      .pure .add64 [18, 0],  -- %24
      .pure .trunc64to32 [4],  -- %25
      .store .B8 1 0  -- effect
    ],
    term := .condBr (.flags .NE 7) 56 [5, 24, 12, 21, 20] 59 [5] }

-- Block 59 (%0=x10)
@[expose] def fallbackSort_ir_59 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x100#64) [],  -- %1
      .pure .sub64 [1, 0],  -- %2
      .pure .subFlags64 [2, 1]  -- %3
    ],
    term := .condBr (.flags .GE 0) 61 [] 60 [] }

-- Block 60 (no params)
@[expose] def fallbackSort_ir_60 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 61 (no params)
@[expose] def fallbackSort_ir_61 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x3ed#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .tailCall 0 [0] }

-- Block 62 (%0=x21, %1=x19, %2=x23, %3=x20)
@[expose] def fallbackSort_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 10 0) [],  -- %4
      .pure (.symAddr 6 0) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const32 0x1b#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [1],  -- %9
      .pure .zext32to64 [1],  -- %10
      .call 3 [6, 1, 0, 4] 1  -- %11
    ],
    term := .jump 1 [11, 10, 9, 8] }

@[expose] def fallbackSortIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [2064],
    blocks := (List.append (List.append [fallbackSort_ir_0, fallbackSort_ir_1, fallbackSort_ir_2, fallbackSort_ir_3, fallbackSort_ir_4, fallbackSort_ir_5, fallbackSort_ir_6, fallbackSort_ir_7, fallbackSort_ir_8, fallbackSort_ir_9, fallbackSort_ir_10, fallbackSort_ir_11, fallbackSort_ir_12, fallbackSort_ir_13, fallbackSort_ir_14] [fallbackSort_ir_15, fallbackSort_ir_16, fallbackSort_ir_17, fallbackSort_ir_18, fallbackSort_ir_19, fallbackSort_ir_20, fallbackSort_ir_21, fallbackSort_ir_22, fallbackSort_ir_23, fallbackSort_ir_24, fallbackSort_ir_25, fallbackSort_ir_26, fallbackSort_ir_27, fallbackSort_ir_28, fallbackSort_ir_29, fallbackSort_ir_30]) (List.append [fallbackSort_ir_31, fallbackSort_ir_32, fallbackSort_ir_33, fallbackSort_ir_34, fallbackSort_ir_35, fallbackSort_ir_36, fallbackSort_ir_37, fallbackSort_ir_38, fallbackSort_ir_39, fallbackSort_ir_40, fallbackSort_ir_41, fallbackSort_ir_42, fallbackSort_ir_43, fallbackSort_ir_44, fallbackSort_ir_45, fallbackSort_ir_46] [fallbackSort_ir_47, fallbackSort_ir_48, fallbackSort_ir_49, fallbackSort_ir_50, fallbackSort_ir_51, fallbackSort_ir_52, fallbackSort_ir_53, fallbackSort_ir_54, fallbackSort_ir_55, fallbackSort_ir_56, fallbackSort_ir_57, fallbackSort_ir_58, fallbackSort_ir_59, fallbackSort_ir_60, fallbackSort_ir_61, fallbackSort_ir_62])) }

private def fallbackSortBlockOffs : List Nat := (List.append (List.append [0, 60, 92, 100, 124, 152, 176, 188, 196, 228, 232, 240, 284, 296, 332] [340, 400, 408, 416, 424, 432, 484, 492, 520, 528, 532, 536, 564, 584, 592, 596]) (List.append [608, 624, 660, 672, 676, 684, 708, 728, 736, 744, 788, 800, 816, 844, 852, 864] [872, 876, 880, 916, 920, 956, 960, 988, 996, 1008, 1012, 1024, 1060, 1068, 1100, 1136]))

private def fallbackSortChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], fallbackSort_blkBytes_0), ([], fallbackSort_blkBytes_1), ([], fallbackSort_blkBytes_2), ([], fallbackSort_blkBytes_3), ([], fallbackSort_blkBytes_4), ([], fallbackSort_blkBytes_5), ([], fallbackSort_blkBytes_6), ([], fallbackSort_blkBytes_7), ([], fallbackSort_blkBytes_8), ([], fallbackSort_blkBytes_9), ([], fallbackSort_blkBytes_10), ([], fallbackSort_blkBytes_11), ([], fallbackSort_blkBytes_12), ([], fallbackSort_blkBytes_13), ([], fallbackSort_blkBytes_14)] [([], fallbackSort_blkBytes_15), ([], fallbackSort_blkBytes_16), ([], fallbackSort_blkBytes_17), ([], fallbackSort_blkBytes_18), ([], fallbackSort_blkBytes_19), ([], fallbackSort_blkBytes_20), ([], fallbackSort_blkBytes_21), ([], fallbackSort_blkBytes_22), ([], fallbackSort_blkBytes_23), ([], fallbackSort_blkBytes_24), ([], fallbackSort_blkBytes_25), ([], fallbackSort_blkBytes_26), ([], fallbackSort_blkBytes_27), ([], fallbackSort_blkBytes_28), ([], fallbackSort_blkBytes_29), ([], fallbackSort_blkBytes_30)]) (List.append [([], fallbackSort_blkBytes_31), ([], fallbackSort_blkBytes_32), ([], fallbackSort_blkBytes_33), ([], fallbackSort_blkBytes_34), ([], fallbackSort_blkBytes_35), ([], fallbackSort_blkBytes_36), ([], fallbackSort_blkBytes_37), ([], fallbackSort_blkBytes_38), ([], fallbackSort_blkBytes_39), ([], fallbackSort_blkBytes_40), ([], fallbackSort_blkBytes_41), ([], fallbackSort_blkBytes_42), ([], fallbackSort_blkBytes_43), ([], fallbackSort_blkBytes_44), ([], fallbackSort_blkBytes_45), ([], fallbackSort_blkBytes_46)] [([], fallbackSort_blkBytes_47), ([], fallbackSort_blkBytes_48), ([], fallbackSort_blkBytes_49), ([], fallbackSort_blkBytes_50), ([], fallbackSort_blkBytes_51), ([], fallbackSort_blkBytes_52), ([], fallbackSort_blkBytes_53), ([], fallbackSort_blkBytes_54), ([], fallbackSort_blkBytes_55), ([], fallbackSort_blkBytes_56), ([], fallbackSort_blkBytes_57), ([], fallbackSort_blkBytes_58), ([], fallbackSort_blkBytes_59), ([], fallbackSort_blkBytes_60), ([], fallbackSort_blkBytes_61), ([], fallbackSort_blkBytes_62)]))

private def fallbackSortTail : List (BitVec 8) := []

private theorem fallbackSort_meta_ok :
    checkFnCertMeta fallbackSortAtom fallbackSortMachCFG fallbackSortHints fallbackSortIR fallbackSortChunks fallbackSortTail fallbackSortBlockOffs = true := by
  decide +kernel

private theorem fallbackSort_blk0_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_0 fallbackSort_blk_0 = true := by
  decide +kernel
private theorem fallbackSort_blk0_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 0 fallbackSort_blk_0 == some fallbackSort_ir_0) = true := by
  decide +kernel
private theorem fallbackSort_blk1_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_1 fallbackSort_blk_1 = true := by
  decide +kernel
private theorem fallbackSort_blk1_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 1 fallbackSort_blk_1 == some fallbackSort_ir_1) = true := by
  decide +kernel
private theorem fallbackSort_blk2_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_2 fallbackSort_blk_2 = true := by
  decide +kernel
private theorem fallbackSort_blk2_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 2 fallbackSort_blk_2 == some fallbackSort_ir_2) = true := by
  decide +kernel
private theorem fallbackSort_blk3_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_3 fallbackSort_blk_3 = true := by
  decide +kernel
private theorem fallbackSort_blk3_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 3 fallbackSort_blk_3 == some fallbackSort_ir_3) = true := by
  decide +kernel
private theorem fallbackSort_blk4_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_4 fallbackSort_blk_4 = true := by
  decide +kernel
private theorem fallbackSort_blk4_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 4 fallbackSort_blk_4 == some fallbackSort_ir_4) = true := by
  decide +kernel
private theorem fallbackSort_blk5_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_5 fallbackSort_blk_5 = true := by
  decide +kernel
private theorem fallbackSort_blk5_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 5 fallbackSort_blk_5 == some fallbackSort_ir_5) = true := by
  decide +kernel
private theorem fallbackSort_blk6_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_6 fallbackSort_blk_6 = true := by
  decide +kernel
private theorem fallbackSort_blk6_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 6 fallbackSort_blk_6 == some fallbackSort_ir_6) = true := by
  decide +kernel
private theorem fallbackSort_blk7_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_7 fallbackSort_blk_7 = true := by
  decide +kernel
private theorem fallbackSort_blk7_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 7 fallbackSort_blk_7 == some fallbackSort_ir_7) = true := by
  decide +kernel
private theorem fallbackSort_blk8_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_8 fallbackSort_blk_8 = true := by
  decide +kernel
private theorem fallbackSort_blk8_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 8 fallbackSort_blk_8 == some fallbackSort_ir_8) = true := by
  decide +kernel
private theorem fallbackSort_blk9_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_9 fallbackSort_blk_9 = true := by
  decide +kernel
private theorem fallbackSort_blk9_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 9 fallbackSort_blk_9 == some fallbackSort_ir_9) = true := by
  decide +kernel
private theorem fallbackSort_blk10_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_10 fallbackSort_blk_10 = true := by
  decide +kernel
private theorem fallbackSort_blk10_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 10 fallbackSort_blk_10 == some fallbackSort_ir_10) = true := by
  decide +kernel
private theorem fallbackSort_blk11_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_11 fallbackSort_blk_11 = true := by
  decide +kernel
private theorem fallbackSort_blk11_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 11 fallbackSort_blk_11 == some fallbackSort_ir_11) = true := by
  decide +kernel
private theorem fallbackSort_blk12_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_12 fallbackSort_blk_12 = true := by
  decide +kernel
private theorem fallbackSort_blk12_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 12 fallbackSort_blk_12 == some fallbackSort_ir_12) = true := by
  decide +kernel
private theorem fallbackSort_blk13_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_13 fallbackSort_blk_13 = true := by
  decide +kernel
private theorem fallbackSort_blk13_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 13 fallbackSort_blk_13 == some fallbackSort_ir_13) = true := by
  decide +kernel
private theorem fallbackSort_blk14_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_14 fallbackSort_blk_14 = true := by
  decide +kernel
private theorem fallbackSort_blk14_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 14 fallbackSort_blk_14 == some fallbackSort_ir_14) = true := by
  decide +kernel
private theorem fallbackSort_blk15_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_15 fallbackSort_blk_15 = true := by
  decide +kernel
private theorem fallbackSort_blk15_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 15 fallbackSort_blk_15 == some fallbackSort_ir_15) = true := by
  decide +kernel
private theorem fallbackSort_blk16_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_16 fallbackSort_blk_16 = true := by
  decide +kernel
private theorem fallbackSort_blk16_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 16 fallbackSort_blk_16 == some fallbackSort_ir_16) = true := by
  decide +kernel
private theorem fallbackSort_blk17_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_17 fallbackSort_blk_17 = true := by
  decide +kernel
private theorem fallbackSort_blk17_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 17 fallbackSort_blk_17 == some fallbackSort_ir_17) = true := by
  decide +kernel
private theorem fallbackSort_blk18_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_18 fallbackSort_blk_18 = true := by
  decide +kernel
private theorem fallbackSort_blk18_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 18 fallbackSort_blk_18 == some fallbackSort_ir_18) = true := by
  decide +kernel
private theorem fallbackSort_blk19_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_19 fallbackSort_blk_19 = true := by
  decide +kernel
private theorem fallbackSort_blk19_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 19 fallbackSort_blk_19 == some fallbackSort_ir_19) = true := by
  decide +kernel
private theorem fallbackSort_blk20_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_20 fallbackSort_blk_20 = true := by
  decide +kernel
private theorem fallbackSort_blk20_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 20 fallbackSort_blk_20 == some fallbackSort_ir_20) = true := by
  decide +kernel
private theorem fallbackSort_blk21_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_21 fallbackSort_blk_21 = true := by
  decide +kernel
private theorem fallbackSort_blk21_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 21 fallbackSort_blk_21 == some fallbackSort_ir_21) = true := by
  decide +kernel
private theorem fallbackSort_blk22_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_22 fallbackSort_blk_22 = true := by
  decide +kernel
private theorem fallbackSort_blk22_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 22 fallbackSort_blk_22 == some fallbackSort_ir_22) = true := by
  decide +kernel
private theorem fallbackSort_blk23_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_23 fallbackSort_blk_23 = true := by
  decide +kernel
private theorem fallbackSort_blk23_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 23 fallbackSort_blk_23 == some fallbackSort_ir_23) = true := by
  decide +kernel
private theorem fallbackSort_blk24_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_24 fallbackSort_blk_24 = true := by
  decide +kernel
private theorem fallbackSort_blk24_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 24 fallbackSort_blk_24 == some fallbackSort_ir_24) = true := by
  decide +kernel
private theorem fallbackSort_blk25_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_25 fallbackSort_blk_25 = true := by
  decide +kernel
private theorem fallbackSort_blk25_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 25 fallbackSort_blk_25 == some fallbackSort_ir_25) = true := by
  decide +kernel
private theorem fallbackSort_blk26_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_26 fallbackSort_blk_26 = true := by
  decide +kernel
private theorem fallbackSort_blk26_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 26 fallbackSort_blk_26 == some fallbackSort_ir_26) = true := by
  decide +kernel
private theorem fallbackSort_blk27_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_27 fallbackSort_blk_27 = true := by
  decide +kernel
private theorem fallbackSort_blk27_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 27 fallbackSort_blk_27 == some fallbackSort_ir_27) = true := by
  decide +kernel
private theorem fallbackSort_blk28_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_28 fallbackSort_blk_28 = true := by
  decide +kernel
private theorem fallbackSort_blk28_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 28 fallbackSort_blk_28 == some fallbackSort_ir_28) = true := by
  decide +kernel
private theorem fallbackSort_blk29_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_29 fallbackSort_blk_29 = true := by
  decide +kernel
private theorem fallbackSort_blk29_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 29 fallbackSort_blk_29 == some fallbackSort_ir_29) = true := by
  decide +kernel
private theorem fallbackSort_blk30_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_30 fallbackSort_blk_30 = true := by
  decide +kernel
private theorem fallbackSort_blk30_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 30 fallbackSort_blk_30 == some fallbackSort_ir_30) = true := by
  decide +kernel
private theorem fallbackSort_blk31_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_31 fallbackSort_blk_31 = true := by
  decide +kernel
private theorem fallbackSort_blk31_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 31 fallbackSort_blk_31 == some fallbackSort_ir_31) = true := by
  decide +kernel
private theorem fallbackSort_blk32_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_32 fallbackSort_blk_32 = true := by
  decide +kernel
private theorem fallbackSort_blk32_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 32 fallbackSort_blk_32 == some fallbackSort_ir_32) = true := by
  decide +kernel
private theorem fallbackSort_blk33_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_33 fallbackSort_blk_33 = true := by
  decide +kernel
private theorem fallbackSort_blk33_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 33 fallbackSort_blk_33 == some fallbackSort_ir_33) = true := by
  decide +kernel
private theorem fallbackSort_blk34_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_34 fallbackSort_blk_34 = true := by
  decide +kernel
private theorem fallbackSort_blk34_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 34 fallbackSort_blk_34 == some fallbackSort_ir_34) = true := by
  decide +kernel
private theorem fallbackSort_blk35_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_35 fallbackSort_blk_35 = true := by
  decide +kernel
private theorem fallbackSort_blk35_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 35 fallbackSort_blk_35 == some fallbackSort_ir_35) = true := by
  decide +kernel
private theorem fallbackSort_blk36_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_36 fallbackSort_blk_36 = true := by
  decide +kernel
private theorem fallbackSort_blk36_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 36 fallbackSort_blk_36 == some fallbackSort_ir_36) = true := by
  decide +kernel
private theorem fallbackSort_blk37_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_37 fallbackSort_blk_37 = true := by
  decide +kernel
private theorem fallbackSort_blk37_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 37 fallbackSort_blk_37 == some fallbackSort_ir_37) = true := by
  decide +kernel
private theorem fallbackSort_blk38_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_38 fallbackSort_blk_38 = true := by
  decide +kernel
private theorem fallbackSort_blk38_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 38 fallbackSort_blk_38 == some fallbackSort_ir_38) = true := by
  decide +kernel
private theorem fallbackSort_blk39_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_39 fallbackSort_blk_39 = true := by
  decide +kernel
private theorem fallbackSort_blk39_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 39 fallbackSort_blk_39 == some fallbackSort_ir_39) = true := by
  decide +kernel
private theorem fallbackSort_blk40_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_40 fallbackSort_blk_40 = true := by
  decide +kernel
private theorem fallbackSort_blk40_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 40 fallbackSort_blk_40 == some fallbackSort_ir_40) = true := by
  decide +kernel
private theorem fallbackSort_blk41_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_41 fallbackSort_blk_41 = true := by
  decide +kernel
private theorem fallbackSort_blk41_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 41 fallbackSort_blk_41 == some fallbackSort_ir_41) = true := by
  decide +kernel
private theorem fallbackSort_blk42_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_42 fallbackSort_blk_42 = true := by
  decide +kernel
private theorem fallbackSort_blk42_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 42 fallbackSort_blk_42 == some fallbackSort_ir_42) = true := by
  decide +kernel
private theorem fallbackSort_blk43_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_43 fallbackSort_blk_43 = true := by
  decide +kernel
private theorem fallbackSort_blk43_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 43 fallbackSort_blk_43 == some fallbackSort_ir_43) = true := by
  decide +kernel
private theorem fallbackSort_blk44_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_44 fallbackSort_blk_44 = true := by
  decide +kernel
private theorem fallbackSort_blk44_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 44 fallbackSort_blk_44 == some fallbackSort_ir_44) = true := by
  decide +kernel
private theorem fallbackSort_blk45_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_45 fallbackSort_blk_45 = true := by
  decide +kernel
private theorem fallbackSort_blk45_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 45 fallbackSort_blk_45 == some fallbackSort_ir_45) = true := by
  decide +kernel
private theorem fallbackSort_blk46_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_46 fallbackSort_blk_46 = true := by
  decide +kernel
private theorem fallbackSort_blk46_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 46 fallbackSort_blk_46 == some fallbackSort_ir_46) = true := by
  decide +kernel
private theorem fallbackSort_blk47_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_47 fallbackSort_blk_47 = true := by
  decide +kernel
private theorem fallbackSort_blk47_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 47 fallbackSort_blk_47 == some fallbackSort_ir_47) = true := by
  decide +kernel
private theorem fallbackSort_blk48_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_48 fallbackSort_blk_48 = true := by
  decide +kernel
private theorem fallbackSort_blk48_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 48 fallbackSort_blk_48 == some fallbackSort_ir_48) = true := by
  decide +kernel
private theorem fallbackSort_blk49_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_49 fallbackSort_blk_49 = true := by
  decide +kernel
private theorem fallbackSort_blk49_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 49 fallbackSort_blk_49 == some fallbackSort_ir_49) = true := by
  decide +kernel
private theorem fallbackSort_blk50_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_50 fallbackSort_blk_50 = true := by
  decide +kernel
private theorem fallbackSort_blk50_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 50 fallbackSort_blk_50 == some fallbackSort_ir_50) = true := by
  decide +kernel
private theorem fallbackSort_blk51_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_51 fallbackSort_blk_51 = true := by
  decide +kernel
private theorem fallbackSort_blk51_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 51 fallbackSort_blk_51 == some fallbackSort_ir_51) = true := by
  decide +kernel
private theorem fallbackSort_blk52_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_52 fallbackSort_blk_52 = true := by
  decide +kernel
private theorem fallbackSort_blk52_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 52 fallbackSort_blk_52 == some fallbackSort_ir_52) = true := by
  decide +kernel
private theorem fallbackSort_blk53_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_53 fallbackSort_blk_53 = true := by
  decide +kernel
private theorem fallbackSort_blk53_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 53 fallbackSort_blk_53 == some fallbackSort_ir_53) = true := by
  decide +kernel
private theorem fallbackSort_blk54_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_54 fallbackSort_blk_54 = true := by
  decide +kernel
private theorem fallbackSort_blk54_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 54 fallbackSort_blk_54 == some fallbackSort_ir_54) = true := by
  decide +kernel
private theorem fallbackSort_blk55_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_55 fallbackSort_blk_55 = true := by
  decide +kernel
private theorem fallbackSort_blk55_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 55 fallbackSort_blk_55 == some fallbackSort_ir_55) = true := by
  decide +kernel
private theorem fallbackSort_blk56_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_56 fallbackSort_blk_56 = true := by
  decide +kernel
private theorem fallbackSort_blk56_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 56 fallbackSort_blk_56 == some fallbackSort_ir_56) = true := by
  decide +kernel
private theorem fallbackSort_blk57_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_57 fallbackSort_blk_57 = true := by
  decide +kernel
private theorem fallbackSort_blk57_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 57 fallbackSort_blk_57 == some fallbackSort_ir_57) = true := by
  decide +kernel
private theorem fallbackSort_blk58_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_58 fallbackSort_blk_58 = true := by
  decide +kernel
private theorem fallbackSort_blk58_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 58 fallbackSort_blk_58 == some fallbackSort_ir_58) = true := by
  decide +kernel
private theorem fallbackSort_blk59_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_59 fallbackSort_blk_59 = true := by
  decide +kernel
private theorem fallbackSort_blk59_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 59 fallbackSort_blk_59 == some fallbackSort_ir_59) = true := by
  decide +kernel
private theorem fallbackSort_blk60_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_60 fallbackSort_blk_60 = true := by
  decide +kernel
private theorem fallbackSort_blk60_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 60 fallbackSort_blk_60 == some fallbackSort_ir_60) = true := by
  decide +kernel
private theorem fallbackSort_blk61_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_61 fallbackSort_blk_61 = true := by
  decide +kernel
private theorem fallbackSort_blk61_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 61 fallbackSort_blk_61 == some fallbackSort_ir_61) = true := by
  decide +kernel
private theorem fallbackSort_blk62_mach :
    checkFnMachBlockBytes fallbackSortAtom.relocs fallbackSort_blkBytes_62 fallbackSort_blk_62 = true := by
  decide +kernel
private theorem fallbackSort_blk62_lift :
    (liftFnBlockFast fallbackSortBlockOffs fallbackSortHints 62 fallbackSort_blk_62 == some fallbackSort_ir_62) = true := by
  decide +kernel

theorem fallbackSort_decompiled :
    checkFnDecompiled fallbackSortAtom fallbackSortMachCFG fallbackSortHints fallbackSortIR = true :=
  checkFnDecompiled_of_perBlock fallbackSortChunks fallbackSortTail fallbackSortBlockOffs fallbackSort_meta_ok
    (ListForall2.append (ListForall2.append (.cons fallbackSort_blk0_mach (.cons fallbackSort_blk1_mach (.cons fallbackSort_blk2_mach (.cons fallbackSort_blk3_mach (.cons fallbackSort_blk4_mach (.cons fallbackSort_blk5_mach (.cons fallbackSort_blk6_mach (.cons fallbackSort_blk7_mach (.cons fallbackSort_blk8_mach (.cons fallbackSort_blk9_mach (.cons fallbackSort_blk10_mach (.cons fallbackSort_blk11_mach (.cons fallbackSort_blk12_mach (.cons fallbackSort_blk13_mach (.cons fallbackSort_blk14_mach .nil))))))))))))))) (.cons fallbackSort_blk15_mach (.cons fallbackSort_blk16_mach (.cons fallbackSort_blk17_mach (.cons fallbackSort_blk18_mach (.cons fallbackSort_blk19_mach (.cons fallbackSort_blk20_mach (.cons fallbackSort_blk21_mach (.cons fallbackSort_blk22_mach (.cons fallbackSort_blk23_mach (.cons fallbackSort_blk24_mach (.cons fallbackSort_blk25_mach (.cons fallbackSort_blk26_mach (.cons fallbackSort_blk27_mach (.cons fallbackSort_blk28_mach (.cons fallbackSort_blk29_mach (.cons fallbackSort_blk30_mach .nil))))))))))))))))) (ListForall2.append (.cons fallbackSort_blk31_mach (.cons fallbackSort_blk32_mach (.cons fallbackSort_blk33_mach (.cons fallbackSort_blk34_mach (.cons fallbackSort_blk35_mach (.cons fallbackSort_blk36_mach (.cons fallbackSort_blk37_mach (.cons fallbackSort_blk38_mach (.cons fallbackSort_blk39_mach (.cons fallbackSort_blk40_mach (.cons fallbackSort_blk41_mach (.cons fallbackSort_blk42_mach (.cons fallbackSort_blk43_mach (.cons fallbackSort_blk44_mach (.cons fallbackSort_blk45_mach (.cons fallbackSort_blk46_mach .nil)))))))))))))))) (.cons fallbackSort_blk47_mach (.cons fallbackSort_blk48_mach (.cons fallbackSort_blk49_mach (.cons fallbackSort_blk50_mach (.cons fallbackSort_blk51_mach (.cons fallbackSort_blk52_mach (.cons fallbackSort_blk53_mach (.cons fallbackSort_blk54_mach (.cons fallbackSort_blk55_mach (.cons fallbackSort_blk56_mach (.cons fallbackSort_blk57_mach (.cons fallbackSort_blk58_mach (.cons fallbackSort_blk59_mach (.cons fallbackSort_blk60_mach (.cons fallbackSort_blk61_mach (.cons fallbackSort_blk62_mach .nil))))))))))))))))))
    (ListForall2.append_zipIdx 31 (ListForall2.append_zipIdx 15 (.cons fallbackSort_blk0_lift (.cons fallbackSort_blk1_lift (.cons fallbackSort_blk2_lift (.cons fallbackSort_blk3_lift (.cons fallbackSort_blk4_lift (.cons fallbackSort_blk5_lift (.cons fallbackSort_blk6_lift (.cons fallbackSort_blk7_lift (.cons fallbackSort_blk8_lift (.cons fallbackSort_blk9_lift (.cons fallbackSort_blk10_lift (.cons fallbackSort_blk11_lift (.cons fallbackSort_blk12_lift (.cons fallbackSort_blk13_lift (.cons fallbackSort_blk14_lift .nil))))))))))))))) (.cons fallbackSort_blk15_lift (.cons fallbackSort_blk16_lift (.cons fallbackSort_blk17_lift (.cons fallbackSort_blk18_lift (.cons fallbackSort_blk19_lift (.cons fallbackSort_blk20_lift (.cons fallbackSort_blk21_lift (.cons fallbackSort_blk22_lift (.cons fallbackSort_blk23_lift (.cons fallbackSort_blk24_lift (.cons fallbackSort_blk25_lift (.cons fallbackSort_blk26_lift (.cons fallbackSort_blk27_lift (.cons fallbackSort_blk28_lift (.cons fallbackSort_blk29_lift (.cons fallbackSort_blk30_lift .nil))))))))))))))))) (ListForall2.append_zipIdx 47 (.cons fallbackSort_blk31_lift (.cons fallbackSort_blk32_lift (.cons fallbackSort_blk33_lift (.cons fallbackSort_blk34_lift (.cons fallbackSort_blk35_lift (.cons fallbackSort_blk36_lift (.cons fallbackSort_blk37_lift (.cons fallbackSort_blk38_lift (.cons fallbackSort_blk39_lift (.cons fallbackSort_blk40_lift (.cons fallbackSort_blk41_lift (.cons fallbackSort_blk42_lift (.cons fallbackSort_blk43_lift (.cons fallbackSort_blk44_lift (.cons fallbackSort_blk45_lift (.cons fallbackSort_blk46_lift .nil)))))))))))))))) (.cons fallbackSort_blk47_lift (.cons fallbackSort_blk48_lift (.cons fallbackSort_blk49_lift (.cons fallbackSort_blk50_lift (.cons fallbackSort_blk51_lift (.cons fallbackSort_blk52_lift (.cons fallbackSort_blk53_lift (.cons fallbackSort_blk54_lift (.cons fallbackSort_blk55_lift (.cons fallbackSort_blk56_lift (.cons fallbackSort_blk57_lift (.cons fallbackSort_blk58_lift (.cons fallbackSort_blk59_lift (.cons fallbackSort_blk60_lift (.cons fallbackSort_blk61_lift (.cons fallbackSort_blk62_lift .nil))))))))))))))))))

theorem fallbackSort_all64 : fallbackSortHints.allBlockIn64 = true := by
  decide +kernel

theorem fallbackSort_relocs_eq : fallbackSortAtom.relocs = [{ offset := 0x50, kind := .call26, target := .sym "memset" false, addend := 0 }, { offset := 0x88, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x114, kind := .call26, target := .sym "memset" false, addend := 0 }, { offset := 0x304, kind := .call26, target := .atom fallbackQSort3AtomId 0, addend := 0 }, { offset := 0x370, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x374, kind := .adrpHi21, target := .atom str1_1_off78AtomId 0, addend := 0 }, { offset := 0x378, kind := .addLo12, target := .atom str1_1_off78AtomId 0, addend := 0 }, { offset := 0x37c, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x384, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x398, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x39c, kind := .adrpHi21, target := .atom str1_1_off8fAtomId 0, addend := 0 }, { offset := 0x3a0, kind := .addLo12, target := .atom str1_1_off8fAtomId 0, addend := 0 }, { offset := 0x3a4, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x3ac, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x3c0, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x3c4, kind := .adrpHi21, target := .atom str1_1_offa7AtomId 0, addend := 0 }, { offset := 0x3c8, kind := .addLo12, target := .atom str1_1_offa7AtomId 0, addend := 0 }, { offset := 0x3cc, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x3d8, kind := .call26, target := .sym "fwrite" false, addend := 0 }, { offset := 0x46c, kind := .jump26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x470, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x474, kind := .adrpHi21, target := .atom str1_1_off5cAtomId 0, addend := 0 }, { offset := 0x478, kind := .addLo12, target := .atom str1_1_off5cAtomId 0, addend := 0 }, { offset := 0x47c, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x488, kind := .call26, target := .sym "fwrite" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom fallbackQSort3AtomId 0 => [0x304]
--   .sym "BZ2_bz__AssertH__fail" false => [0x46c]
--   .sym "fprintf" false => [0x384, 0x3ac]
--   .sym "fwrite" false => [0x3d8, 0x488]
--   .sym "memcpy" false => [0x88]
--   .sym "memset" false => [0x50, 0x114]
theorem fallbackSort_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x50, 0x88, 0x114, 0x304, 0x384, 0x3ac, 0x3d8, 0x46c, 0x488], pl.veneerAt fallbackSortAtom.id off = none) :
    ∀ r ∈ fallbackSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt fallbackSortAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (fallbackSortAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x50, 0x88, 0x114, 0x304, 0x384, 0x3ac, 0x3d8, 0x46c, 0x488].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem fallbackSort_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt fallbackSortAtom.id off = none)
    (hoffs : (fallbackSortAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ fallbackSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt fallbackSortAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.fallbackSort
