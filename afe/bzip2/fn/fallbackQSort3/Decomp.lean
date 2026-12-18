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
# Decompiled `LowIR` + Translation Certificate for `fallbackQSort3` (`.text.fallbackQSort3`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.fallbackQSort3

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

-- SymId 0: BZ2_bz__AssertH__fail (1 args -> 0 rets)
-- SymId 1: atom:fallbackSimpleSortAtomId (4 args -> 0 rets)

private def fallbackQSort3_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xff#8, 0xc3#8, 0x0c#8, 0xd1#8, 0xf6#8, 0x63#8, 0x06#8, 0x91#8, 0xf8#8, 0x23#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xf5#8, 0x03#8, 0x1f#8, 0x2a#8, 0xd7#8, 0x12#8, 0x00#8, 0xd1#8, 0x19#8, 0x13#8, 0x00#8, 0xd1#8, 0xda#8, 0xaa#8, 0x8a#8, 0x52#8, 0x3c#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x9b#8, 0x01#8, 0xb9#8, 0xe3#8, 0x0b#8, 0x00#8, 0xb9#8]

@[expose] def fallbackQSort3_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 816#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.sp) 408#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 23#5) (.gpr 22#5) 4#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 25#5) (.gpr 24#5) 4#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 26#5) 0x5556#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 28#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 2#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.sp) 0x8#64) }
    ],
    term := none }

private def fallbackQSort3_blkBytes_1 : List (BitVec 8) :=
  [0x9f#8, 0x8f#8, 0x01#8, 0xf1#8, 0x63#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_1 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 28#5) 99#12 false }
    ],
    term := some { inst := .bCond .CC 0xc#64 } }

private def fallbackQSort3_blkBytes_2 : List (BitVec 8) :=
  [0x80#8, 0x7d#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def fallbackQSort3_blk_2 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3ec#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 }
    ],
    term := none }

private def fallbackQSort3_blkBytes_3 : List (BitVec 8) :=
  [0xe2#8, 0x7a#8, 0x7c#8, 0xb8#8, 0x23#8, 0x7b#8, 0x7c#8, 0xb8#8, 0x9b#8, 0x07#8, 0x00#8, 0xd1#8, 0x68#8, 0x00#8, 0x02#8, 0x4b#8, 0x1f#8, 0x25#8, 0x00#8, 0x71#8, 0x2c#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_3 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 23#5) (.gpr 28#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.RegOffset (.gpr 25#5) (.gpr 28#5) .UXTX 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 27#5) (.gpr 28#5) 1#12 false },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 3#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 9#12 false }
    ],
    term := some { inst := .bCond .GT 0x24#64 } }

private def fallbackQSort3_blkBytes_4 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x07#8, 0x00#8, 0x91#8, 0xfc#8, 0x03#8, 0x1b#8, 0xaa#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x08#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_4 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom fallbackSimpleSortAtomId 0) 4 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 27#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffc0#64 } }

private def fallbackQSort3_blkBytes_5 : List (BitVec 8) :=
  [0x9f#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_5 : FnMachBlock :=
  { startOff := 144,
    insts := [
    ],
    term := some { inst := .b 0x27c#64 } }

private def fallbackQSort3_blkBytes_6 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xa9#8, 0xb8#8, 0x83#8, 0x52#8, 0xa8#8, 0x22#8, 0x09#8, 0x1b#8, 0x15#8, 0x39#8, 0x00#8, 0x12#8, 0xa8#8, 0x7e#8, 0x1a#8, 0x1b#8, 0x08#8, 0x7d#8, 0x10#8, 0x53#8, 0x08#8, 0x05#8, 0x08#8, 0x0b#8, 0xa8#8, 0x02#8, 0x08#8, 0x4b#8, 0x09#8, 0x3d#8, 0x00#8, 0x72#8, 0xe8#8, 0x03#8, 0x02#8, 0x2a#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_6 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1dc5#16 0 },
      { inst := .dataProc3 .W32 .MADD (.gpr 8#5) (.gpr 21#5) (.gpr 9#5) (.gpr 8#5) },
      { inst := .logicalImm .W32 .AND (.gpr 21#5) (.gpr 8#5) 0x7fff00007fff#64 },
      { inst := .dataProc3 .W32 .MADD (.gpr 8#5) (.gpr 21#5) (.gpr 26#5) (.xzr) },
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 16 31 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .LSL 1 },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 21#5) (.gpr 8#5) .LSL 0 },
      { inst := .logicalImm .W32 .ANDS (.gpr 9#5) (.gpr 8#5) 0xffff0000ffff#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

private def fallbackQSort3_blkBytes_7 : List (BitVec 8) :=
  [0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_7 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x10#64 } }

private def fallbackQSort3_blkBytes_8 : List (BitVec 8) :=
  [0x68#8, 0x00#8, 0x02#8, 0x0b#8, 0x08#8, 0x7d#8, 0x01#8, 0x13#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_8 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 3#5) (.gpr 2#5) .LSL 0 },
      { inst := .bitfield .W32 .SBFM (.gpr 8#5) (.gpr 8#5) 1 31 }
    ],
    term := some { inst := .b 0x8#64 } }

private def fallbackQSort3_blkBytes_9 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x03#8, 0x2a#8]

@[expose] def fallbackQSort3_blk_9 : FnMachBlock :=
  { startOff := 212,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 3#5) .LSL 0 }
    ],
    term := none }

private def fallbackQSort3_blkBytes_10 : List (BitVec 8) :=
  [0x88#8, 0xda#8, 0x68#8, 0xb8#8, 0x4a#8, 0x7c#8, 0x40#8, 0x93#8, 0xed#8, 0x03#8, 0x03#8, 0x2a#8, 0xeb#8, 0x03#8, 0x02#8, 0x2a#8, 0xe9#8, 0x03#8, 0x03#8, 0x2a#8, 0xee#8, 0x03#8, 0x02#8, 0x2a#8, 0x6c#8, 0x7a#8, 0x68#8, 0xb8#8, 0xdf#8, 0x01#8, 0x09#8, 0x6b#8, 0x6d#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_10 : FnMachBlock :=
  { startOff := 216,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 20#5) (.gpr 8#5) .SXTW 2) },
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 2#5) 0 31 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 14#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xc#64 } }

private def fallbackQSort3_blkBytes_11 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x0e#8, 0x2a#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_11 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .b 0x80#64 } }

private def fallbackQSort3_blkBytes_12 : List (BitVec 8) :=
  [0x6b#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def fallbackQSort3_blk_12 : FnMachBlock :=
  { startOff := 260,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 11#5) (.gpr 11#5) 0 31 }
    ],
    term := none }

private def fallbackQSort3_blkBytes_13 : List (BitVec 8) :=
  [0xdf#8, 0x01#8, 0x09#8, 0x6b#8, 0xd0#8, 0x7d#8, 0x40#8, 0x93#8, 0x8f#8, 0xca#8, 0x2e#8, 0x8b#8, 0xc8#8, 0xc1#8, 0x89#8, 0x1a#8, 0x08#8, 0x7d#8, 0x40#8, 0x93#8, 0x08#8, 0x01#8, 0x10#8, 0xcb#8, 0x10#8, 0x05#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x0e#8, 0x2a#8]

@[expose] def fallbackQSort3_blk_13 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 14#5) (.gpr 9#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 16#5) (.gpr 14#5) 0 31 },
      { inst := .addSubExt .W64 .ADD (.gpr 15#5) (.gpr 20#5) (.gpr 14#5) .SXTW 2 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 14#5) (.gpr 9#5) .GT },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 8#5) 0 31 },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 16#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 16#5) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 14#5) .LSL 0 }
    ],
    term := none }

private def fallbackQSort3_blkBytes_14 : List (BitVec 8) :=
  [0xf1#8, 0x01#8, 0x40#8, 0xb9#8, 0x72#8, 0x7a#8, 0x71#8, 0xb8#8, 0x5f#8, 0x02#8, 0x0c#8, 0x6b#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_14 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 15#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.RegOffset (.gpr 19#5) (.gpr 17#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 18#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

private def fallbackQSort3_blkBytes_15 : List (BitVec 8) :=
  [0x4c#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_15 : FnMachBlock :=
  { startOff := 312,
    insts := [
    ],
    term := some { inst := .bCond .GT 0x48#64 } }

private def fallbackQSort3_blkBytes_16 : List (BitVec 8) :=
  [0x10#8, 0x06#8, 0x00#8, 0xf1#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xef#8, 0x11#8, 0x00#8, 0x91#8, 0x01#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_16 : FnMachBlock :=
  { startOff := 316,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.gpr 16#5) (.gpr 16#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 15#5) (.gpr 15#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe0#64 } }

private def fallbackQSort3_blkBytes_17 : List (BitVec 8) :=
  [0x0a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_17 : FnMachBlock :=
  { startOff := 332,
    insts := [
    ],
    term := some { inst := .b 0x28#64 } }

private def fallbackQSort3_blkBytes_18 : List (BitVec 8) :=
  [0x8e#8, 0x7a#8, 0x6b#8, 0xb8#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0xee#8, 0x01#8, 0x00#8, 0xb9#8, 0x0e#8, 0x05#8, 0x00#8, 0x11#8, 0x91#8, 0x7a#8, 0x2b#8, 0xb8#8, 0x6b#8, 0x05#8, 0x00#8, 0x91#8, 0x0c#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_18 : FnMachBlock :=
  { startOff := 336,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 20#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.gpr 15#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 17#5) (.RegOffset (.gpr 20#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffa0#64 } }

private def fallbackQSort3_blkBytes_19 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x0e#8, 0x2a#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_19 : FnMachBlock :=
  { startOff := 364,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def fallbackQSort3_blkBytes_20 : List (BitVec 8) :=
  [0xdf#8, 0x01#8, 0x09#8, 0x6b#8, 0xc8#8, 0xc1#8, 0x89#8, 0x1a#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8]

@[expose] def fallbackQSort3_blk_20 : FnMachBlock :=
  { startOff := 372,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 14#5) (.gpr 9#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 14#5) (.gpr 9#5) .GT },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := none }

private def fallbackQSort3_blkBytes_21 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x4c#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_21 : FnMachBlock :=
  { startOff := 384,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x88#64 } }

private def fallbackQSort3_blkBytes_22 : List (BitVec 8) :=
  [0x0e#8, 0x7d#8, 0x40#8, 0x93#8, 0xad#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def fallbackQSort3_blk_22 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 14#5) (.gpr 8#5) 0 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 13#5) (.gpr 13#5) 0 31 }
    ],
    term := none }

private def fallbackQSort3_blkBytes_23 : List (BitVec 8) :=
  [0x30#8, 0x7d#8, 0x40#8, 0x93#8, 0x8f#8, 0xca#8, 0x29#8, 0x8b#8, 0x10#8, 0x06#8, 0x00#8, 0x91#8]

@[expose] def fallbackQSort3_blk_23 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 16#5) (.gpr 9#5) 0 31 },
      { inst := .addSubExt .W64 .ADD (.gpr 15#5) (.gpr 20#5) (.gpr 9#5) .SXTW 2 },
      { inst := .addSubImm .W64 .ADD (.gpr 16#5) (.gpr 16#5) 1#12 false }
    ],
    term := none }

private def fallbackQSort3_blkBytes_24 : List (BitVec 8) :=
  [0xf1#8, 0x01#8, 0x40#8, 0xb9#8, 0x72#8, 0x7a#8, 0x71#8, 0xb8#8, 0x5f#8, 0x02#8, 0x0c#8, 0x6b#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_24 : FnMachBlock :=
  { startOff := 412,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 15#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.RegOffset (.gpr 19#5) (.gpr 17#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 18#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x20#64 } }

private def fallbackQSort3_blkBytes_25 : List (BitVec 8) :=
  [0x0b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_25 : FnMachBlock :=
  { startOff := 428,
    insts := [
    ],
    term := some { inst := .bCond .LT 0x40#64 } }

private def fallbackQSort3_blkBytes_26 : List (BitVec 8) :=
  [0x10#8, 0x06#8, 0x00#8, 0xd1#8, 0xef#8, 0x11#8, 0x00#8, 0xd1#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x1f#8, 0x02#8, 0x0e#8, 0xeb#8, 0xec#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_26 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 16#5) (.gpr 16#5) 1#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 15#5) (.gpr 15#5) 4#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 16#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffdc#64 } }

private def fallbackQSort3_blkBytes_27 : List (BitVec 8) :=
  [0x12#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_27 : FnMachBlock :=
  { startOff := 452,
    insts := [
    ],
    term := some { inst := .b 0x48#64 } }

private def fallbackQSort3_blkBytes_28 : List (BitVec 8) :=
  [0x92#8, 0x7a#8, 0x6d#8, 0xb8#8, 0x30#8, 0x05#8, 0x00#8, 0x51#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xe9#8, 0x03#8, 0x10#8, 0x2a#8, 0xf2#8, 0x01#8, 0x00#8, 0xb9#8, 0x91#8, 0x7a#8, 0x2d#8, 0xb8#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8, 0x6b#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_28 : FnMachBlock :=
  { startOff := 456,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.RegOffset (.gpr 20#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 16#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .str .W32 (.gpr 18#5) (.Offset (.gpr 15#5) 0x0#64) },
      { inst := .str .W32 (.gpr 17#5) (.RegOffset (.gpr 20#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffac#64 } }

private def fallbackQSort3_blkBytes_29 : List (BitVec 8) :=
  [0x0f#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_29 : FnMachBlock :=
  { startOff := 488,
    insts := [
    ],
    term := some { inst := .b 0x3c#64 } }

private def fallbackQSort3_blkBytes_30 : List (BitVec 8) :=
  [0x90#8, 0x7a#8, 0x6e#8, 0xb8#8, 0x91#8, 0x7a#8, 0x2e#8, 0xb8#8, 0x0e#8, 0x05#8, 0x00#8, 0x11#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0xf0#8, 0x01#8, 0x00#8, 0xb9#8, 0xdf#8, 0x01#8, 0x09#8, 0x6b#8, 0x0d#8, 0xf8#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_30 : FnMachBlock :=
  { startOff := 492,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.RegOffset (.gpr 20#5) (.gpr 14#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 17#5) (.RegOffset (.gpr 20#5) (.gpr 14#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 16#5) (.Offset (.gpr 15#5) 0x0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 14#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xffffffffffffff00#64 } }

private def fallbackQSort3_blkBytes_31 : List (BitVec 8) :=
  [0xbd#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def fallbackQSort3_blk_31 : FnMachBlock :=
  { startOff := 520,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffef4#64 } }

private def fallbackQSort3_blkBytes_32 : List (BitVec 8) :=
  [0xbf#8, 0x01#8, 0x0b#8, 0x6b#8, 0x0a#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_32 : FnMachBlock :=
  { startOff := 524,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x20#64 } }

private def fallbackQSort3_blkBytes_33 : List (BitVec 8) :=
  [0xfc#8, 0x03#8, 0x1b#8, 0x2a#8, 0x9f#8, 0x03#8, 0x00#8, 0x71#8, 0x8c#8, 0xf1#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_33 : FnMachBlock :=
  { startOff := 532,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 28#5) 0#12 false }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffe30#64 } }

private def fallbackQSort3_blkBytes_34 : List (BitVec 8) :=
  [0x3b#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_34 : FnMachBlock :=
  { startOff := 544,
    insts := [
    ],
    term := some { inst := .b 0xec#64 } }

private def fallbackQSort3_blkBytes_35 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x10#8, 0x2a#8, 0xbf#8, 0x01#8, 0x0b#8, 0x6b#8, 0x4b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_35 : FnMachBlock :=
  { startOff := 548,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffe8#64 } }

private def fallbackQSort3_blkBytes_36 : List (BitVec 8) :=
  [0x6c#8, 0x01#8, 0x02#8, 0x4b#8, 0x0e#8, 0x01#8, 0x0b#8, 0x4b#8, 0x9f#8, 0x01#8, 0x0e#8, 0x6b#8, 0x8e#8, 0xb1#8, 0x8e#8, 0x1a#8, 0xdf#8, 0x05#8, 0x00#8, 0x71#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_36 : FnMachBlock :=
  { startOff := 560,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 11#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 14#5) (.gpr 8#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 12#5) (.gpr 14#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 14#5) (.gpr 12#5) (.gpr 14#5) .LT },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 14#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def fallbackQSort3_blkBytes_37 : List (BitVec 8) :=
  [0x0c#8, 0x01#8, 0x0e#8, 0x4b#8, 0x8a#8, 0x0a#8, 0x0a#8, 0x8b#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x8c#8, 0xca#8, 0x2c#8, 0x8b#8]

@[expose] def fallbackQSort3_blk_37 : FnMachBlock :=
  { startOff := 584,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 8#5) (.gpr 14#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 20#5) (.gpr 10#5) .LSL 2 },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubExt .W64 .ADD (.gpr 12#5) (.gpr 20#5) (.gpr 12#5) .SXTW 2 }
    ],
    term := none }

private def fallbackQSort3_blkBytes_38 : List (BitVec 8) :=
  [0x8f#8, 0x01#8, 0x40#8, 0xb9#8, 0x50#8, 0x01#8, 0x40#8, 0xb9#8, 0xce#8, 0x05#8, 0x00#8, 0x51#8, 0xdf#8, 0x05#8, 0x00#8, 0x71#8, 0x4f#8, 0x45#8, 0x00#8, 0xb8#8, 0x90#8, 0x45#8, 0x00#8, 0xb8#8, 0x48#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_38 : FnMachBlock :=
  { startOff := 600,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 15#5) (.PostIndex (.gpr 10#5) 0x4#64) },
      { inst := .str .W32 (.gpr 16#5) (.PostIndex (.gpr 12#5) 0x4#64) }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffe8#64 } }

private def fallbackQSort3_blkBytes_39 : List (BitVec 8) :=
  [0x6a#8, 0x00#8, 0x0d#8, 0x4b#8, 0xa9#8, 0x01#8, 0x09#8, 0x4b#8, 0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0x4d#8, 0xb1#8, 0x89#8, 0x1a#8, 0xbf#8, 0x05#8, 0x00#8, 0x71#8, 0xab#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_39 : FnMachBlock :=
  { startOff := 628,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 10#5) (.gpr 3#5) (.gpr 13#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 9#5) (.gpr 13#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 10#5) (.gpr 9#5) .LT },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x34#64 } }

private def fallbackQSort3_blkBytes_40 : List (BitVec 8) :=
  [0x6c#8, 0x00#8, 0x0d#8, 0x4b#8, 0x8e#8, 0x12#8, 0x00#8, 0x91#8, 0x8a#8, 0xca#8, 0x28#8, 0x8b#8, 0xcc#8, 0xc9#8, 0x2c#8, 0x8b#8, 0xad#8, 0x05#8, 0x00#8, 0x11#8]

@[expose] def fallbackQSort3_blk_40 : FnMachBlock :=
  { startOff := 652,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 3#5) (.gpr 13#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 14#5) (.gpr 20#5) 4#12 false },
      { inst := .addSubExt .W64 .ADD (.gpr 10#5) (.gpr 20#5) (.gpr 8#5) .SXTW 2 },
      { inst := .addSubExt .W64 .ADD (.gpr 12#5) (.gpr 14#5) (.gpr 12#5) .SXTW 2 },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false }
    ],
    term := none }

private def fallbackQSort3_blkBytes_41 : List (BitVec 8) :=
  [0x8e#8, 0x01#8, 0x40#8, 0xb9#8, 0x4f#8, 0x01#8, 0x40#8, 0xb9#8, 0xad#8, 0x05#8, 0x00#8, 0x51#8, 0xbf#8, 0x05#8, 0x00#8, 0x71#8, 0x4e#8, 0x45#8, 0x00#8, 0xb8#8, 0x8f#8, 0x45#8, 0x00#8, 0xb8#8, 0x48#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_41 : FnMachBlock :=
  { startOff := 672,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.PostIndex (.gpr 10#5) 0x4#64) },
      { inst := .str .W32 (.gpr 15#5) (.PostIndex (.gpr 12#5) 0x4#64) }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffe8#64 } }

private def fallbackQSort3_blkBytes_42 : List (BitVec 8) :=
  [0x69#8, 0x00#8, 0x09#8, 0x4b#8, 0xea#8, 0x03#8, 0x2b#8, 0x2a#8, 0x29#8, 0x05#8, 0x00#8, 0x11#8, 0x0b#8, 0x01#8, 0x0a#8, 0x0b#8, 0x4a#8, 0x00#8, 0x0a#8, 0x0b#8, 0x6c#8, 0x00#8, 0x09#8, 0x4b#8, 0x48#8, 0x01#8, 0x08#8, 0x0b#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x6d#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def fallbackQSort3_blk_42 : FnMachBlock :=
  { startOff := 700,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 9#5) (.gpr 3#5) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORN (.gpr 10#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 2#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 12#5) (.gpr 3#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xc#64 } }

private def fallbackQSort3_blkBytes_43 : List (BitVec 8) :=
  [0x28#8, 0x7b#8, 0x3c#8, 0xb8#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackQSort3_blk_43 : FnMachBlock :=
  { startOff := 736,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 28#5) .UXTX 2) }
    ],
    term := some { inst := .b 0x10#64 } }

private def fallbackQSort3_blkBytes_44 : List (BitVec 8) :=
  [0xe9#8, 0x7a#8, 0x3c#8, 0xb8#8, 0xe9#8, 0x03#8, 0x02#8, 0x2a#8, 0xe3#8, 0x03#8, 0x08#8, 0x2a#8]

@[expose] def fallbackQSort3_blk_44 : FnMachBlock :=
  { startOff := 744,
    insts := [
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 23#5) (.gpr 28#5) .UXTX 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

private def fallbackQSort3_blkBytes_45 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1c#8, 0x2a#8, 0x9c#8, 0x07#8, 0x00#8, 0x11#8, 0xc9#8, 0x7a#8, 0x28#8, 0xb8#8, 0x03#8, 0x7b#8, 0x28#8, 0xb8#8, 0x9f#8, 0x03#8, 0x00#8, 0x71#8, 0x2c#8, 0xea#8, 0xff#8, 0x54#8]

@[expose] def fallbackQSort3_blk_45 : FnMachBlock :=
  { startOff := 756,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 28#5) (.gpr 28#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 3#5) (.RegOffset (.gpr 24#5) (.gpr 8#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 28#5) 0#12 false }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffd44#64 } }

private def fallbackQSort3_blkBytes_46 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x0c#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def fallbackQSort3_blk_46 : FnMachBlock :=
  { startOff := 780,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 816#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def fallbackQSort3MachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bz__AssertH__fail" false, 1, 0), (.atom fallbackSimpleSortAtomId 0, 4, 0)],
    blocks := (List.append (List.append [fallbackQSort3_blk_0, fallbackQSort3_blk_1, fallbackQSort3_blk_2, fallbackQSort3_blk_3, fallbackQSort3_blk_4, fallbackQSort3_blk_5, fallbackQSort3_blk_6, fallbackQSort3_blk_7, fallbackQSort3_blk_8, fallbackQSort3_blk_9, fallbackQSort3_blk_10] [fallbackQSort3_blk_11, fallbackQSort3_blk_12, fallbackQSort3_blk_13, fallbackQSort3_blk_14, fallbackQSort3_blk_15, fallbackQSort3_blk_16, fallbackQSort3_blk_17, fallbackQSort3_blk_18, fallbackQSort3_blk_19, fallbackQSort3_blk_20, fallbackQSort3_blk_21, fallbackQSort3_blk_22]) (List.append [fallbackQSort3_blk_23, fallbackQSort3_blk_24, fallbackQSort3_blk_25, fallbackQSort3_blk_26, fallbackQSort3_blk_27, fallbackQSort3_blk_28, fallbackQSort3_blk_29, fallbackQSort3_blk_30, fallbackQSort3_blk_31, fallbackQSort3_blk_32, fallbackQSort3_blk_33, fallbackQSort3_blk_34] [fallbackQSort3_blk_35, fallbackQSort3_blk_36, fallbackQSort3_blk_37, fallbackQSort3_blk_38, fallbackQSort3_blk_39, fallbackQSort3_blk_40, fallbackQSort3_blk_41, fallbackQSort3_blk_42, fallbackQSort3_blk_43, fallbackQSort3_blk_44, fallbackQSort3_blk_45, fallbackQSort3_blk_46])) }

@[expose] def fallbackQSort3_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 20#5, .i64), (.gpr 2#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 20#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 16#5, .i64), (.gpr 13#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 14#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 14#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := true }
]

@[expose] def fallbackQSort3_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 20#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 17#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 20#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 14#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := true },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 20#5, .i64), (.gpr 13#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 17#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 2#5, .i64), (.gpr 14#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 14#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 15#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false }
]

@[expose] def fallbackQSort3_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 14#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 3#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 3#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 3#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.gpr 22#5, .entrySp (-504)), (.gpr 23#5, .entrySp (-508)), (.gpr 24#5, .entrySp (-904)), (.gpr 25#5, .entrySp (-908)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 9#5, .i64), (.gpr 3#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-912), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [], hasFlags := false }
]

@[expose] def fallbackQSort3Hints : FnHints :=
  { layout := {
      frameSize := 912,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 812, .slot 0 816 8, .slot 1 824 8, .slot 2 832 8, .slot 3 840 8, .slot 4 848 8, .slot 5 856 8, .slot 6 864 8, .slot 7 872 8, .slot 8 880 8, .slot 9 888 8, .slot 10 896 8, .slot 11 904 8] },
    blockIns := (List.append fallbackQSort3_blockIns_c0 (List.append fallbackQSort3_blockIns_c1 fallbackQSort3_blockIns_c2)),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def fallbackQSort3_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x5556#32) [],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure (.allocaAddr 0 404) [],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4) [],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [4],  -- %17
      .pure .zext32to64 [7],  -- %18
      .pure .zext32to64 [7]  -- %19
    ],
    term := .jump 1 [2, 1, 0, 12, 14] }

-- Block 1 (%0=x28, %1=x21, %2=x26, %3=x20, %4=x19)
@[expose] def fallbackQSort3_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x63#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .CC 0) 3 [7, 6, 5, 4, 3] 2 [7, 6, 5, 4, 3] }

-- Block 2 (%0=x28, %1=x21, %2=x26, %3=x20, %4=x19)
@[expose] def fallbackQSort3_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x3ec#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 3 [6, 5, 4, 3, 2] }

-- Block 3 (%0=x28, %1=x21, %2=x26, %3=x20, %4=x19)
@[expose] def fallbackQSort3_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 400) [],  -- %5
      .pure (.shl64Imm 2) [5],  -- %6
      .pure .add64 [1, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.allocaAddr 0 0) [],  -- %9
      .pure (.shl64Imm 2) [9],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .sub64 [13, 0],  -- %14
      .pure .sub32 [2, 6],  -- %15
      .pure (.const32 0x9#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure .zext32to64 [10],  -- %19
      .pure .zext32to64 [7],  -- %20
      .pure .zext32to64 [12],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .GT 4) 6 [21, 20, 3, 19, 2, 18, 8, 22] 4 [19, 18, 1, 0, 8, 21, 20] }

-- Block 4 (%0=x20, %1=x19, %2=x2, %3=x3, %4=x27, %5=x21, %6=x26)
@[expose] def fallbackQSort3_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .call 1 [2, 0, 8, 7] 0,  -- call (void)
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [7, 0],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 9],  -- %14
      .pure (.const64 0x1#64) [],  -- %15
      .pure .sub64 [3, 0],  -- %16
      .pure .subFlags64 [4, 1]  -- %17
    ],
    term := .condBr (.flags .HI 0) 1 [3, 12, 11, 17, 16] 5 [] }

-- Block 5 (no params)
@[expose] def fallbackQSort3_ir_5 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 46 [] }

-- Block 6 (%0=x21, %1=x26, %2=x2, %3=x20, %4=x3, %5=x19, %6=x27, %7=x28)
@[expose] def fallbackQSort3_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.const32 0x1dc5#32) [],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure .madd32 [0, 1, 2],  -- %11
      .pure (.const32 0x7fff#32) [],  -- %12
      .pure .and32 [1, 0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .mul32 [1, 0],  -- %15
      .pure (.lsr32Imm 16) [0],  -- %16
      .pure (.shl32Imm 1) [0],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure (.const32 0xffff#32) [],  -- %20
      .pure .and32 [1, 0],  -- %21
      .pure .andFlags32 [2, 1],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure .zext32to64 [13],  -- %27
      .pure .zext32to64 [6],  -- %28
      .pure .zext32to64 [15]  -- %29
    ],
    term := .condBr (.flags .EQ 7) 10 [26, 3, 27, 25, 24, 23, 22, 2, 28] 7 [1, 25, 27, 26, 24, 23, 22, 0, 28] }

-- Block 7 (%0=x9, %1=x3, %2=x2, %3=x20, %4=x19, %5=x27, %6=x28, %7=x21, %8=x26)
@[expose] def fallbackQSort3_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1]  -- %12
    ],
    term := .condBr (.flags .NE 0) 9 [11, 9, 10, 8, 7, 6, 5, 4] 8 [11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 8 (%0=x3, %1=x2, %2=x20, %3=x19, %4=x27, %5=x28, %6=x21, %7=x26)
@[expose] def fallbackQSort3_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure (.asr32Imm 1) [0],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 10 [10, 0, 11, 12, 9, 8, 7, 6, 5] }

-- Block 9 (%0=x3, %1=x20, %2=x2, %3=x19, %4=x27, %5=x28, %6=x21, %7=x26)
@[expose] def fallbackQSort3_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [8],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .jump 10 [10, 0, 9, 11, 8, 7, 6, 5, 4] }

-- Block 10 (%0=x20, %1=x8, %2=x2, %3=x3, %4=x19, %5=x27, %6=x28, %7=x21, %8=x26)
@[expose] def fallbackQSort3_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .sext32to64 [0],  -- %10
      .pure (.shl64Imm 2) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.sbfm64 0 31) [11],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure .zext32to64 [13],  -- %27
      .pure (.shl64Imm 2) [0],  -- %28
      .pure .add64 [24, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure .sub32 [4, 7],  -- %31
      .pure .subFlags32 [5, 8],  -- %32
      .pure .zext32to64 [12],  -- %33
      .pure .zext32to64 [7],  -- %34
      .pure .zext32to64 [11],  -- %35
      .pure .zext32to64 [5],  -- %36
      .pure .zext32to64 [19],  -- %37
      .pure .zext32to64 [11],  -- %38
      .pure .zext32to64 [15],  -- %39
      .pure .zext32to64 [22],  -- %40
      .pure .zext32to64 [20],  -- %41
      .pure .zext32to64 [11]  -- %42
    ],
    term := .condBr (.flags .LE 10) 12 [9, 8, 7, 42, 38, 6, 5, 40, 37, 39, 28, 36, 35, 34] 11 [4, 3, 2, 1, 40, 37, 42, 39, 28, 38, 0, 36, 35, 34] }

-- Block 11 (%0=x14, %1=x9, %2=x13, %3=x11, %4=x2, %5=x27, %6=x20, %7=x3, %8=x10, %9=x19, %10=x12, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .jump 21 [0, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 12 (%0=x11, %1=x14, %2=x9, %3=x20, %4=x19, %5=x12, %6=x13, %7=x2, %8=x27, %9=x3, %10=x10, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [13]  -- %14
    ],
    term := .jump 13 [13, 12, 11, 10, 9, 0, 8, 7, 6, 5, 4, 3, 2, 1] }

-- Block 13 (%0=x14, %1=x9, %2=x20, %3=x19, %4=x12, %5=x11, %6=x13, %7=x2, %8=x27, %9=x3, %10=x10, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_13 : BasicBlock :=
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
    term := .jump 14 [12, 31, 30, 32, 29, 33, 0, 4, 28, 27, 26, 34, 25, 24, 23, 22, 21] }

-- Block 14 (%0=x15, %1=x19, %2=x12, %3=x20, %4=x11, %5=x9, %6=x8, %7=x16, %8=x13, %9=x2, %10=x27, %11=x14, %12=x3, %13=x10, %14=x28, %15=x21, %16=x26)
@[expose] def fallbackQSort3_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 16,  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure (.shl64Imm 2) [0],  -- %19
      .pure .add64 [18, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure .zext32to64 [7]  -- %25
    ],
    term := .condBr (.flags .EQ 1) 18 [22, 21, 20, 19, 25, 0, 24, 23, 17, 16, 15, 13, 12, 11, 10, 9] 15 [19, 20, 18, 25, 17, 21, 24, 23, 16, 15, 22, 14, 13, 12, 11, 10, 9, 1] }

-- Block 15 (%0=x8, %1=x9, %2=x16, %3=x15, %4=x13, %5=x11, %6=x19, %7=x12, %8=x2, %9=x27, %10=x20, %11=x14, %12=x3, %13=x10, %14=x28, %15=x21, %16=x26, %17=flags)
@[expose] def fallbackQSort3_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .flags],
    ops := [
    ],
    term := .condBr (.flags .GT 0) 21 [17, 16, 13, 12, 9, 8, 7, 5, 4, 11, 10, 3, 2, 1] 16 [15, 17, 14, 11, 10, 7, 12, 16, 6, 13, 9, 8, 5, 4, 3, 2, 1] }

-- Block 16 (%0=x16, %1=x8, %2=x15, %3=x19, %4=x12, %5=x20, %6=x11, %7=x9, %8=x14, %9=x13, %10=x2, %11=x27, %12=x3, %13=x10, %14=x28, %15=x21, %16=x26)
@[expose] def fallbackQSort3_ir_16 : BasicBlock :=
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
    term := .condBr (.flags .NE 6) 14 [1, 22, 21, 20, 19, 18, 0, 7, 16, 15, 14, 17, 13, 12, 11, 10, 9] 17 [17, 18, 16, 19, 15, 14, 20, 13, 12, 22, 21, 11, 10, 9] }

-- Block 17 (%0=x14, %1=x9, %2=x13, %3=x11, %4=x2, %5=x27, %6=x20, %7=x3, %8=x10, %9=x19, %10=x12, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 20 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 18 (%0=x20, %1=x11, %2=x9, %3=x8, %4=x15, %5=x17, %6=x19, %7=x12, %8=x13, %9=x2, %10=x27, %11=x3, %12=x10, %13=x28, %14=x21, %15=x26)
@[expose] def fallbackQSort3_ir_18 : BasicBlock :=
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
    term := .condBr (.flags .GT 10) 13 [1, 30, 32, 26, 25, 2, 24, 23, 22, 21, 20, 19, 18, 17] 19 [0, 30, 24, 2, 23, 22, 32, 21, 20, 26, 25, 19, 18, 17] }

-- Block 19 (%0=x14, %1=x9, %2=x13, %3=x11, %4=x2, %5=x27, %6=x20, %7=x3, %8=x10, %9=x19, %10=x12, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .jump 21 [0, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 20 (%0=x14, %1=x9, %2=x13, %3=x11, %4=x2, %5=x27, %6=x20, %7=x3, %8=x10, %9=x19, %10=x12, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_20 : BasicBlock :=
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
    term := .jump 21 [0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

-- Block 21 (%0=x8, %1=x9, %2=x13, %3=x11, %4=x2, %5=x27, %6=x20, %7=x3, %8=x10, %9=x19, %10=x12, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1]  -- %17
    ],
    term := .condBr (.flags .GT 0) 32 [15, 14, 13, 17, 12, 10, 16, 11, 9, 6, 5, 4, 8] 22 [17, 15, 16, 11, 8, 7, 14, 12, 13, 10, 9, 5, 4, 6] }

-- Block 22 (%0=x8, %1=x13, %2=x9, %3=x20, %4=x19, %5=x12, %6=x11, %7=x27, %8=x2, %9=x3, %10=x10, %11=x21, %12=x26, %13=x28)
@[expose] def fallbackQSort3_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [13],  -- %14
      .pure (.sbfm64 0 31) [13]  -- %15
    ],
    term := .jump 23 [13, 12, 11, 10, 0, 15, 1, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 23 (%0=x9, %1=x20, %2=x19, %3=x12, %4=x13, %5=x8, %6=x14, %7=x11, %8=x27, %9=x2, %10=x3, %11=x10, %12=x21, %13=x26, %14=x28)
@[expose] def fallbackQSort3_ir_23 : BasicBlock :=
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
    term := .jump 24 [2, 19, 18, 20, 17, 21, 16, 15, 0, 14, 13, 12, 11, 10, 9, 8, 7] }

-- Block 24 (%0=x15, %1=x19, %2=x12, %3=x20, %4=x13, %5=x9, %6=x8, %7=x14, %8=x16, %9=x11, %10=x27, %11=x2, %12=x3, %13=x10, %14=x21, %15=x26, %16=x28)
@[expose] def fallbackQSort3_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 16,  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure (.shl64Imm 2) [0],  -- %19
      .pure .add64 [18, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure .zext32to64 [7],  -- %25
      .pure .zext32to64 [8]  -- %26
    ],
    term := .condBr (.flags .EQ 2) 28 [23, 22, 21, 20, 26, 1, 25, 24, 17, 16, 15, 19, 14, 13, 12, 11, 10] 25 [23, 19, 0, 20, 21, 26, 18, 17, 25, 24, 22, 15, 16, 14, 13, 10, 12, 11, 2] }

-- Block 25 (%0=x20, %1=x14, %2=x17, %3=x8, %4=x9, %5=x15, %6=x16, %7=x11, %8=x19, %9=x12, %10=x13, %11=x2, %12=x27, %13=x3, %14=x10, %15=x28, %16=x21, %17=x26, %18=flags)
@[expose] def fallbackQSort3_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .flags],
    ops := [
    ],
    term := .condBr (.flags .LT 0) 30 [18, 17, 16, 15, 14, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] 26 [12, 13, 14, 17, 10, 9, 18, 8, 15, 11, 7, 6, 5, 4, 3, 2, 1] }

-- Block 26 (%0=x16, %1=x15, %2=x9, %3=x14, %4=x19, %5=x12, %6=x20, %7=x13, %8=x8, %9=x11, %10=x2, %11=x27, %12=x3, %13=x10, %14=x28, %15=x21, %16=x26)
@[expose] def fallbackQSort3_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %17
      .pure .sub64 [17, 0],  -- %18
      .pure (.const64 0x4#64) [],  -- %19
      .pure .sub64 [18, 0],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .sub64 [5, 20],  -- %24
      .pure .subFlags64 [6, 21],  -- %25
      .pure .zext32to64 [2],  -- %26
      .pure .zext32to64 [3]  -- %27
    ],
    term := .condBr (.flags .GT 2) 24 [7, 23, 22, 21, 20, 1, 19, 24, 9, 18, 16, 17, 15, 14, 12, 11, 13] 27 [20, 18, 17, 19, 16, 15, 0, 21, 14, 13, 12, 11, 23] }

-- Block 27 (%0=x13, %1=x11, %2=x2, %3=x8, %4=x27, %5=x3, %6=x9, %7=x20, %8=x10, %9=x28, %10=x21, %11=x26, %12=x19)
@[expose] def fallbackQSort3_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 32 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 28 (%0=x20, %1=x13, %2=x9, %3=x8, %4=x15, %5=x17, %6=x19, %7=x12, %8=x11, %9=x27, %10=x2, %11=x14, %12=x3, %13=x10, %14=x21, %15=x26, %16=x28)
@[expose] def fallbackQSort3_ir_28 : BasicBlock :=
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
    term := .condBr (.flags .LT 9) 23 [1, 35, 29, 28, 2, 32, 24, 27, 26, 25, 23, 22, 21, 20, 19] 29 [0, 2, 27, 26, 25, 32, 23, 35, 22, 21, 20, 29, 19] }

-- Block 29 (%0=x16, %1=x13, %2=x11, %3=x27, %4=x2, %5=x8, %6=x3, %7=x20, %8=x10, %9=x21, %10=x26, %11=x19, %12=x28)
@[expose] def fallbackQSort3_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 35 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 30 (%0=x20, %1=x14, %2=x17, %3=x8, %4=x9, %5=x15, %6=x11, %7=x19, %8=x12, %9=x13, %10=x2, %11=x27, %12=x3, %13=x10, %14=x28, %15=x21, %16=x26)
@[expose] def fallbackQSort3_ir_30 : BasicBlock :=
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
    term := .condBr (.flags .LE 4) 12 [28, 3, 2, 34, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18] 31 [1, 0, 25, 28, 24, 23, 34, 22, 21, 27, 26, 20, 19, 18] }

-- Block 31 (%0=x14, %1=x9, %2=x13, %3=x11, %4=x2, %5=x27, %6=x20, %7=x3, %8=x10, %9=x19, %10=x12, %11=x28, %12=x21, %13=x26)
@[expose] def fallbackQSort3_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 11 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 32 (%0=x13, %1=x11, %2=x2, %3=x8, %4=x27, %5=x3, %6=x9, %7=x20, %8=x10, %9=x28, %10=x21, %11=x26, %12=x19)
@[expose] def fallbackQSort3_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .GE 0) 36 [15, 14, 13, 11, 16, 10, 9, 8, 7, 6, 5, 4] 33 [12, 6, 5, 9, 4] }

-- Block 33 (%0=x27, %1=x21, %2=x26, %3=x20, %4=x19)
@[expose] def fallbackQSort3_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .pure .trunc64to32 [5],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure .zext32to64 [3]  -- %11
    ],
    term := .condBr (.flags .GT 1) 1 [0, 10, 9, 8, 7] 34 [] }

-- Block 34 (no params)
@[expose] def fallbackQSort3_ir_34 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 46 [] }

-- Block 35 (%0=x16, %1=x13, %2=x11, %3=x27, %4=x2, %5=x8, %6=x3, %7=x20, %8=x10, %9=x21, %10=x26, %11=x19, %12=x28)
@[expose] def fallbackQSort3_ir_35 : BasicBlock :=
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
    term := .condBr (.flags .LT 1) 33 [17, 11, 10, 13, 9] 36 [18, 16, 15, 14, 19, 0, 13, 12, 8, 11, 10, 9] }

-- Block 36 (%0=x11, %1=x2, %2=x8, %3=x3, %4=x13, %5=x9, %6=x20, %7=x10, %8=x28, %9=x21, %10=x26, %11=x19)
@[expose] def fallbackQSort3_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1],  -- %19
      .pure (.csel32 .LT) [5, 2, 0],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure .zext32to64 [3]  -- %24
    ],
    term := .condBr (.flags .LT 1) 39 [21, 20, 19, 24, 22, 23, 18, 16, 15, 14, 13] 37 [22, 0, 18, 17, 21, 20, 19, 24, 23, 16, 15, 14, 13] }

-- Block 37 (%0=x8, %1=x14, %2=x20, %3=x10, %4=x3, %5=x13, %6=x9, %7=x11, %8=x2, %9=x28, %10=x21, %11=x26, %12=x19)
@[expose] def fallbackQSort3_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure (.shl64Imm 2) [12],  -- %16
      .pure .add64 [14, 0],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure .sext32to64 [5],  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [20, 0],  -- %23
      .pure .zext32to64 [3]  -- %24
    ],
    term := .jump 38 [1, 7, 0, 20, 19, 18, 17, 24, 16, 22, 15, 14, 13, 12] }

-- Block 38 (%0=x12, %1=x10, %2=x14, %3=x3, %4=x13, %5=x9, %6=x11, %7=x8, %8=x2, %9=x20, %10=x28, %11=x21, %12=x26, %13=x19)
@[expose] def fallbackQSort3_ir_38 : BasicBlock :=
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
    term := .condBr (.flags .HI 5) 38 [1, 3, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] 39 [23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] }

-- Block 39 (%0=x3, %1=x13, %2=x9, %3=x11, %4=x8, %5=x2, %6=x20, %7=x28, %8=x21, %9=x26, %10=x19)
@[expose] def fallbackQSort3_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .sub32 [3, 0],  -- %17
      .pure .subFlags32 [4, 1],  -- %18
      .pure (.csel32 .LT) [5, 2, 0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .pure .zext32to64 [6],  -- %23
      .pure .zext32to64 [4],  -- %24
      .pure .zext32to64 [8]  -- %25
    ],
    term := .condBr (.flags .LT 3) 42 [25, 2, 22, 21, 20, 18, 17, 16, 19, 15] 40 [25, 1, 19, 21, 0, 22, 20, 18, 17, 16, 15] }

-- Block 40 (%0=x3, %1=x13, %2=x20, %3=x8, %4=x9, %5=x11, %6=x2, %7=x28, %8=x21, %9=x26, %10=x19)
@[expose] def fallbackQSort3_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure (.const64 0x4#64) [],  -- %14
      .pure .add64 [12, 0],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .sext32to64 [0],  -- %17
      .pure (.shl64Imm 2) [0],  -- %18
      .pure .add64 [16, 0],  -- %19
      .pure .sext32to64 [6],  -- %20
      .pure (.shl64Imm 2) [0],  -- %21
      .pure .add64 [6, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 41 [4, 7, 0, 26, 22, 21, 23, 20, 19, 18, 17, 24, 16] }

-- Block 41 (%0=x12, %1=x10, %2=x13, %3=x3, %4=x9, %5=x11, %6=x8, %7=x2, %8=x28, %9=x21, %10=x26, %11=x20, %12=x19)
@[expose] def fallbackQSort3_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 12,  -- %13
      .load .W32 false false 12,  -- %14
      .pure .trunc64to32 [12],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .subFlags32 [2, 1],  -- %20
      .pure (.const64 0x4#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .store .W32 21 9,  -- effect
      .pure (.const64 0x4#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .store .W32 24 10,  -- effect
      .pure .zext32to64 [7]  -- %25
    ],
    term := .condBr (.flags .HI 5) 41 [1, 3, 0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] 42 [22, 21, 20, 19, 18, 17, 16, 15, 14, 13] }

-- Block 42 (%0=x3, %1=x9, %2=x11, %3=x8, %4=x2, %5=x28, %6=x21, %7=x26, %8=x20, %9=x19)
@[expose] def fallbackQSort3_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .orn32 [1, 0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [4, 0],  -- %17
      .pure .trunc64to32 [14],  -- %18
      .pure .add32 [0, 3],  -- %19
      .pure .trunc64to32 [15],  -- %20
      .pure .add32 [0, 5],  -- %21
      .pure .trunc64to32 [21],  -- %22
      .pure .sub32 [0, 5],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure .add32 [3, 0],  -- %25
      .pure .sub32 [6, 2],  -- %26
      .pure .subFlags32 [7, 3],  -- %27
      .pure .zext32to64 [10],  -- %28
      .pure .zext32to64 [3],  -- %29
      .pure .zext32to64 [4],  -- %30
      .pure .zext32to64 [13]  -- %31
    ],
    term := .condBr (.flags .LE 4) 44 [26, 3, 27, 2, 25, 24, 23, 22] 43 [26, 1, 0, 31, 25, 24, 23, 22] }

-- Block 43 (%0=x28, %1=x8, %2=x9, %3=x3, %4=x21, %5=x26, %6=x20, %7=x19)
@[expose] def fallbackQSort3_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure (.shl64Imm 2) [8],  -- %9
      .pure .add64 [1, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0  -- effect
    ],
    term := .jump 45 [11, 9, 8, 7, 6, 5, 4] }

-- Block 44 (%0=x28, %1=x9, %2=x2, %3=x8, %4=x21, %5=x26, %6=x20, %7=x19)
@[expose] def fallbackQSort3_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 400) [],  -- %8
      .pure (.shl64Imm 2) [8],  -- %9
      .pure .add64 [1, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [10],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure .zext32to64 [3],  -- %18
      .pure .zext32to64 [1]  -- %19
    ],
    term := .jump 45 [19, 1, 0, 15, 14, 13, 12] }

-- Block 45 (%0=x28, %1=x9, %2=x3, %3=x21, %4=x26, %5=x20, %6=x19)
@[expose] def fallbackQSort3_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure (.allocaAddr 0 404) [],  -- %13
      .pure .zext32to64 [4],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [2, 0],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4) [],  -- %18
      .pure .zext32to64 [9],  -- %19
      .pure (.shl64Imm 2) [0],  -- %20
      .pure .add64 [2, 0],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %23
      .pure .sub32 [11, 0],  -- %24
      .pure .subFlags32 [12, 1],  -- %25
      .pure .zext32to64 [13]  -- %26
    ],
    term := .condBr (.flags .GT 1) 1 [0, 23, 22, 21, 20] 46 [] }

-- Block 46 (no params)
@[expose] def fallbackQSort3_ir_46 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def fallbackQSort3IR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [812],
    blocks := (List.append (List.append [fallbackQSort3_ir_0, fallbackQSort3_ir_1, fallbackQSort3_ir_2, fallbackQSort3_ir_3, fallbackQSort3_ir_4, fallbackQSort3_ir_5, fallbackQSort3_ir_6, fallbackQSort3_ir_7, fallbackQSort3_ir_8, fallbackQSort3_ir_9, fallbackQSort3_ir_10] [fallbackQSort3_ir_11, fallbackQSort3_ir_12, fallbackQSort3_ir_13, fallbackQSort3_ir_14, fallbackQSort3_ir_15, fallbackQSort3_ir_16, fallbackQSort3_ir_17, fallbackQSort3_ir_18, fallbackQSort3_ir_19, fallbackQSort3_ir_20, fallbackQSort3_ir_21, fallbackQSort3_ir_22]) (List.append [fallbackQSort3_ir_23, fallbackQSort3_ir_24, fallbackQSort3_ir_25, fallbackQSort3_ir_26, fallbackQSort3_ir_27, fallbackQSort3_ir_28, fallbackQSort3_ir_29, fallbackQSort3_ir_30, fallbackQSort3_ir_31, fallbackQSort3_ir_32, fallbackQSort3_ir_33, fallbackQSort3_ir_34] [fallbackQSort3_ir_35, fallbackQSort3_ir_36, fallbackQSort3_ir_37, fallbackQSort3_ir_38, fallbackQSort3_ir_39, fallbackQSort3_ir_40, fallbackQSort3_ir_41, fallbackQSort3_ir_42, fallbackQSort3_ir_43, fallbackQSort3_ir_44, fallbackQSort3_ir_45, fallbackQSort3_ir_46])) }

private def fallbackQSort3BlockOffs : List Nat := (List.append (List.append [0, 76, 84, 92, 116, 144, 148, 192, 200, 212, 216] [252, 260, 264, 296, 312, 316, 332, 336, 364, 372, 384, 392]) (List.append [400, 412, 428, 432, 452, 456, 488, 492, 520, 524, 532, 544] [548, 560, 584, 600, 628, 652, 672, 700, 736, 744, 756, 780]))

private def fallbackQSort3Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], fallbackQSort3_blkBytes_0), ([], fallbackQSort3_blkBytes_1), ([], fallbackQSort3_blkBytes_2), ([], fallbackQSort3_blkBytes_3), ([], fallbackQSort3_blkBytes_4), ([], fallbackQSort3_blkBytes_5), ([], fallbackQSort3_blkBytes_6), ([], fallbackQSort3_blkBytes_7), ([], fallbackQSort3_blkBytes_8), ([], fallbackQSort3_blkBytes_9), ([], fallbackQSort3_blkBytes_10)] [([], fallbackQSort3_blkBytes_11), ([], fallbackQSort3_blkBytes_12), ([], fallbackQSort3_blkBytes_13), ([], fallbackQSort3_blkBytes_14), ([], fallbackQSort3_blkBytes_15), ([], fallbackQSort3_blkBytes_16), ([], fallbackQSort3_blkBytes_17), ([], fallbackQSort3_blkBytes_18), ([], fallbackQSort3_blkBytes_19), ([], fallbackQSort3_blkBytes_20), ([], fallbackQSort3_blkBytes_21), ([], fallbackQSort3_blkBytes_22)]) (List.append [([], fallbackQSort3_blkBytes_23), ([], fallbackQSort3_blkBytes_24), ([], fallbackQSort3_blkBytes_25), ([], fallbackQSort3_blkBytes_26), ([], fallbackQSort3_blkBytes_27), ([], fallbackQSort3_blkBytes_28), ([], fallbackQSort3_blkBytes_29), ([], fallbackQSort3_blkBytes_30), ([], fallbackQSort3_blkBytes_31), ([], fallbackQSort3_blkBytes_32), ([], fallbackQSort3_blkBytes_33), ([], fallbackQSort3_blkBytes_34)] [([], fallbackQSort3_blkBytes_35), ([], fallbackQSort3_blkBytes_36), ([], fallbackQSort3_blkBytes_37), ([], fallbackQSort3_blkBytes_38), ([], fallbackQSort3_blkBytes_39), ([], fallbackQSort3_blkBytes_40), ([], fallbackQSort3_blkBytes_41), ([], fallbackQSort3_blkBytes_42), ([], fallbackQSort3_blkBytes_43), ([], fallbackQSort3_blkBytes_44), ([], fallbackQSort3_blkBytes_45), ([], fallbackQSort3_blkBytes_46)]))

private def fallbackQSort3Tail : List (BitVec 8) := []

private theorem fallbackQSort3_meta_ok :
    checkFnCertMeta fallbackQSort3Atom fallbackQSort3MachCFG fallbackQSort3Hints fallbackQSort3IR fallbackQSort3Chunks fallbackQSort3Tail fallbackQSort3BlockOffs = true := by
  decide +kernel

private theorem fallbackQSort3_blk0_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_0 fallbackQSort3_blk_0 = true := by
  decide +kernel
private theorem fallbackQSort3_blk0_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 0 fallbackQSort3_blk_0 == some fallbackQSort3_ir_0) = true := by
  decide +kernel
private theorem fallbackQSort3_blk1_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_1 fallbackQSort3_blk_1 = true := by
  decide +kernel
private theorem fallbackQSort3_blk1_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 1 fallbackQSort3_blk_1 == some fallbackQSort3_ir_1) = true := by
  decide +kernel
private theorem fallbackQSort3_blk2_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_2 fallbackQSort3_blk_2 = true := by
  decide +kernel
private theorem fallbackQSort3_blk2_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 2 fallbackQSort3_blk_2 == some fallbackQSort3_ir_2) = true := by
  decide +kernel
private theorem fallbackQSort3_blk3_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_3 fallbackQSort3_blk_3 = true := by
  decide +kernel
private theorem fallbackQSort3_blk3_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 3 fallbackQSort3_blk_3 == some fallbackQSort3_ir_3) = true := by
  decide +kernel
private theorem fallbackQSort3_blk4_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_4 fallbackQSort3_blk_4 = true := by
  decide +kernel
private theorem fallbackQSort3_blk4_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 4 fallbackQSort3_blk_4 == some fallbackQSort3_ir_4) = true := by
  decide +kernel
private theorem fallbackQSort3_blk5_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_5 fallbackQSort3_blk_5 = true := by
  decide +kernel
private theorem fallbackQSort3_blk5_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 5 fallbackQSort3_blk_5 == some fallbackQSort3_ir_5) = true := by
  decide +kernel
private theorem fallbackQSort3_blk6_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_6 fallbackQSort3_blk_6 = true := by
  decide +kernel
private theorem fallbackQSort3_blk6_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 6 fallbackQSort3_blk_6 == some fallbackQSort3_ir_6) = true := by
  decide +kernel
private theorem fallbackQSort3_blk7_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_7 fallbackQSort3_blk_7 = true := by
  decide +kernel
private theorem fallbackQSort3_blk7_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 7 fallbackQSort3_blk_7 == some fallbackQSort3_ir_7) = true := by
  decide +kernel
private theorem fallbackQSort3_blk8_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_8 fallbackQSort3_blk_8 = true := by
  decide +kernel
private theorem fallbackQSort3_blk8_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 8 fallbackQSort3_blk_8 == some fallbackQSort3_ir_8) = true := by
  decide +kernel
private theorem fallbackQSort3_blk9_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_9 fallbackQSort3_blk_9 = true := by
  decide +kernel
private theorem fallbackQSort3_blk9_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 9 fallbackQSort3_blk_9 == some fallbackQSort3_ir_9) = true := by
  decide +kernel
private theorem fallbackQSort3_blk10_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_10 fallbackQSort3_blk_10 = true := by
  decide +kernel
private theorem fallbackQSort3_blk10_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 10 fallbackQSort3_blk_10 == some fallbackQSort3_ir_10) = true := by
  decide +kernel
private theorem fallbackQSort3_blk11_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_11 fallbackQSort3_blk_11 = true := by
  decide +kernel
private theorem fallbackQSort3_blk11_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 11 fallbackQSort3_blk_11 == some fallbackQSort3_ir_11) = true := by
  decide +kernel
private theorem fallbackQSort3_blk12_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_12 fallbackQSort3_blk_12 = true := by
  decide +kernel
private theorem fallbackQSort3_blk12_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 12 fallbackQSort3_blk_12 == some fallbackQSort3_ir_12) = true := by
  decide +kernel
private theorem fallbackQSort3_blk13_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_13 fallbackQSort3_blk_13 = true := by
  decide +kernel
private theorem fallbackQSort3_blk13_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 13 fallbackQSort3_blk_13 == some fallbackQSort3_ir_13) = true := by
  decide +kernel
private theorem fallbackQSort3_blk14_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_14 fallbackQSort3_blk_14 = true := by
  decide +kernel
private theorem fallbackQSort3_blk14_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 14 fallbackQSort3_blk_14 == some fallbackQSort3_ir_14) = true := by
  decide +kernel
private theorem fallbackQSort3_blk15_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_15 fallbackQSort3_blk_15 = true := by
  decide +kernel
private theorem fallbackQSort3_blk15_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 15 fallbackQSort3_blk_15 == some fallbackQSort3_ir_15) = true := by
  decide +kernel
private theorem fallbackQSort3_blk16_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_16 fallbackQSort3_blk_16 = true := by
  decide +kernel
private theorem fallbackQSort3_blk16_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 16 fallbackQSort3_blk_16 == some fallbackQSort3_ir_16) = true := by
  decide +kernel
private theorem fallbackQSort3_blk17_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_17 fallbackQSort3_blk_17 = true := by
  decide +kernel
private theorem fallbackQSort3_blk17_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 17 fallbackQSort3_blk_17 == some fallbackQSort3_ir_17) = true := by
  decide +kernel
private theorem fallbackQSort3_blk18_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_18 fallbackQSort3_blk_18 = true := by
  decide +kernel
private theorem fallbackQSort3_blk18_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 18 fallbackQSort3_blk_18 == some fallbackQSort3_ir_18) = true := by
  decide +kernel
private theorem fallbackQSort3_blk19_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_19 fallbackQSort3_blk_19 = true := by
  decide +kernel
private theorem fallbackQSort3_blk19_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 19 fallbackQSort3_blk_19 == some fallbackQSort3_ir_19) = true := by
  decide +kernel
private theorem fallbackQSort3_blk20_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_20 fallbackQSort3_blk_20 = true := by
  decide +kernel
private theorem fallbackQSort3_blk20_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 20 fallbackQSort3_blk_20 == some fallbackQSort3_ir_20) = true := by
  decide +kernel
private theorem fallbackQSort3_blk21_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_21 fallbackQSort3_blk_21 = true := by
  decide +kernel
private theorem fallbackQSort3_blk21_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 21 fallbackQSort3_blk_21 == some fallbackQSort3_ir_21) = true := by
  decide +kernel
private theorem fallbackQSort3_blk22_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_22 fallbackQSort3_blk_22 = true := by
  decide +kernel
private theorem fallbackQSort3_blk22_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 22 fallbackQSort3_blk_22 == some fallbackQSort3_ir_22) = true := by
  decide +kernel
private theorem fallbackQSort3_blk23_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_23 fallbackQSort3_blk_23 = true := by
  decide +kernel
private theorem fallbackQSort3_blk23_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 23 fallbackQSort3_blk_23 == some fallbackQSort3_ir_23) = true := by
  decide +kernel
private theorem fallbackQSort3_blk24_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_24 fallbackQSort3_blk_24 = true := by
  decide +kernel
private theorem fallbackQSort3_blk24_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 24 fallbackQSort3_blk_24 == some fallbackQSort3_ir_24) = true := by
  decide +kernel
private theorem fallbackQSort3_blk25_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_25 fallbackQSort3_blk_25 = true := by
  decide +kernel
private theorem fallbackQSort3_blk25_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 25 fallbackQSort3_blk_25 == some fallbackQSort3_ir_25) = true := by
  decide +kernel
private theorem fallbackQSort3_blk26_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_26 fallbackQSort3_blk_26 = true := by
  decide +kernel
private theorem fallbackQSort3_blk26_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 26 fallbackQSort3_blk_26 == some fallbackQSort3_ir_26) = true := by
  decide +kernel
private theorem fallbackQSort3_blk27_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_27 fallbackQSort3_blk_27 = true := by
  decide +kernel
private theorem fallbackQSort3_blk27_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 27 fallbackQSort3_blk_27 == some fallbackQSort3_ir_27) = true := by
  decide +kernel
private theorem fallbackQSort3_blk28_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_28 fallbackQSort3_blk_28 = true := by
  decide +kernel
private theorem fallbackQSort3_blk28_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 28 fallbackQSort3_blk_28 == some fallbackQSort3_ir_28) = true := by
  decide +kernel
private theorem fallbackQSort3_blk29_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_29 fallbackQSort3_blk_29 = true := by
  decide +kernel
private theorem fallbackQSort3_blk29_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 29 fallbackQSort3_blk_29 == some fallbackQSort3_ir_29) = true := by
  decide +kernel
private theorem fallbackQSort3_blk30_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_30 fallbackQSort3_blk_30 = true := by
  decide +kernel
private theorem fallbackQSort3_blk30_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 30 fallbackQSort3_blk_30 == some fallbackQSort3_ir_30) = true := by
  decide +kernel
private theorem fallbackQSort3_blk31_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_31 fallbackQSort3_blk_31 = true := by
  decide +kernel
private theorem fallbackQSort3_blk31_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 31 fallbackQSort3_blk_31 == some fallbackQSort3_ir_31) = true := by
  decide +kernel
private theorem fallbackQSort3_blk32_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_32 fallbackQSort3_blk_32 = true := by
  decide +kernel
private theorem fallbackQSort3_blk32_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 32 fallbackQSort3_blk_32 == some fallbackQSort3_ir_32) = true := by
  decide +kernel
private theorem fallbackQSort3_blk33_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_33 fallbackQSort3_blk_33 = true := by
  decide +kernel
private theorem fallbackQSort3_blk33_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 33 fallbackQSort3_blk_33 == some fallbackQSort3_ir_33) = true := by
  decide +kernel
private theorem fallbackQSort3_blk34_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_34 fallbackQSort3_blk_34 = true := by
  decide +kernel
private theorem fallbackQSort3_blk34_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 34 fallbackQSort3_blk_34 == some fallbackQSort3_ir_34) = true := by
  decide +kernel
private theorem fallbackQSort3_blk35_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_35 fallbackQSort3_blk_35 = true := by
  decide +kernel
private theorem fallbackQSort3_blk35_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 35 fallbackQSort3_blk_35 == some fallbackQSort3_ir_35) = true := by
  decide +kernel
private theorem fallbackQSort3_blk36_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_36 fallbackQSort3_blk_36 = true := by
  decide +kernel
private theorem fallbackQSort3_blk36_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 36 fallbackQSort3_blk_36 == some fallbackQSort3_ir_36) = true := by
  decide +kernel
private theorem fallbackQSort3_blk37_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_37 fallbackQSort3_blk_37 = true := by
  decide +kernel
private theorem fallbackQSort3_blk37_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 37 fallbackQSort3_blk_37 == some fallbackQSort3_ir_37) = true := by
  decide +kernel
private theorem fallbackQSort3_blk38_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_38 fallbackQSort3_blk_38 = true := by
  decide +kernel
private theorem fallbackQSort3_blk38_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 38 fallbackQSort3_blk_38 == some fallbackQSort3_ir_38) = true := by
  decide +kernel
private theorem fallbackQSort3_blk39_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_39 fallbackQSort3_blk_39 = true := by
  decide +kernel
private theorem fallbackQSort3_blk39_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 39 fallbackQSort3_blk_39 == some fallbackQSort3_ir_39) = true := by
  decide +kernel
private theorem fallbackQSort3_blk40_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_40 fallbackQSort3_blk_40 = true := by
  decide +kernel
private theorem fallbackQSort3_blk40_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 40 fallbackQSort3_blk_40 == some fallbackQSort3_ir_40) = true := by
  decide +kernel
private theorem fallbackQSort3_blk41_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_41 fallbackQSort3_blk_41 = true := by
  decide +kernel
private theorem fallbackQSort3_blk41_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 41 fallbackQSort3_blk_41 == some fallbackQSort3_ir_41) = true := by
  decide +kernel
private theorem fallbackQSort3_blk42_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_42 fallbackQSort3_blk_42 = true := by
  decide +kernel
private theorem fallbackQSort3_blk42_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 42 fallbackQSort3_blk_42 == some fallbackQSort3_ir_42) = true := by
  decide +kernel
private theorem fallbackQSort3_blk43_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_43 fallbackQSort3_blk_43 = true := by
  decide +kernel
private theorem fallbackQSort3_blk43_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 43 fallbackQSort3_blk_43 == some fallbackQSort3_ir_43) = true := by
  decide +kernel
private theorem fallbackQSort3_blk44_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_44 fallbackQSort3_blk_44 = true := by
  decide +kernel
private theorem fallbackQSort3_blk44_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 44 fallbackQSort3_blk_44 == some fallbackQSort3_ir_44) = true := by
  decide +kernel
private theorem fallbackQSort3_blk45_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_45 fallbackQSort3_blk_45 = true := by
  decide +kernel
private theorem fallbackQSort3_blk45_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 45 fallbackQSort3_blk_45 == some fallbackQSort3_ir_45) = true := by
  decide +kernel
private theorem fallbackQSort3_blk46_mach :
    checkFnMachBlockBytes fallbackQSort3Atom.relocs fallbackQSort3_blkBytes_46 fallbackQSort3_blk_46 = true := by
  decide +kernel
private theorem fallbackQSort3_blk46_lift :
    (liftFnBlockFast fallbackQSort3BlockOffs fallbackQSort3Hints 46 fallbackQSort3_blk_46 == some fallbackQSort3_ir_46) = true := by
  decide +kernel

theorem fallbackQSort3_decompiled :
    checkFnDecompiled fallbackQSort3Atom fallbackQSort3MachCFG fallbackQSort3Hints fallbackQSort3IR = true :=
  checkFnDecompiled_of_perBlock fallbackQSort3Chunks fallbackQSort3Tail fallbackQSort3BlockOffs fallbackQSort3_meta_ok
    (ListForall2.append (ListForall2.append (.cons fallbackQSort3_blk0_mach (.cons fallbackQSort3_blk1_mach (.cons fallbackQSort3_blk2_mach (.cons fallbackQSort3_blk3_mach (.cons fallbackQSort3_blk4_mach (.cons fallbackQSort3_blk5_mach (.cons fallbackQSort3_blk6_mach (.cons fallbackQSort3_blk7_mach (.cons fallbackQSort3_blk8_mach (.cons fallbackQSort3_blk9_mach (.cons fallbackQSort3_blk10_mach .nil))))))))))) (.cons fallbackQSort3_blk11_mach (.cons fallbackQSort3_blk12_mach (.cons fallbackQSort3_blk13_mach (.cons fallbackQSort3_blk14_mach (.cons fallbackQSort3_blk15_mach (.cons fallbackQSort3_blk16_mach (.cons fallbackQSort3_blk17_mach (.cons fallbackQSort3_blk18_mach (.cons fallbackQSort3_blk19_mach (.cons fallbackQSort3_blk20_mach (.cons fallbackQSort3_blk21_mach (.cons fallbackQSort3_blk22_mach .nil))))))))))))) (ListForall2.append (.cons fallbackQSort3_blk23_mach (.cons fallbackQSort3_blk24_mach (.cons fallbackQSort3_blk25_mach (.cons fallbackQSort3_blk26_mach (.cons fallbackQSort3_blk27_mach (.cons fallbackQSort3_blk28_mach (.cons fallbackQSort3_blk29_mach (.cons fallbackQSort3_blk30_mach (.cons fallbackQSort3_blk31_mach (.cons fallbackQSort3_blk32_mach (.cons fallbackQSort3_blk33_mach (.cons fallbackQSort3_blk34_mach .nil)))))))))))) (.cons fallbackQSort3_blk35_mach (.cons fallbackQSort3_blk36_mach (.cons fallbackQSort3_blk37_mach (.cons fallbackQSort3_blk38_mach (.cons fallbackQSort3_blk39_mach (.cons fallbackQSort3_blk40_mach (.cons fallbackQSort3_blk41_mach (.cons fallbackQSort3_blk42_mach (.cons fallbackQSort3_blk43_mach (.cons fallbackQSort3_blk44_mach (.cons fallbackQSort3_blk45_mach (.cons fallbackQSort3_blk46_mach .nil))))))))))))))
    (ListForall2.append_zipIdx 23 (ListForall2.append_zipIdx 11 (.cons fallbackQSort3_blk0_lift (.cons fallbackQSort3_blk1_lift (.cons fallbackQSort3_blk2_lift (.cons fallbackQSort3_blk3_lift (.cons fallbackQSort3_blk4_lift (.cons fallbackQSort3_blk5_lift (.cons fallbackQSort3_blk6_lift (.cons fallbackQSort3_blk7_lift (.cons fallbackQSort3_blk8_lift (.cons fallbackQSort3_blk9_lift (.cons fallbackQSort3_blk10_lift .nil))))))))))) (.cons fallbackQSort3_blk11_lift (.cons fallbackQSort3_blk12_lift (.cons fallbackQSort3_blk13_lift (.cons fallbackQSort3_blk14_lift (.cons fallbackQSort3_blk15_lift (.cons fallbackQSort3_blk16_lift (.cons fallbackQSort3_blk17_lift (.cons fallbackQSort3_blk18_lift (.cons fallbackQSort3_blk19_lift (.cons fallbackQSort3_blk20_lift (.cons fallbackQSort3_blk21_lift (.cons fallbackQSort3_blk22_lift .nil))))))))))))) (ListForall2.append_zipIdx 35 (.cons fallbackQSort3_blk23_lift (.cons fallbackQSort3_blk24_lift (.cons fallbackQSort3_blk25_lift (.cons fallbackQSort3_blk26_lift (.cons fallbackQSort3_blk27_lift (.cons fallbackQSort3_blk28_lift (.cons fallbackQSort3_blk29_lift (.cons fallbackQSort3_blk30_lift (.cons fallbackQSort3_blk31_lift (.cons fallbackQSort3_blk32_lift (.cons fallbackQSort3_blk33_lift (.cons fallbackQSort3_blk34_lift .nil)))))))))))) (.cons fallbackQSort3_blk35_lift (.cons fallbackQSort3_blk36_lift (.cons fallbackQSort3_blk37_lift (.cons fallbackQSort3_blk38_lift (.cons fallbackQSort3_blk39_lift (.cons fallbackQSort3_blk40_lift (.cons fallbackQSort3_blk41_lift (.cons fallbackQSort3_blk42_lift (.cons fallbackQSort3_blk43_lift (.cons fallbackQSort3_blk44_lift (.cons fallbackQSort3_blk45_lift (.cons fallbackQSort3_blk46_lift .nil))))))))))))))

theorem fallbackQSort3_all64 : fallbackQSort3Hints.allBlockIn64 = true := by
  decide +kernel

theorem fallbackQSort3_relocs_eq : fallbackQSort3Atom.relocs = [{ offset := 0x58, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x7c, kind := .call26, target := .atom fallbackSimpleSortAtomId 0, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom fallbackSimpleSortAtomId 0 => [0x7c]
--   .sym "BZ2_bz__AssertH__fail" false => [0x58]
theorem fallbackQSort3_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x58, 0x7c], pl.veneerAt fallbackQSort3Atom.id off = none) :
    ∀ r ∈ fallbackQSort3Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt fallbackQSort3Atom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (fallbackQSort3Atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x58, 0x7c].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem fallbackQSort3_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt fallbackQSort3Atom.id off = none)
    (hoffs : (fallbackQSort3Atom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ fallbackQSort3Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt fallbackQSort3Atom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.fallbackQSort3
