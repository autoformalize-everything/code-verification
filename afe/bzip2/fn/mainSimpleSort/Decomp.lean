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
# Decompiled `LowIR` + Translation Certificate for `mainSimpleSort` (`.text.mainSimpleSort`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.mainSimpleSort

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

-- SymId 0: atom:mainGtUAtomId (6 args -> 1 rets)
-- SymId 1: atom:incsAtomId (0 args -> 0 rets)

private def mainSimpleSort_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0x83#8, 0x02#8, 0xd1#8, 0xa9#8, 0x00#8, 0x04#8, 0x4b#8, 0xfd#8, 0x7b#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x01#8, 0x91#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0xfc#8, 0x6f#8, 0x05#8, 0xa9#8, 0xfa#8, 0x67#8, 0x06#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x07#8, 0xa9#8, 0xf6#8, 0x57#8, 0x08#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x09#8, 0xa9#8, 0xa3#8, 0xc3#8, 0x1f#8, 0xb8#8, 0xe4#8, 0x07#8, 0x00#8, 0xb9#8, 0x8b#8, 0x10#8, 0x00#8, 0x54#8]

@[expose] def mainSimpleSort_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 160#12 false },
      { inst := .addSubShift .W32 .SUB (.gpr 9#5) (.gpr 5#5) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 64#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x50#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x60#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x70#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x80#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x90#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.sp) 0x4#64) }
    ],
    term := some { inst := .bCond .LT 0x210#64 } }

private def mainSimpleSort_blkBytes_1 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x07#8, 0xaa#8, 0xf4#8, 0x03#8, 0x06#8, 0x2a#8, 0xf7#8, 0x03#8, 0x02#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def mainSimpleSort_blk_1 : FnMachBlock :=
  { startOff := 52,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .nop, reloc := .adrpAdd 1 (.atom incsAtomId 0) 0 (.gpr 10#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 }
    ],
    term := none }

private def mainSimpleSort_blkBytes_2 : List (BitVec 8) :=
  [0x4b#8, 0x45#8, 0x40#8, 0xb8#8, 0x08#8, 0x05#8, 0x00#8, 0xd1#8, 0x7f#8, 0x01#8, 0x09#8, 0x6b#8, 0xad#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSimpleSort_blk_2 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.PostIndex (.gpr 10#5) 0x4#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xfffffffffffffff4#64 } }

private def mainSimpleSort_blkBytes_3 : List (BitVec 8) :=
  [0xe8#8, 0x0e#8, 0x00#8, 0xb4#8]

@[expose] def mainSimpleSort_blk_3 : FnMachBlock :=
  { startOff := 100,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x1dc#64 } }

private def mainSimpleSort_blkBytes_4 : List (BitVec 8) :=
  [0xa9#8, 0x7c#8, 0x40#8, 0x93#8, 0xe8#8, 0x03#8, 0x08#8, 0xcb#8, 0xe8#8, 0x0b#8, 0x00#8, 0xf9#8, 0xa9#8, 0x83#8, 0x1e#8, 0xf8#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSimpleSort_blk_4 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 5#5) 0 31 },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x10#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def mainSimpleSort_blkBytes_5 : List (BitVec 8) :=
  [0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xed#8, 0x0d#8, 0x00#8, 0x54#8]

@[expose] def mainSimpleSort_blk_5 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LE 0x1bc#64 } }

private def mainSimpleSort_blkBytes_6 : List (BitVec 8) :=
  [0xe9#8, 0x0b#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x2a#8, 0x05#8, 0x00#8, 0xd1#8, 0xe9#8, 0x07#8, 0x00#8, 0xf9#8, 0x29#8, 0x05#8, 0x00#8, 0xd1#8, 0xe9#8, 0x0b#8, 0x00#8, 0xf9#8, 0x1a#8, 0x79#8, 0x6a#8, 0xb8#8, 0xe9#8, 0x07#8, 0x40#8, 0xb9#8, 0x48#8, 0x03#8, 0x09#8, 0x0b#8, 0x2a#8, 0x09#8, 0x00#8, 0x11#8, 0xa9#8, 0x43#8, 0x1e#8, 0xb8#8, 0x1c#8, 0x7d#8, 0x40#8, 0x93#8, 0x28#8, 0x05#8, 0x00#8, 0x11#8, 0xea#8, 0xa3#8, 0x03#8, 0x29#8, 0xea#8, 0x03#8, 0x1c#8, 0xaa#8, 0x10#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSimpleSort_blk_6 : FnMachBlock :=
  { startOff := 136,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x10#64) },
      { inst := .nop, reloc := .adrpAdd 1 (.atom incsAtomId 0) 0 (.gpr 8#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 9#5) 1#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.RegOffset (.gpr 8#5) (.gpr 10#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x4#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 9#5) 2#12 false },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe4#64) },
      { inst := .bitfield .W64 .SBFM (.gpr 28#5) (.gpr 8#5) 0 31 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 9#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 8#5) (.Offset (.sp) 0x1c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.gpr 28#5) .LSL 0 }
    ],
    term := some { inst := .b 0x40#64 } }

private def mainSimpleSort_blkBytes_7 : List (BitVec 8) :=
  [0x48#8, 0x03#8, 0x1b#8, 0x0b#8, 0x1b#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def mainSimpleSort_blk_7 : FnMachBlock :=
  { startOff := 204,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 27#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 27#5) (.gpr 8#5) 0 31 }
    ],
    term := none }

private def mainSimpleSort_blkBytes_8 : List (BitVec 8) :=
  [0xa9#8, 0x43#8, 0x5e#8, 0xb8#8, 0x35#8, 0x7b#8, 0x3b#8, 0xb8#8, 0xaa#8, 0x03#8, 0x5f#8, 0xf8#8, 0x68#8, 0x02#8, 0x40#8, 0xb9#8, 0x29#8, 0x0d#8, 0x00#8, 0x11#8, 0x4a#8, 0x0d#8, 0x00#8, 0x91#8, 0xa9#8, 0x43#8, 0x1e#8, 0xb8#8, 0xe9#8, 0x23#8, 0x40#8, 0xb9#8, 0x2b#8, 0x0d#8, 0x00#8, 0x11#8, 0xe9#8, 0x1f#8, 0x40#8, 0xb9#8, 0x29#8, 0x0d#8, 0x00#8, 0x11#8, 0xe9#8, 0xaf#8, 0x03#8, 0x29#8, 0xe8#8, 0x09#8, 0xf8#8, 0x37#8]

@[expose] def mainSimpleSort_blk_8 : FnMachBlock :=
  { startOff := 212,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe4#64) },
      { inst := .str .W32 (.gpr 21#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .UXTX 2) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 3#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 3#12 false },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 3#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 3#12 false },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.sp) 0x1c#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 31 0x13c#64 } }

private def mainSimpleSort_blkBytes_9 : List (BitVec 8) :=
  [0xa8#8, 0x83#8, 0x5e#8, 0xf8#8, 0x5f#8, 0x01#8, 0x08#8, 0xeb#8, 0x6c#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def mainSimpleSort_blk_9 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffff6c#64 } }

private def mainSimpleSort_blkBytes_10 : List (BitVec 8) :=
  [0x35#8, 0x7b#8, 0x6a#8, 0xb8#8, 0xb6#8, 0x43#8, 0x5e#8, 0xb8#8, 0xaa#8, 0x03#8, 0x1f#8, 0xf8#8]

@[expose] def mainSimpleSort_blk_10 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.RegOffset (.gpr 25#5) (.gpr 10#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 22#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe4#64) },
      { inst := .str .X64 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := none }

private def mainSimpleSort_blkBytes_11 : List (BitVec 8) :=
  [0x28#8, 0xdb#8, 0x76#8, 0xb8#8, 0xa4#8, 0xc3#8, 0x5f#8, 0xb8#8, 0xa1#8, 0x02#8, 0x14#8, 0x0b#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xe3#8, 0x03#8, 0x17#8, 0xaa#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x01#8, 0x14#8, 0x0b#8, 0xdb#8, 0x7e#8, 0x40#8, 0x93#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0x08#8, 0x01#8, 0x00#8, 0x36#8]

@[expose] def mainSimpleSort_blk_11 : FnMachBlock :=
  { startOff := 288,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 22#5) .SXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 21#5) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 20#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 27#5) (.gpr 22#5) 0 31 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom mainGtUAtomId 0) 6 1 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x20#64 } }

private def mainSimpleSort_blkBytes_12 : List (BitVec 8) :=
  [0x48#8, 0x03#8, 0x16#8, 0x0b#8, 0x29#8, 0x7b#8, 0x7b#8, 0xb8#8, 0x7f#8, 0x03#8, 0x1c#8, 0x6b#8, 0x76#8, 0x03#8, 0x1a#8, 0x4b#8, 0x29#8, 0xdb#8, 0x28#8, 0xb8#8, 0x0a#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainSimpleSort_blk_12 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 22#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 27#5) (.gpr 28#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 22#5) (.gpr 27#5) (.gpr 26#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 25#5) (.gpr 8#5) .SXTW 2) }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffc0#64 } }

private def mainSimpleSort_blkBytes_13 : List (BitVec 8) :=
  [0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSimpleSort_blk_13 : FnMachBlock :=
  { startOff := 356,
    insts := [
    ],
    term := some { inst := .b 0xc#64 } }

private def mainSimpleSort_blkBytes_14 : List (BitVec 8) :=
  [0x48#8, 0x03#8, 0x1b#8, 0x0b#8, 0x1b#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def mainSimpleSort_blk_14 : FnMachBlock :=
  { startOff := 360,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 27#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 27#5) (.gpr 8#5) 0 31 }
    ],
    term := none }

private def mainSimpleSort_blkBytes_15 : List (BitVec 8) :=
  [0xa8#8, 0xa7#8, 0x7e#8, 0xa9#8, 0x35#8, 0x7b#8, 0x3b#8, 0xb8#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x0a#8, 0xf8#8, 0xff#8, 0x54#8]

@[expose] def mainSimpleSort_blk_15 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .str .W32 (.gpr 21#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .UXTX 2) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffff00#64 } }

private def mainSimpleSort_blkBytes_16 : List (BitVec 8) :=
  [0x28#8, 0x0b#8, 0x09#8, 0x8b#8, 0xf6#8, 0x23#8, 0x40#8, 0xb9#8, 0x15#8, 0x05#8, 0x40#8, 0xb9#8]

@[expose] def mainSimpleSort_blk_16 : FnMachBlock :=
  { startOff := 384,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 25#5) (.gpr 9#5) .LSL 2 },
      { inst := .ldr .W32 .W32 false (.gpr 22#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.Offset (.gpr 8#5) 0x4#64) }
    ],
    term := none }

private def mainSimpleSort_blkBytes_17 : List (BitVec 8) :=
  [0x28#8, 0xdb#8, 0x76#8, 0xb8#8, 0xa4#8, 0xc3#8, 0x5f#8, 0xb8#8, 0xa1#8, 0x02#8, 0x14#8, 0x0b#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xe3#8, 0x03#8, 0x17#8, 0xaa#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x01#8, 0x14#8, 0x0b#8, 0xdb#8, 0x7e#8, 0x40#8, 0x93#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0x08#8, 0x01#8, 0x00#8, 0x36#8]

@[expose] def mainSimpleSort_blk_17 : FnMachBlock :=
  { startOff := 396,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 22#5) .SXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 21#5) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 20#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 27#5) (.gpr 22#5) 0 31 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom mainGtUAtomId 0) 6 1 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x20#64 } }

private def mainSimpleSort_blkBytes_18 : List (BitVec 8) :=
  [0x48#8, 0x03#8, 0x16#8, 0x0b#8, 0x29#8, 0x7b#8, 0x7b#8, 0xb8#8, 0x7f#8, 0x03#8, 0x1c#8, 0x6b#8, 0x76#8, 0x03#8, 0x1a#8, 0x4b#8, 0x29#8, 0xdb#8, 0x28#8, 0xb8#8, 0x0a#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainSimpleSort_blk_18 : FnMachBlock :=
  { startOff := 440,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 22#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 27#5) (.gpr 28#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 22#5) (.gpr 27#5) (.gpr 26#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 25#5) (.gpr 8#5) .SXTW 2) }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffc0#64 } }

private def mainSimpleSort_blkBytes_19 : List (BitVec 8) :=
  [0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSimpleSort_blk_19 : FnMachBlock :=
  { startOff := 464,
    insts := [
    ],
    term := some { inst := .b 0xc#64 } }

private def mainSimpleSort_blkBytes_20 : List (BitVec 8) :=
  [0x48#8, 0x03#8, 0x1b#8, 0x0b#8, 0x1b#8, 0x7d#8, 0x40#8, 0x93#8]

@[expose] def mainSimpleSort_blk_20 : FnMachBlock :=
  { startOff := 468,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 27#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 27#5) (.gpr 8#5) 0 31 }
    ],
    term := none }

private def mainSimpleSort_blkBytes_21 : List (BitVec 8) :=
  [0xa9#8, 0xa3#8, 0x7e#8, 0xa9#8, 0x35#8, 0x7b#8, 0x3b#8, 0xb8#8, 0x08#8, 0x09#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x8c#8, 0xf4#8, 0xff#8, 0x54#8]

@[expose] def mainSimpleSort_blk_21 : FnMachBlock :=
  { startOff := 476,
    insts := [
      { inst := .ldp .W64 false (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .str .W32 (.gpr 21#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 2#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffe90#64 } }

private def mainSimpleSort_blkBytes_22 : List (BitVec 8) :=
  [0x35#8, 0x7b#8, 0x68#8, 0xb8#8, 0xf6#8, 0x1f#8, 0x40#8, 0xb9#8]

@[expose] def mainSimpleSort_blk_22 : FnMachBlock :=
  { startOff := 496,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.RegOffset (.gpr 25#5) (.gpr 8#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 22#5) (.Offset (.sp) 0x1c#64) }
    ],
    term := none }

private def mainSimpleSort_blkBytes_23 : List (BitVec 8) :=
  [0x28#8, 0xdb#8, 0x76#8, 0xb8#8, 0xa4#8, 0xc3#8, 0x5f#8, 0xb8#8, 0xa1#8, 0x02#8, 0x14#8, 0x0b#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xe3#8, 0x03#8, 0x17#8, 0xaa#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x01#8, 0x14#8, 0x0b#8, 0xdb#8, 0x7e#8, 0x40#8, 0x93#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0x68#8, 0xf5#8, 0x07#8, 0x36#8]

@[expose] def mainSimpleSort_blk_23 : FnMachBlock :=
  { startOff := 504,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 22#5) .SXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 21#5) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 20#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 27#5) (.gpr 22#5) 0 31 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom mainGtUAtomId 0) 6 1 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0xfffffffffffffeac#64 } }

private def mainSimpleSort_blkBytes_24 : List (BitVec 8) :=
  [0x48#8, 0x03#8, 0x16#8, 0x0b#8, 0x29#8, 0x7b#8, 0x7b#8, 0xb8#8, 0x7f#8, 0x03#8, 0x1c#8, 0x6b#8, 0x76#8, 0x03#8, 0x1a#8, 0x4b#8, 0x29#8, 0xdb#8, 0x28#8, 0xb8#8, 0x0a#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainSimpleSort_blk_24 : FnMachBlock :=
  { startOff := 548,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 22#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 27#5) (.gpr 28#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 22#5) (.gpr 27#5) (.gpr 26#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 25#5) (.gpr 8#5) .SXTW 2) }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffc0#64 } }

private def mainSimpleSort_blkBytes_25 : List (BitVec 8) :=
  [0xa6#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSimpleSort_blk_25 : FnMachBlock :=
  { startOff := 572,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffe98#64 } }

private def mainSimpleSort_blkBytes_26 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x49#8, 0xa9#8, 0xf6#8, 0x57#8, 0x48#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x47#8, 0xa9#8, 0xfa#8, 0x67#8, 0x46#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x45#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x44#8, 0xa9#8, 0xff#8, 0x83#8, 0x02#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def mainSimpleSort_blk_26 : FnMachBlock :=
  { startOff := 576,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x90#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x80#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x70#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 160#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def mainSimpleSortMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom mainGtUAtomId 0, 6, 1), (.atom incsAtomId 0, 0, 0)],
    blocks := (List.append [mainSimpleSort_blk_0, mainSimpleSort_blk_1, mainSimpleSort_blk_2, mainSimpleSort_blk_3, mainSimpleSort_blk_4, mainSimpleSort_blk_5, mainSimpleSort_blk_6, mainSimpleSort_blk_7, mainSimpleSort_blk_8, mainSimpleSort_blk_9, mainSimpleSort_blk_10, mainSimpleSort_blk_11, mainSimpleSort_blk_12] [mainSimpleSort_blk_13, mainSimpleSort_blk_14, mainSimpleSort_blk_15, mainSimpleSort_blk_16, mainSimpleSort_blk_17, mainSimpleSort_blk_18, mainSimpleSort_blk_19, mainSimpleSort_blk_20, mainSimpleSort_blk_21, mainSimpleSort_blk_22, mainSimpleSort_blk_23, mainSimpleSort_blk_24, mainSimpleSort_blk_25, mainSimpleSort_blk_26]) }

@[expose] def mainSimpleSort_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 7#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 7#5, .i64), (.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 5#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 5#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false }
]

@[expose] def mainSimpleSort_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-160), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [], hasFlags := false }
]

@[expose] def mainSimpleSortHints : FnHints :=
  { layout := {
      frameSize := 160,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 60, .slot 0 64 8, .slot 1 72 8, .slot 2 80 8, .slot 3 88 8, .slot 4 96 8, .slot 5 104 8, .slot 6 112 8, .slot 7 120 8, .slot 8 128 8, .slot 9 136 8, .slot 10 144 8, .slot 11 152 8] },
    blockIns := (List.append mainSimpleSort_blockIns_c0 mainSimpleSort_blockIns_c1),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6, %7=x7)
@[expose] def mainSimpleSort_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %8
      .pure .trunc64to32 [4],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1],  -- %13
      .pure (.allocaAddr 0 60) [],  -- %14
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .pure .trunc64to32 [13],  -- %17
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %18
      .pure .trunc64to32 [14],  -- %19
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [9]  -- %20
    ],
    term := .condBr (.flags .LT 7) 26 [] 1 [13, 14, 18, 19, 20, 0, 15] }

-- Block 1 (%0=x7, %1=x6, %2=x2, %3=x1, %4=x0, %5=x9, %6=x5)
@[expose] def mainSimpleSort_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 10],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 11],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 12],  -- %17
      .pure (.symAddr 1 0) [],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure .zext32to64 [9]  -- %21
    ],
    term := .jump 2 [3, 1, 16, 15, 4, 0, 6, 8, 13] }

-- Block 2 (%0=x10, %1=x8, %2=x9, %3=x5, %4=x25, %5=x20, %6=x24, %7=x23, %8=x19)
@[expose] def mainSimpleSort_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 10,  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .sub64 [11, 0],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .sub32 [3, 0],  -- %15
      .pure .subFlags32 [4, 1]  -- %16
    ],
    term := .condBr (.flags .LE 0) 2 [6, 3, 14, 13, 12, 11, 10, 9, 8] 3 [3, 13, 12, 11, 10, 9, 8] }

-- Block 3 (%0=x8, %1=x5, %2=x25, %3=x20, %4=x24, %5=x23, %6=x19)
@[expose] def mainSimpleSort_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 26 [] 4 [5, 6, 4, 3, 2, 1, 0] }

-- Block 4 (%0=x5, %1=x8, %2=x25, %3=x20, %4=x24, %5=x23, %6=x19)
@[expose] def mainSimpleSort_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .sub64 [0, 7],  -- %9
      .pure (.allocaAddr 0 12) [],  -- %10
      .store .X64 0 1,  -- effect
      .pure (.allocaAddr 0 60) [],  -- %11
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .store .X64 0 6  -- effect
    ],
    term := .jump 6 [11, 10, 9, 8, 7] }

-- Block 5 (%0=x25, %1=x20, %2=x24, %3=x23, %4=x19)
@[expose] def mainSimpleSort_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .sub64 [1, 0],  -- %8
      .pure .subFlags64 [2, 1]  -- %9
    ],
    term := .condBr (.flags .LE 0) 26 [] 6 [9, 8, 7, 6, 5] }

-- Block 6 (%0=x25, %1=x20, %2=x24, %3=x23, %4=x19)
@[expose] def mainSimpleSort_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.symAddr 1 0) [],  -- %7
      .pure (.const64 0x1#64) [],  -- %8
      .pure .sub64 [2, 0],  -- %9
      .pure (.allocaAddr 0 4) [],  -- %10
      .store .X64 0 4,  -- effect
      .pure (.const64 0x1#64) [],  -- %11
      .pure .sub64 [5, 0],  -- %12
      .pure (.allocaAddr 0 12) [],  -- %13
      .store .X64 0 1,  -- effect
      .pure (.shl64Imm 2) [4],  -- %14
      .pure .add64 [7, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .load .W32 false false 0,  -- %18
      .pure .add32 [2, 0],  -- %19
      .pure (.const32 0x2#32) [],  -- %20
      .pure .add32 [2, 0],  -- %21
      .pure (.allocaAddr 0 60) [],  -- %22
      .pure (.const64 0xffffffffffffffe4#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [5],  -- %25
      .pure (.sbfm64 0 31) [0],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [9, 0],  -- %28
      .pure .zext32to64 [7],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure (.shl64Imm 32) [0],  -- %31
      .pure .or64 [2, 0],  -- %32
      .pure (.allocaAddr 0 24) [],  -- %33
      .store .X64 0 1,  -- effect
      .pure (.const64 0x0#64) [],  -- %34
      .pure .or64 [0, 8],  -- %35
      .pure .zext32to64 [19]  -- %36
    ],
    term := .jump 9 [1, 36, 35, 34, 33, 32, 0, 10] }

-- Block 7 (%0=x26, %1=x27, %2=x25, %3=x21, %4=x19, %5=x20, %6=x24, %7=x23, %8=x28)
@[expose] def mainSimpleSort_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure (.sbfm64 0 31) [0]  -- %13
    ],
    term := .jump 8 [11, 0, 10, 9, 8, 7, 6, 13, 5] }

-- Block 8 (%0=x25, %1=x27, %2=x21, %3=x19, %4=x20, %5=x24, %6=x23, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 60) [],  -- %9
      .pure (.const64 0xffffffffffffffe4#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.shl64Imm 2) [11],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 60) [],  -- %16
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .load .W32 false false 16,  -- %20
      .pure (.const32 0x3#32) [],  -- %21
      .pure .add32 [9, 0],  -- %22
      .pure (.const64 0x3#64) [],  -- %23
      .pure .add64 [4, 0],  -- %24
      .pure (.allocaAddr 0 60) [],  -- %25
      .pure (.const64 0xffffffffffffffe4#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .W32 0 5,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.const32 0x3#32) [],  -- %30
      .pure .add32 [1, 0],  -- %31
      .pure (.allocaAddr 0 24) [],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.const32 0x3#32) [],  -- %34
      .pure .add32 [1, 0],  -- %35
      .pure .zext32to64 [0],  -- %36
      .pure .zext32to64 [5],  -- %37
      .pure (.shl64Imm 32) [0],  -- %38
      .pure .or64 [2, 0],  -- %39
      .pure (.allocaAddr 0 24) [],  -- %40
      .store .X64 0 1,  -- effect
      .pure .zext32to64 [20]  -- %41
    ],
    term := .condBr (.bitOne64 0 31) 26 [] 9 [17, 41, 37, 36, 35, 38, 34, 33] }

-- Block 9 (%0=x10, %1=x25, %2=x20, %3=x24, %4=x23, %5=x19, %6=x26, %7=x28)
@[expose] def mainSimpleSort_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 60) [],  -- %8
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .sub64 [11, 0],  -- %12
      .pure .subFlags64 [12, 1]  -- %13
    ],
    term := .condBr (.flags .GT 0) 5 [12, 11, 10, 9, 8] 10 [12, 13, 11, 10, 9, 8, 7, 6] }

-- Block 10 (%0=x25, %1=x10, %2=x20, %3=x24, %4=x23, %5=x19, %6=x26, %7=x28)
@[expose] def mainSimpleSort_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [6],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 60) [],  -- %11
      .pure (.const64 0xffffffffffffffe4#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.allocaAddr 0 60) [],  -- %15
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .store .X64 0 16,  -- effect
      .pure .zext32to64 [3],  -- %18
      .pure .zext32to64 [8]  -- %19
    ],
    term := .jump 11 [19, 1, 0, 17, 16, 15, 14, 13, 12] }

-- Block 11 (%0=x25, %1=x22, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .sext32to64 [0],  -- %10
      .pure (.shl64Imm 2) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.allocaAddr 0 60) [],  -- %14
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 17],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 18],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 19],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .add32 [14, 0],  -- %28
      .pure (.sbfm64 0 31) [27],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [10],  -- %31
      .pure .zext32to64 [14],  -- %32
      .call 0 [2, 1, 10, 8, 0, 6] 1,  -- %33
      .pure .trunc64to32 [0],  -- %34
      .pure (.const32 0xff#32) [],  -- %35
      .pure .and32 [1, 0],  -- %36
      .pure .zext32to64 [0]  -- %37
    ],
    term := .condBr (.bitZero64 0 0) 14 [30, 8, 37, 35, 34, 33, 32, 31, 29] 12 [30, 36, 37, 8, 29, 35, 34, 33, 32, 31] }

-- Block 12 (%0=x26, %1=x22, %2=x25, %3=x27, %4=x28, %5=x21, %6=x20, %7=x24, %8=x23, %9=x19)
@[expose] def mainSimpleSort_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure (.shl64Imm 2) [9],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .sext32to64 [10],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [22, 0],  -- %25
      .store .W32 0 10,  -- effect
      .pure .zext32to64 [3]  -- %26
    ],
    term := .condBr (.flags .GE 7) 11 [24, 0, 21, 20, 19, 18, 17, 26, 22] 13 [24, 23, 21, 20, 19, 18, 17, 26, 22] }

-- Block 13 (%0=x25, %1=x27, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 15 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 14 (%0=x26, %1=x27, %2=x25, %3=x21, %4=x20, %5=x24, %6=x23, %7=x19, %8=x28)
@[expose] def mainSimpleSort_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure (.sbfm64 0 31) [0]  -- %13
    ],
    term := .jump 15 [11, 0, 10, 9, 8, 7, 6, 13, 5] }

-- Block 15 (%0=x25, %1=x27, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 60) [],  -- %9
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .loadPair64 0,  -- %12..%13
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .store .W32 1 0,  -- effect
      .pure .sub64 [3, 4],  -- %17
      .pure .subFlags64 [4, 5]  -- %18
    ],
    term := .condBr (.flags .GE 0) 5 [18, 15, 14, 13, 12] 16 [18, 5, 15, 14, 13, 12, 11, 10] }

-- Block 16 (%0=x25, %1=x9, %2=x20, %3=x24, %4=x23, %5=x19, %6=x26, %7=x28)
@[expose] def mainSimpleSort_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [6],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure (.allocaAddr 0 28) [],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const64 0x4#64) [],  -- %12
      .pure .add64 [3, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .zext32to64 [1]  -- %16
    ],
    term := .jump 17 [16, 1, 0, 14, 13, 12, 11, 10, 9] }

-- Block 17 (%0=x25, %1=x22, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .sext32to64 [0],  -- %10
      .pure (.shl64Imm 2) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.allocaAddr 0 60) [],  -- %14
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 17],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 18],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 19],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .add32 [14, 0],  -- %28
      .pure (.sbfm64 0 31) [27],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [10],  -- %31
      .pure .zext32to64 [14],  -- %32
      .call 0 [2, 1, 10, 8, 0, 6] 1,  -- %33
      .pure .trunc64to32 [0],  -- %34
      .pure (.const32 0xff#32) [],  -- %35
      .pure .and32 [1, 0],  -- %36
      .pure .zext32to64 [0]  -- %37
    ],
    term := .condBr (.bitZero64 0 0) 20 [30, 8, 37, 35, 34, 33, 32, 31, 29] 18 [30, 36, 37, 8, 29, 35, 34, 33, 32, 31] }

-- Block 18 (%0=x26, %1=x22, %2=x25, %3=x27, %4=x28, %5=x21, %6=x20, %7=x24, %8=x23, %9=x19)
@[expose] def mainSimpleSort_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure (.shl64Imm 2) [9],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .sext32to64 [10],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [22, 0],  -- %25
      .store .W32 0 10,  -- effect
      .pure .zext32to64 [3]  -- %26
    ],
    term := .condBr (.flags .GE 7) 17 [24, 0, 21, 20, 19, 18, 17, 26, 22] 19 [24, 23, 21, 20, 19, 18, 17, 26, 22] }

-- Block 19 (%0=x25, %1=x27, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 21 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 20 (%0=x26, %1=x27, %2=x25, %3=x21, %4=x20, %5=x24, %6=x23, %7=x19, %8=x28)
@[expose] def mainSimpleSort_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure (.sbfm64 0 31) [0]  -- %13
    ],
    term := .jump 21 [11, 0, 10, 9, 8, 7, 6, 13, 5] }

-- Block 21 (%0=x25, %1=x27, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 60) [],  -- %9
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .loadPair64 0,  -- %12..%13
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .store .W32 1 0,  -- effect
      .pure (.const64 0x2#64) [],  -- %17
      .pure .add64 [4, 0],  -- %18
      .pure .sub64 [0, 6],  -- %19
      .pure .subFlags64 [1, 7]  -- %20
    ],
    term := .condBr (.flags .GT 0) 5 [20, 17, 16, 15, 14] 22 [20, 2, 17, 16, 15, 14, 13, 12] }

-- Block 22 (%0=x25, %1=x8, %2=x20, %3=x24, %4=x23, %5=x19, %6=x26, %7=x28)
@[expose] def mainSimpleSort_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [6],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 24) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure .zext32to64 [3]  -- %14
    ],
    term := .jump 23 [14, 1, 0, 12, 11, 10, 9, 8, 7] }

-- Block 23 (%0=x25, %1=x22, %2=x21, %3=x20, %4=x24, %5=x23, %6=x19, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .sext32to64 [0],  -- %10
      .pure (.shl64Imm 2) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.allocaAddr 0 60) [],  -- %14
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 17],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 18],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 19],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .add32 [14, 0],  -- %28
      .pure (.sbfm64 0 31) [27],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [10],  -- %31
      .pure .zext32to64 [14],  -- %32
      .call 0 [2, 1, 10, 8, 0, 6] 1,  -- %33
      .pure .trunc64to32 [0],  -- %34
      .pure (.const32 0xff#32) [],  -- %35
      .pure .and32 [1, 0],  -- %36
      .pure .zext32to64 [0]  -- %37
    ],
    term := .condBr (.bitZero64 0 0) 7 [30, 8, 37, 35, 31, 34, 33, 32, 29] 24 [30, 36, 37, 8, 29, 35, 34, 33, 32, 31] }

-- Block 24 (%0=x26, %1=x22, %2=x25, %3=x27, %4=x28, %5=x21, %6=x20, %7=x24, %8=x23, %9=x19)
@[expose] def mainSimpleSort_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure (.shl64Imm 2) [9],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .sext32to64 [10],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [22, 0],  -- %25
      .store .W32 0 10,  -- effect
      .pure .zext32to64 [3]  -- %26
    ],
    term := .condBr (.flags .GE 7) 23 [24, 0, 21, 20, 19, 18, 17, 26, 22] 25 [24, 23, 21, 17, 20, 19, 18, 26, 22] }

-- Block 25 (%0=x25, %1=x27, %2=x21, %3=x19, %4=x20, %5=x24, %6=x23, %7=x26, %8=x28)
@[expose] def mainSimpleSort_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 8 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 26 (no params)
@[expose] def mainSimpleSort_ir_26 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def mainSimpleSortIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [60],
    blocks := (List.append [mainSimpleSort_ir_0, mainSimpleSort_ir_1, mainSimpleSort_ir_2, mainSimpleSort_ir_3, mainSimpleSort_ir_4, mainSimpleSort_ir_5, mainSimpleSort_ir_6, mainSimpleSort_ir_7, mainSimpleSort_ir_8, mainSimpleSort_ir_9, mainSimpleSort_ir_10, mainSimpleSort_ir_11, mainSimpleSort_ir_12] [mainSimpleSort_ir_13, mainSimpleSort_ir_14, mainSimpleSort_ir_15, mainSimpleSort_ir_16, mainSimpleSort_ir_17, mainSimpleSort_ir_18, mainSimpleSort_ir_19, mainSimpleSort_ir_20, mainSimpleSort_ir_21, mainSimpleSort_ir_22, mainSimpleSort_ir_23, mainSimpleSort_ir_24, mainSimpleSort_ir_25, mainSimpleSort_ir_26]) }

private def mainSimpleSortBlockOffs : List Nat := (List.append [0, 52, 84, 100, 104, 124, 136, 204, 212, 264, 276, 288, 332] [356, 360, 368, 384, 396, 440, 464, 468, 476, 496, 504, 548, 572, 576])

private def mainSimpleSortChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], mainSimpleSort_blkBytes_0), ([], mainSimpleSort_blkBytes_1), ([], mainSimpleSort_blkBytes_2), ([], mainSimpleSort_blkBytes_3), ([], mainSimpleSort_blkBytes_4), ([], mainSimpleSort_blkBytes_5), ([], mainSimpleSort_blkBytes_6), ([], mainSimpleSort_blkBytes_7), ([], mainSimpleSort_blkBytes_8), ([], mainSimpleSort_blkBytes_9), ([], mainSimpleSort_blkBytes_10), ([], mainSimpleSort_blkBytes_11), ([], mainSimpleSort_blkBytes_12)] [([], mainSimpleSort_blkBytes_13), ([], mainSimpleSort_blkBytes_14), ([], mainSimpleSort_blkBytes_15), ([], mainSimpleSort_blkBytes_16), ([], mainSimpleSort_blkBytes_17), ([], mainSimpleSort_blkBytes_18), ([], mainSimpleSort_blkBytes_19), ([], mainSimpleSort_blkBytes_20), ([], mainSimpleSort_blkBytes_21), ([], mainSimpleSort_blkBytes_22), ([], mainSimpleSort_blkBytes_23), ([], mainSimpleSort_blkBytes_24), ([], mainSimpleSort_blkBytes_25), ([], mainSimpleSort_blkBytes_26)])

private def mainSimpleSortTail : List (BitVec 8) := []

private theorem mainSimpleSort_meta_ok :
    checkFnCertMeta mainSimpleSortAtom mainSimpleSortMachCFG mainSimpleSortHints mainSimpleSortIR mainSimpleSortChunks mainSimpleSortTail mainSimpleSortBlockOffs = true := by
  decide +kernel

private theorem mainSimpleSort_blk0_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_0 mainSimpleSort_blk_0 = true := by
  decide +kernel
private theorem mainSimpleSort_blk0_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 0 mainSimpleSort_blk_0 == some mainSimpleSort_ir_0) = true := by
  decide +kernel
private theorem mainSimpleSort_blk1_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_1 mainSimpleSort_blk_1 = true := by
  decide +kernel
private theorem mainSimpleSort_blk1_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 1 mainSimpleSort_blk_1 == some mainSimpleSort_ir_1) = true := by
  decide +kernel
private theorem mainSimpleSort_blk2_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_2 mainSimpleSort_blk_2 = true := by
  decide +kernel
private theorem mainSimpleSort_blk2_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 2 mainSimpleSort_blk_2 == some mainSimpleSort_ir_2) = true := by
  decide +kernel
private theorem mainSimpleSort_blk3_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_3 mainSimpleSort_blk_3 = true := by
  decide +kernel
private theorem mainSimpleSort_blk3_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 3 mainSimpleSort_blk_3 == some mainSimpleSort_ir_3) = true := by
  decide +kernel
private theorem mainSimpleSort_blk4_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_4 mainSimpleSort_blk_4 = true := by
  decide +kernel
private theorem mainSimpleSort_blk4_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 4 mainSimpleSort_blk_4 == some mainSimpleSort_ir_4) = true := by
  decide +kernel
private theorem mainSimpleSort_blk5_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_5 mainSimpleSort_blk_5 = true := by
  decide +kernel
private theorem mainSimpleSort_blk5_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 5 mainSimpleSort_blk_5 == some mainSimpleSort_ir_5) = true := by
  decide +kernel
private theorem mainSimpleSort_blk6_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_6 mainSimpleSort_blk_6 = true := by
  decide +kernel
private theorem mainSimpleSort_blk6_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 6 mainSimpleSort_blk_6 == some mainSimpleSort_ir_6) = true := by
  decide +kernel
private theorem mainSimpleSort_blk7_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_7 mainSimpleSort_blk_7 = true := by
  decide +kernel
private theorem mainSimpleSort_blk7_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 7 mainSimpleSort_blk_7 == some mainSimpleSort_ir_7) = true := by
  decide +kernel
private theorem mainSimpleSort_blk8_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_8 mainSimpleSort_blk_8 = true := by
  decide +kernel
private theorem mainSimpleSort_blk8_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 8 mainSimpleSort_blk_8 == some mainSimpleSort_ir_8) = true := by
  decide +kernel
private theorem mainSimpleSort_blk9_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_9 mainSimpleSort_blk_9 = true := by
  decide +kernel
private theorem mainSimpleSort_blk9_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 9 mainSimpleSort_blk_9 == some mainSimpleSort_ir_9) = true := by
  decide +kernel
private theorem mainSimpleSort_blk10_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_10 mainSimpleSort_blk_10 = true := by
  decide +kernel
private theorem mainSimpleSort_blk10_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 10 mainSimpleSort_blk_10 == some mainSimpleSort_ir_10) = true := by
  decide +kernel
private theorem mainSimpleSort_blk11_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_11 mainSimpleSort_blk_11 = true := by
  decide +kernel
private theorem mainSimpleSort_blk11_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 11 mainSimpleSort_blk_11 == some mainSimpleSort_ir_11) = true := by
  decide +kernel
private theorem mainSimpleSort_blk12_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_12 mainSimpleSort_blk_12 = true := by
  decide +kernel
private theorem mainSimpleSort_blk12_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 12 mainSimpleSort_blk_12 == some mainSimpleSort_ir_12) = true := by
  decide +kernel
private theorem mainSimpleSort_blk13_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_13 mainSimpleSort_blk_13 = true := by
  decide +kernel
private theorem mainSimpleSort_blk13_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 13 mainSimpleSort_blk_13 == some mainSimpleSort_ir_13) = true := by
  decide +kernel
private theorem mainSimpleSort_blk14_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_14 mainSimpleSort_blk_14 = true := by
  decide +kernel
private theorem mainSimpleSort_blk14_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 14 mainSimpleSort_blk_14 == some mainSimpleSort_ir_14) = true := by
  decide +kernel
private theorem mainSimpleSort_blk15_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_15 mainSimpleSort_blk_15 = true := by
  decide +kernel
private theorem mainSimpleSort_blk15_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 15 mainSimpleSort_blk_15 == some mainSimpleSort_ir_15) = true := by
  decide +kernel
private theorem mainSimpleSort_blk16_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_16 mainSimpleSort_blk_16 = true := by
  decide +kernel
private theorem mainSimpleSort_blk16_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 16 mainSimpleSort_blk_16 == some mainSimpleSort_ir_16) = true := by
  decide +kernel
private theorem mainSimpleSort_blk17_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_17 mainSimpleSort_blk_17 = true := by
  decide +kernel
private theorem mainSimpleSort_blk17_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 17 mainSimpleSort_blk_17 == some mainSimpleSort_ir_17) = true := by
  decide +kernel
private theorem mainSimpleSort_blk18_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_18 mainSimpleSort_blk_18 = true := by
  decide +kernel
private theorem mainSimpleSort_blk18_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 18 mainSimpleSort_blk_18 == some mainSimpleSort_ir_18) = true := by
  decide +kernel
private theorem mainSimpleSort_blk19_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_19 mainSimpleSort_blk_19 = true := by
  decide +kernel
private theorem mainSimpleSort_blk19_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 19 mainSimpleSort_blk_19 == some mainSimpleSort_ir_19) = true := by
  decide +kernel
private theorem mainSimpleSort_blk20_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_20 mainSimpleSort_blk_20 = true := by
  decide +kernel
private theorem mainSimpleSort_blk20_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 20 mainSimpleSort_blk_20 == some mainSimpleSort_ir_20) = true := by
  decide +kernel
private theorem mainSimpleSort_blk21_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_21 mainSimpleSort_blk_21 = true := by
  decide +kernel
private theorem mainSimpleSort_blk21_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 21 mainSimpleSort_blk_21 == some mainSimpleSort_ir_21) = true := by
  decide +kernel
private theorem mainSimpleSort_blk22_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_22 mainSimpleSort_blk_22 = true := by
  decide +kernel
private theorem mainSimpleSort_blk22_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 22 mainSimpleSort_blk_22 == some mainSimpleSort_ir_22) = true := by
  decide +kernel
private theorem mainSimpleSort_blk23_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_23 mainSimpleSort_blk_23 = true := by
  decide +kernel
private theorem mainSimpleSort_blk23_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 23 mainSimpleSort_blk_23 == some mainSimpleSort_ir_23) = true := by
  decide +kernel
private theorem mainSimpleSort_blk24_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_24 mainSimpleSort_blk_24 = true := by
  decide +kernel
private theorem mainSimpleSort_blk24_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 24 mainSimpleSort_blk_24 == some mainSimpleSort_ir_24) = true := by
  decide +kernel
private theorem mainSimpleSort_blk25_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_25 mainSimpleSort_blk_25 = true := by
  decide +kernel
private theorem mainSimpleSort_blk25_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 25 mainSimpleSort_blk_25 == some mainSimpleSort_ir_25) = true := by
  decide +kernel
private theorem mainSimpleSort_blk26_mach :
    checkFnMachBlockBytes mainSimpleSortAtom.relocs mainSimpleSort_blkBytes_26 mainSimpleSort_blk_26 = true := by
  decide +kernel
private theorem mainSimpleSort_blk26_lift :
    (liftFnBlockFast mainSimpleSortBlockOffs mainSimpleSortHints 26 mainSimpleSort_blk_26 == some mainSimpleSort_ir_26) = true := by
  decide +kernel

theorem mainSimpleSort_decompiled :
    checkFnDecompiled mainSimpleSortAtom mainSimpleSortMachCFG mainSimpleSortHints mainSimpleSortIR = true :=
  checkFnDecompiled_of_perBlock mainSimpleSortChunks mainSimpleSortTail mainSimpleSortBlockOffs mainSimpleSort_meta_ok
    (ListForall2.append (.cons mainSimpleSort_blk0_mach (.cons mainSimpleSort_blk1_mach (.cons mainSimpleSort_blk2_mach (.cons mainSimpleSort_blk3_mach (.cons mainSimpleSort_blk4_mach (.cons mainSimpleSort_blk5_mach (.cons mainSimpleSort_blk6_mach (.cons mainSimpleSort_blk7_mach (.cons mainSimpleSort_blk8_mach (.cons mainSimpleSort_blk9_mach (.cons mainSimpleSort_blk10_mach (.cons mainSimpleSort_blk11_mach (.cons mainSimpleSort_blk12_mach .nil))))))))))))) (.cons mainSimpleSort_blk13_mach (.cons mainSimpleSort_blk14_mach (.cons mainSimpleSort_blk15_mach (.cons mainSimpleSort_blk16_mach (.cons mainSimpleSort_blk17_mach (.cons mainSimpleSort_blk18_mach (.cons mainSimpleSort_blk19_mach (.cons mainSimpleSort_blk20_mach (.cons mainSimpleSort_blk21_mach (.cons mainSimpleSort_blk22_mach (.cons mainSimpleSort_blk23_mach (.cons mainSimpleSort_blk24_mach (.cons mainSimpleSort_blk25_mach (.cons mainSimpleSort_blk26_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 13 (.cons mainSimpleSort_blk0_lift (.cons mainSimpleSort_blk1_lift (.cons mainSimpleSort_blk2_lift (.cons mainSimpleSort_blk3_lift (.cons mainSimpleSort_blk4_lift (.cons mainSimpleSort_blk5_lift (.cons mainSimpleSort_blk6_lift (.cons mainSimpleSort_blk7_lift (.cons mainSimpleSort_blk8_lift (.cons mainSimpleSort_blk9_lift (.cons mainSimpleSort_blk10_lift (.cons mainSimpleSort_blk11_lift (.cons mainSimpleSort_blk12_lift .nil))))))))))))) (.cons mainSimpleSort_blk13_lift (.cons mainSimpleSort_blk14_lift (.cons mainSimpleSort_blk15_lift (.cons mainSimpleSort_blk16_lift (.cons mainSimpleSort_blk17_lift (.cons mainSimpleSort_blk18_lift (.cons mainSimpleSort_blk19_lift (.cons mainSimpleSort_blk20_lift (.cons mainSimpleSort_blk21_lift (.cons mainSimpleSort_blk22_lift (.cons mainSimpleSort_blk23_lift (.cons mainSimpleSort_blk24_lift (.cons mainSimpleSort_blk25_lift (.cons mainSimpleSort_blk26_lift .nil)))))))))))))))

theorem mainSimpleSort_all64 : mainSimpleSortHints.allBlockIn64 = true := by
  decide +kernel

theorem mainSimpleSort_relocs_eq : mainSimpleSortAtom.relocs = [{ offset := 0x48, kind := .adrpHi21, target := .atom incsAtomId 0, addend := 0 }, { offset := 0x4c, kind := .addLo12, target := .atom incsAtomId 0, addend := 0 }, { offset := 0x8c, kind := .adrpHi21, target := .atom incsAtomId 0, addend := 0 }, { offset := 0x90, kind := .addLo12, target := .atom incsAtomId 0, addend := 0 }, { offset := 0x140, kind := .call26, target := .atom mainGtUAtomId 0, addend := 0 }, { offset := 0x1ac, kind := .call26, target := .atom mainGtUAtomId 0, addend := 0 }, { offset := 0x218, kind := .call26, target := .atom mainGtUAtomId 0, addend := 0 }] := rfl

theorem mainSimpleSort_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x140, 0x1ac, 0x218], pl.veneerAt mainSimpleSortAtom.id off = none) :
    ∀ r ∈ mainSimpleSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt mainSimpleSortAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (mainSimpleSortAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x140, 0x1ac, 0x218].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem mainSimpleSort_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt mainSimpleSortAtom.id off = none)
    (hoffs : (mainSimpleSortAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ mainSimpleSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt mainSimpleSortAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.mainSimpleSort
