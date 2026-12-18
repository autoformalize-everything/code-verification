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
# Decompiled `LowIR` + Translation Certificate for `mainSort` (`.text.mainSort`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.mainSort

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

-- SymId 0: BZ2_bz__AssertH__fail (1 args -> 0 rets)
-- SymId 1: atom:mainQSort3AtomId (7 args -> 0 rets)
-- SymId 2: fprintf (8 args -> 0 rets)
-- SymId 3: fwrite (4 args -> 1 rets)
-- SymId 4: memset (3 args -> 1 rets)
-- SymId 5: stderr (0 args -> 0 rets)
-- SymId 6: atom:str1_1_offebAtomId (0 args -> 0 rets)
-- SymId 7: atom:str1_1_offc9AtomId (0 args -> 0 rets)
-- SymId 8: atom:str1_1_off5cAtomId (0 args -> 0 rets)
-- SymId 9: atom:str1_1_off11bAtomId (0 args -> 0 rets)

private def mainSort_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xff#8, 0x43#8, 0x35#8, 0xd1#8, 0xfa#8, 0x03#8, 0x04#8, 0x2a#8, 0xf6#8, 0x03#8, 0x03#8, 0xaa#8, 0xf7#8, 0x03#8, 0x02#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0xbf#8, 0x10#8, 0x00#8, 0x71#8, 0xe6#8, 0x13#8, 0x00#8, 0xf9#8, 0xe5#8, 0x2f#8, 0x00#8, 0xb9#8, 0xca#8, 0x34#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 3408#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 4#12 false },
      { inst := .str .X64 (.gpr 6#5) (.Offset (.sp) 0x20#64) },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.sp) 0x2c#64) }
    ],
    term := some { inst := .bCond .GE 0x698#64 } }

private def mainSort_blkBytes_1 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe2#8, 0x83#8, 0x0e#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x7b#8, 0x1f#8, 0x53#8, 0x0d#8, 0x03#8, 0x40#8, 0x39#8, 0x49#8, 0x07#8, 0x00#8, 0x51#8, 0x4c#8, 0x07#8, 0x00#8, 0x51#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8, 0x08#8, 0x09#8, 0x00#8, 0x51#8, 0x08#8, 0x01#8, 0x17#8, 0x8b#8, 0x0b#8, 0x21#8, 0x00#8, 0xd1#8]

@[expose] def mainSort_blk_1 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalImm .W32 .ORR (.gpr 2#5) (.xzr) 0x4000400040004#64 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "memset" false) 3 1 },
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 26#5) 31 30 },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.Offset (.gpr 24#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 26#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 26#5) 1#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 2#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 8#12 false }
    ],
    term := none }

private def mainSort_blkBytes_2 : List (BitVec 8) :=
  [0xff#8, 0x7a#8, 0x2c#8, 0x78#8, 0xe9#8, 0x03#8, 0x0c#8, 0xaa#8, 0x08#8, 0x6b#8, 0x6c#8, 0x38#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8, 0x3f#8, 0x19#8, 0x00#8, 0xf1#8, 0xff#8, 0x7a#8, 0x2c#8, 0x78#8, 0xaa#8, 0x21#8, 0x08#8, 0x2a#8, 0xcd#8, 0x5a#8, 0x6a#8, 0xb8#8, 0xad#8, 0x05#8, 0x00#8, 0x11#8, 0xcd#8, 0x5a#8, 0x2a#8, 0xb8#8, 0x0a#8, 0x6b#8, 0x6c#8, 0x38#8, 0x2c#8, 0x09#8, 0x00#8, 0xd1#8, 0xff#8, 0x7a#8, 0x2c#8, 0x78#8, 0x08#8, 0x21#8, 0x0a#8, 0x2a#8, 0xcd#8, 0x5a#8, 0x68#8, 0xb8#8, 0xad#8, 0x05#8, 0x00#8, 0x11#8, 0xcd#8, 0x5a#8, 0x28#8, 0xb8#8, 0x08#8, 0x6b#8, 0x6c#8, 0x38#8, 0x2c#8, 0x0d#8, 0x00#8, 0xd1#8, 0xff#8, 0x7a#8, 0x2c#8, 0x78#8, 0x4a#8, 0x21#8, 0x08#8, 0x2a#8, 0xcd#8, 0x5a#8, 0x6a#8, 0xb8#8, 0xad#8, 0x05#8, 0x00#8, 0x11#8, 0xcd#8, 0x5a#8, 0x2a#8, 0xb8#8, 0xea#8, 0x03#8, 0x0b#8, 0xaa#8, 0x0d#8, 0x6b#8, 0x6c#8, 0x38#8, 0x08#8, 0x21#8, 0x0d#8, 0x2a#8, 0xcc#8, 0x5a#8, 0x68#8, 0xb8#8, 0x8b#8, 0x05#8, 0x00#8, 0x11#8, 0xcb#8, 0x5a#8, 0x28#8, 0xb8#8, 0x2c#8, 0x11#8, 0x00#8, 0xd1#8, 0x4b#8, 0x21#8, 0x00#8, 0xd1#8, 0x08#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_2 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .str .H16 (.xzr) (.RegOffset (.gpr 23#5) (.gpr 12#5) .UXTX 1) },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 24#5) (.gpr 12#5) .UXTX 0) },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 9#5) 6#12 false },
      { inst := .str .H16 (.xzr) (.RegOffset (.gpr 23#5) (.gpr 12#5) .UXTX 1) },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 13#5) (.gpr 8#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 10#5) .UXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 10#5) .UXTW 2) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 24#5) (.gpr 12#5) .UXTX 0) },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 9#5) 2#12 false },
      { inst := .str .H16 (.xzr) (.RegOffset (.gpr 23#5) (.gpr 12#5) .UXTX 1) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTW 2) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 24#5) (.gpr 12#5) .UXTX 0) },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 9#5) 3#12 false },
      { inst := .str .H16 (.xzr) (.RegOffset (.gpr 23#5) (.gpr 12#5) .UXTX 1) },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 10#5) (.gpr 8#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 10#5) .UXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 10#5) .UXTW 2) },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 24#5) (.gpr 12#5) .UXTX 0) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 13#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 9#5) 4#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 10#5) 8#12 false }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffff80#64 } }

private def mainSort_blkBytes_3 : List (BitVec 8) :=
  [0x3f#8, 0x11#8, 0x00#8, 0xf1#8, 0xc3#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_3 : FnMachBlock :=
  { startOff := 248,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 9#5) 4#12 false }
    ],
    term := some { inst := .bCond .CC 0x38#64 } }

private def mainSort_blkBytes_4 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x18#8, 0xaa#8, 0xeb#8, 0x03#8, 0x0c#8, 0xaa#8]

@[expose] def mainSort_blk_4 : FnMachBlock :=
  { startOff := 256,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 11#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

private def mainSort_blkBytes_5 : List (BitVec 8) :=
  [0x5f#8, 0xe5#8, 0x1f#8, 0x78#8, 0xee#8, 0x03#8, 0x0b#8, 0xaa#8, 0x2d#8, 0x69#8, 0x6c#8, 0x38#8, 0x29#8, 0x05#8, 0x00#8, 0xd1#8, 0xad#8, 0x5d#8, 0x18#8, 0x53#8, 0xa8#8, 0x21#8, 0x48#8, 0x2a#8, 0xcd#8, 0x5a#8, 0x68#8, 0xb8#8, 0xab#8, 0x05#8, 0x00#8, 0x11#8, 0xcb#8, 0x5a#8, 0x28#8, 0xb8#8, 0xcb#8, 0x05#8, 0x00#8, 0xd1#8, 0xce#8, 0xfe#8, 0xff#8, 0xb5#8]

@[expose] def mainSort_blk_5 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .str .H16 (.xzr) (.PostIndex (.gpr 10#5) 0xfffffffffffffffe#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 9#5) (.gpr 12#5) .UXTX 0) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 13#5) 24 23 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSR 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 14#5) 1#12 false }
    ],
    term := some { inst := .cbz .W64 true (.gpr 14#5) 0xffffffffffffffd8#64 } }

private def mainSort_blkBytes_6 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x03#8, 0x1a#8, 0x2a#8]

@[expose] def mainSort_blk_6 : FnMachBlock :=
  { startOff := 308,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := none }

private def mainSort_blkBytes_7 : List (BitVec 8) :=
  [0x0a#8, 0x6b#8, 0x68#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x0a#8, 0x6b#8, 0x29#8, 0x38#8, 0x1f#8, 0x89#8, 0x00#8, 0xf1#8, 0xff#8, 0x7a#8, 0x29#8, 0x78#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_7 : FnMachBlock :=
  { startOff := 316,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 24#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .B8 (.gpr 10#5) (.RegOffset (.gpr 24#5) (.gpr 9#5) .UXTX 0) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 34#12 false },
      { inst := .str .H16 (.xzr) (.RegOffset (.gpr 23#5) (.gpr 9#5) .UXTX 1) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

private def mainSort_blkBytes_8 : List (BitVec 8) :=
  [0xe8#8, 0x2f#8, 0x40#8, 0xb9#8, 0x1f#8, 0x11#8, 0x00#8, 0x71#8, 0xca#8, 0x2c#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_8 : FnMachBlock :=
  { startOff := 344,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 4#12 false }
    ],
    term := some { inst := .bCond .GE 0x598#64 } }

private def mainSort_blkBytes_9 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x45#8, 0x40#8, 0xb8#8]

@[expose] def mainSort_blk_9 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 8#5) 0x4#64) }
    ],
    term := none }

private def mainSort_blkBytes_10 : List (BitVec 8) :=
  [0x0b#8, 0x69#8, 0x6a#8, 0xb8#8, 0x69#8, 0x01#8, 0x09#8, 0x0b#8, 0x09#8, 0x69#8, 0x2a#8, 0xb8#8, 0x4a#8, 0x11#8, 0x00#8, 0x91#8, 0x5f#8, 0x01#8, 0x41#8, 0xf1#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_10 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 8#5) (.gpr 10#5) .UXTX 0) },
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 8#5) (.gpr 10#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 4#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 10#5) 64#12 true }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def mainSort_blkBytes_11 : List (BitVec 8) :=
  [0x08#8, 0x03#8, 0x40#8, 0x39#8, 0x49#8, 0x17#8, 0x00#8, 0x51#8, 0x4b#8, 0x07#8, 0x00#8, 0x51#8, 0x0c#8, 0x5d#8, 0x18#8, 0x53#8]

@[expose] def mainSort_blk_11 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 24#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 26#5) 5#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 26#5) 1#12 false },
      { inst := .bitfield .W32 .UBFM (.gpr 12#5) (.gpr 8#5) 24 23 }
    ],
    term := none }

private def mainSort_blkBytes_12 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x0b#8, 0xaa#8, 0x0a#8, 0x6b#8, 0x6b#8, 0x38#8, 0x8b#8, 0x3d#8, 0x10#8, 0x53#8, 0x1f#8, 0x19#8, 0x00#8, 0xf1#8, 0x4a#8, 0x61#8, 0x8b#8, 0x13#8, 0x4b#8, 0x3d#8, 0x40#8, 0x92#8, 0x4a#8, 0x3d#8, 0x10#8, 0x53#8, 0xcc#8, 0x7a#8, 0x6b#8, 0xb8#8, 0x8c#8, 0x05#8, 0x00#8, 0x51#8, 0xcc#8, 0x7a#8, 0x2b#8, 0xb8#8, 0x0b#8, 0x05#8, 0x00#8, 0xd1#8, 0x28#8, 0xdb#8, 0x2c#8, 0xb8#8, 0x0c#8, 0x6b#8, 0x6b#8, 0x38#8, 0x8a#8, 0x61#8, 0x8a#8, 0x13#8, 0x4c#8, 0x3d#8, 0x40#8, 0x92#8, 0x4a#8, 0x3d#8, 0x10#8, 0x53#8, 0xcd#8, 0x7a#8, 0x6c#8, 0xb8#8, 0xad#8, 0x05#8, 0x00#8, 0x51#8, 0xcd#8, 0x7a#8, 0x2c#8, 0xb8#8, 0x2b#8, 0xdb#8, 0x2d#8, 0xb8#8, 0x0b#8, 0x09#8, 0x00#8, 0xd1#8, 0x0c#8, 0x6b#8, 0x6b#8, 0x38#8, 0x8a#8, 0x61#8, 0x8a#8, 0x13#8, 0x4c#8, 0x3d#8, 0x40#8, 0x92#8, 0x4a#8, 0x3d#8, 0x10#8, 0x53#8, 0xcd#8, 0x7a#8, 0x6c#8, 0xb8#8, 0xad#8, 0x05#8, 0x00#8, 0x51#8, 0xcd#8, 0x7a#8, 0x2c#8, 0xb8#8, 0x2b#8, 0xdb#8, 0x2d#8, 0xb8#8, 0x0b#8, 0x0d#8, 0x00#8, 0xd1#8, 0x0c#8, 0x6b#8, 0x6b#8, 0x38#8, 0x8c#8, 0x61#8, 0x8a#8, 0x13#8, 0xea#8, 0x03#8, 0x09#8, 0x2a#8, 0x8d#8, 0x3d#8, 0x40#8, 0x92#8, 0xce#8, 0x7a#8, 0x6d#8, 0xb8#8, 0xc9#8, 0x05#8, 0x00#8, 0x51#8, 0xc9#8, 0x7a#8, 0x2d#8, 0xb8#8, 0x2b#8, 0xdb#8, 0x29#8, 0xb8#8, 0x0b#8, 0x11#8, 0x00#8, 0xd1#8, 0x49#8, 0x11#8, 0x00#8, 0x51#8, 0x08#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_12 : FnMachBlock :=
  { startOff := 408,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 11#5) (.gpr 12#5) 16 15 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 6#12 false },
      { inst := .extr .W32 (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) 24 },
      { inst := .logicalImm .W64 .AND (.gpr 11#5) (.gpr 10#5) 0xffff#64 },
      { inst := .bitfield .W32 .UBFM (.gpr 10#5) (.gpr 10#5) 16 15 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 22#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.RegOffset (.gpr 22#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 12#5) .SXTW 2) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 0) },
      { inst := .extr .W32 (.gpr 10#5) (.gpr 12#5) (.gpr 10#5) 24 },
      { inst := .logicalImm .W64 .AND (.gpr 12#5) (.gpr 10#5) 0xffff#64 },
      { inst := .bitfield .W32 .UBFM (.gpr 10#5) (.gpr 10#5) 16 15 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 12#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 25#5) (.gpr 13#5) .SXTW 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 2#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 0) },
      { inst := .extr .W32 (.gpr 10#5) (.gpr 12#5) (.gpr 10#5) 24 },
      { inst := .logicalImm .W64 .AND (.gpr 12#5) (.gpr 10#5) 0xffff#64 },
      { inst := .bitfield .W32 .UBFM (.gpr 10#5) (.gpr 10#5) 16 15 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 22#5) (.gpr 12#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 25#5) (.gpr 13#5) .SXTW 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 3#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 0) },
      { inst := .extr .W32 (.gpr 12#5) (.gpr 12#5) (.gpr 10#5) 24 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalImm .W64 .AND (.gpr 13#5) (.gpr 12#5) 0xffff#64 },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 22#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 22#5) (.gpr 13#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 25#5) (.gpr 9#5) .SXTW 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 4#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 10#5) 4#12 false }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffff60#64 } }

private def mainSort_blkBytes_13 : List (BitVec 8) :=
  [0x1f#8, 0x11#8, 0x00#8, 0xf1#8, 0x03#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_13 : FnMachBlock :=
  { startOff := 572,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 4#12 false }
    ],
    term := some { inst := .bCond .CC 0x40#64 } }

private def mainSort_blkBytes_14 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x18#8, 0xaa#8, 0xe9#8, 0x03#8, 0x0b#8, 0xaa#8]

@[expose] def mainSort_blk_14 : FnMachBlock :=
  { startOff := 580,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 11#5) .LSL 0 }
    ],
    term := none }

private def mainSort_blkBytes_15 : List (BitVec 8) :=
  [0x0d#8, 0x69#8, 0x6b#8, 0x38#8, 0x8c#8, 0x3d#8, 0x10#8, 0x53#8, 0x08#8, 0x05#8, 0x00#8, 0xd1#8, 0xac#8, 0x61#8, 0x8c#8, 0x13#8, 0x8d#8, 0x3d#8, 0x40#8, 0x92#8, 0xce#8, 0x7a#8, 0x6d#8, 0xb8#8, 0xce#8, 0x05#8, 0x00#8, 0x51#8, 0xce#8, 0x7a#8, 0x2d#8, 0xb8#8, 0xed#8, 0x03#8, 0x09#8, 0xaa#8, 0x2a#8, 0xdb#8, 0x2e#8, 0xb8#8, 0x29#8, 0x05#8, 0x00#8, 0xd1#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x8d#8, 0xfe#8, 0xff#8, 0xb5#8]

@[expose] def mainSort_blk_15 : FnMachBlock :=
  { startOff := 588,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 8#5) (.gpr 11#5) .UXTX 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 12#5) (.gpr 12#5) 16 15 },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .extr .W32 (.gpr 12#5) (.gpr 13#5) (.gpr 12#5) 24 },
      { inst := .logicalImm .W64 .AND (.gpr 13#5) (.gpr 12#5) 0xffff#64 },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 22#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 22#5) (.gpr 13#5) .UXTX 2) },
      { inst := .logicalShift .W64 .ORR (.gpr 13#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 25#5) (.gpr 14#5) .SXTW 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .cbz .W64 true (.gpr 13#5) 0xffffffffffffffd0#64 } }

private def mainSort_blkBytes_16 : List (BitVec 8) :=
  [0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x23#8, 0x25#8, 0x91#8, 0xe0#8, 0x4f#8, 0x82#8, 0x3d#8, 0xe0#8, 0x4b#8, 0x82#8, 0x3d#8, 0xe0#8, 0x47#8, 0x82#8, 0x3d#8, 0xe0#8, 0x43#8, 0x82#8, 0x3d#8, 0xe0#8, 0x3f#8, 0x82#8, 0x3d#8, 0xe0#8, 0x3b#8, 0x82#8, 0x3d#8, 0xe0#8, 0x37#8, 0x82#8, 0x3d#8, 0xe0#8, 0x33#8, 0x82#8, 0x3d#8, 0xe0#8, 0x2f#8, 0x82#8, 0x3d#8, 0xe0#8, 0x2b#8, 0x82#8, 0x3d#8, 0xe0#8, 0x27#8, 0x82#8, 0x3d#8, 0xe0#8, 0x23#8, 0x82#8, 0x3d#8, 0xe0#8, 0x1f#8, 0x82#8, 0x3d#8, 0xe0#8, 0x1b#8, 0x82#8, 0x3d#8, 0xe0#8, 0x17#8, 0x82#8, 0x3d#8, 0xe0#8, 0x13#8, 0x82#8, 0x3d#8]

@[expose] def mainSort_blk_16 : FnMachBlock :=
  { startOff := 640,
    insts := [
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 2376#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x930#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x920#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x910#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x900#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x8f0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x8e0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x8d0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x8c0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x8b0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x8a0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x890#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x880#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x870#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x860#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x850#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x840#64) }
    ],
    term := none }

private def mainSort_blkBytes_17 : List (BitVec 8) :=
  [0x28#8, 0x79#8, 0x28#8, 0xb8#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x04#8, 0xf1#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_17 : FnMachBlock :=
  { startOff := 716,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 256#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff4#64 } }

private def mainSort_blkBytes_18 : List (BitVec 8) :=
  [0xc8#8, 0xaa#8, 0x8a#8, 0x52#8, 0x89#8, 0x2d#8, 0x80#8, 0x52#8, 0xea#8, 0x1f#8, 0x80#8, 0x52#8, 0xa8#8, 0xaa#8, 0xaa#8, 0x72#8, 0xeb#8, 0x23#8, 0x25#8, 0x91#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSort_blk_18 : FnMachBlock :=
  { startOff := 732,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x5556#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x16c#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0xff#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x5555#16 16 },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.sp) 2376#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

private def mainSort_blkBytes_19 : List (BitVec 8) :=
  [0x29#8, 0x0d#8, 0x00#8, 0x51#8, 0x3f#8, 0x09#8, 0x00#8, 0x71#8, 0xe9#8, 0x03#8, 0x0c#8, 0x2a#8, 0x09#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_19 : FnMachBlock :=
  { startOff := 756,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 3#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 2#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0xa0#64 } }

private def mainSort_blkBytes_20 : List (BitVec 8) :=
  [0x2c#8, 0x7d#8, 0x28#8, 0x9b#8, 0x3f#8, 0xfd#8, 0x0b#8, 0x71#8, 0x8d#8, 0xfd#8, 0x60#8, 0xd3#8, 0xac#8, 0xfd#8, 0x4c#8, 0x8b#8, 0x0c#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_20 : FnMachBlock :=
  { startOff := 772,
    insts := [
      { inst := .dataProc3 .W64 .SMADDL (.gpr 12#5) (.gpr 9#5) (.gpr 8#5) (.xzr) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 767#12 false },
      { inst := .bitfield .W64 .UBFM (.gpr 13#5) (.gpr 12#5) 32 63 },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 13#5) (.gpr 12#5) .LSR 63 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffe0#64 } }

private def mainSort_blkBytes_21 : List (BitVec 8) :=
  [0x9f#8, 0xfd#8, 0x03#8, 0x71#8, 0x8e#8, 0x7d#8, 0x40#8, 0x93#8, 0xed#8, 0x03#8, 0x1f#8, 0x2a#8, 0x8f#8, 0xc1#8, 0x8a#8, 0x1a#8, 0xef#8, 0x05#8, 0x00#8, 0x11#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSort_blk_21 : FnMachBlock :=
  { startOff := 792,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 255#12 false },
      { inst := .bitfield .W64 .SBFM (.gpr 14#5) (.gpr 12#5) 0 31 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 15#5) (.gpr 12#5) (.gpr 10#5) .GT },
      { inst := .addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 1#12 false }
    ],
    term := some { inst := .b 0x1c#64 } }

private def mainSort_blkBytes_22 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x02#8, 0xaa#8]

@[expose] def mainSort_blk_22 : FnMachBlock :=
  { startOff := 816,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := none }

private def mainSort_blkBytes_23 : List (BitVec 8) :=
  [0xce#8, 0x05#8, 0x00#8, 0x91#8, 0xad#8, 0x05#8, 0x00#8, 0x11#8, 0x70#8, 0x79#8, 0x20#8, 0xb8#8, 0xdf#8, 0x01#8, 0x0f#8, 0xeb#8, 0x80#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_23 : FnMachBlock :=
  { startOff := 820,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 16#5) (.RegOffset (.gpr 11#5) (.gpr 0#5) .UXTX 2) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 14#5) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffb0#64 } }

private def mainSort_blkBytes_24 : List (BitVec 8) :=
  [0x70#8, 0x79#8, 0x6e#8, 0xb8#8, 0x11#8, 0x5e#8, 0x18#8, 0x53#8, 0x32#8, 0x02#8, 0x04#8, 0x11#8, 0xd1#8, 0xda#8, 0x71#8, 0xb8#8, 0xd2#8, 0xda#8, 0x72#8, 0xb8#8, 0x51#8, 0x02#8, 0x11#8, 0x4b#8, 0xf2#8, 0x03#8, 0x0d#8, 0x2a#8]

@[expose] def mainSort_blk_24 : FnMachBlock :=
  { startOff := 840,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.RegOffset (.gpr 11#5) (.gpr 14#5) .UXTX 2) },
      { inst := .bitfield .W32 .UBFM (.gpr 17#5) (.gpr 16#5) 24 23 },
      { inst := .addSubImm .W32 .ADD (.gpr 18#5) (.gpr 17#5) 256#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.RegOffset (.gpr 22#5) (.gpr 17#5) .SXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.RegOffset (.gpr 22#5) (.gpr 18#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUB (.gpr 17#5) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := none }

private def mainSort_blkBytes_25 : List (BitVec 8) :=
  [0x61#8, 0xd9#8, 0x72#8, 0xb8#8, 0x83#8, 0x01#8, 0x12#8, 0x0b#8, 0x20#8, 0x5c#8, 0x18#8, 0x53#8, 0x02#8, 0x00#8, 0x04#8, 0x11#8, 0xc0#8, 0xda#8, 0x60#8, 0xb8#8, 0xc2#8, 0xda#8, 0x62#8, 0xb8#8, 0x40#8, 0x00#8, 0x00#8, 0x4b#8, 0x62#8, 0x7c#8, 0x40#8, 0x93#8, 0x1f#8, 0x00#8, 0x11#8, 0x6b#8, 0x49#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_25 : FnMachBlock :=
  { startOff := 868,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.RegOffset (.gpr 11#5) (.gpr 18#5) .SXTW 2) },
      { inst := .addSubShift .W32 .ADD (.gpr 3#5) (.gpr 12#5) (.gpr 18#5) .LSL 0 },
      { inst := .bitfield .W32 .UBFM (.gpr 0#5) (.gpr 1#5) 24 23 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 0#5) 256#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 0#5) (.RegOffset (.gpr 22#5) (.gpr 0#5) .SXTW 2) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 22#5) (.gpr 2#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUB (.gpr 0#5) (.gpr 2#5) (.gpr 0#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 2#5) (.gpr 3#5) 0 31 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 0#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0xffffffffffffffa8#64 } }

private def mainSort_blkBytes_26 : List (BitVec 8) :=
  [0x40#8, 0x7e#8, 0x40#8, 0x93#8, 0x61#8, 0x79#8, 0x22#8, 0xb8#8, 0x12#8, 0x00#8, 0x0c#8, 0x6b#8, 0x6a#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_26 : FnMachBlock :=
  { startOff := 908,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 0#5) (.gpr 18#5) 0 31 },
      { inst := .str .W32 (.gpr 1#5) (.RegOffset (.gpr 11#5) (.gpr 2#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.gpr 18#5) (.gpr 0#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffcc#64 } }

private def mainSort_blkBytes_27 : List (BitVec 8) :=
  [0xe6#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_27 : FnMachBlock :=
  { startOff := 924,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff98#64 } }

private def mainSort_blkBytes_28 : List (BitVec 8) :=
  [0xfb#8, 0x03#8, 0x1f#8, 0xaa#8, 0xf3#8, 0x03#8, 0x1f#8, 0x2a#8, 0x28#8, 0x13#8, 0x00#8, 0xd1#8, 0xef#8, 0x03#8, 0x01#8, 0x91#8, 0xe8#8, 0x07#8, 0x00#8, 0xf9#8, 0xfa#8, 0x3f#8, 0x00#8, 0xb9#8, 0xf9#8, 0x1b#8, 0x00#8, 0xf9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSort_blk_28 : FnMachBlock :=
  { startOff := 928,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 25#5) 4#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 15#5) (.sp) 64#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.sp) 0x3c#64) },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x30#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def mainSort_blkBytes_29 : List (BitVec 8) :=
  [0x7b#8, 0x07#8, 0x00#8, 0x91#8, 0x7f#8, 0x03#8, 0x04#8, 0xf1#8, 0x20#8, 0x17#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_29 : FnMachBlock :=
  { startOff := 960,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.gpr 27#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 27#5) 256#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2e4#64 } }

private def mainSort_blkBytes_30 : List (BitVec 8) :=
  [0xe8#8, 0x23#8, 0x25#8, 0x91#8, 0x1c#8, 0x79#8, 0x7b#8, 0xb8#8, 0x88#8, 0x5f#8, 0x18#8, 0x53#8, 0x09#8, 0x7d#8, 0x40#8, 0x93#8, 0xda#8, 0xca#8, 0x28#8, 0x8b#8, 0xfb#8, 0x27#8, 0x01#8, 0xa9#8, 0xfb#8, 0x03#8, 0x1f#8, 0xaa#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSort_blk_30 : FnMachBlock :=
  { startOff := 972,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 2376#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.RegOffset (.gpr 8#5) (.gpr 27#5) .UXTX 2) },
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 28#5) 24 23 },
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 8#5) 0 31 },
      { inst := .addSubExt .W64 .ADD (.gpr 26#5) (.gpr 22#5) (.gpr 8#5) .SXTW 2 },
      { inst := .stp .W64 (.gpr 27#5) (.gpr 9#5) (.Offset (.sp) 0x10#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x1c#64 } }

private def mainSort_blkBytes_31 : List (BitVec 8) :=
  [0x88#8, 0x02#8, 0x0b#8, 0x32#8, 0x48#8, 0x03#8, 0x00#8, 0xb9#8]

@[expose] def mainSort_blk_31 : FnMachBlock :=
  { startOff := 1004,
    insts := [
      { inst := .logicalImm .W32 .ORR (.gpr 8#5) (.gpr 20#5) 0x20000000200000#64 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 26#5) 0x0#64) }
    ],
    term := none }

private def mainSort_blkBytes_32 : List (BitVec 8) :=
  [0x7b#8, 0x07#8, 0x00#8, 0x91#8, 0x5a#8, 0x13#8, 0x00#8, 0x91#8, 0x7f#8, 0x03#8, 0x04#8, 0xf1#8, 0x20#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_32 : FnMachBlock :=
  { startOff := 1012,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.gpr 27#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 4#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 27#5) 256#12 false }
    ],
    term := some { inst := .bCond .EQ 0xa4#64 } }

private def mainSort_blkBytes_33 : List (BitVec 8) :=
  [0x9f#8, 0x03#8, 0x1b#8, 0xeb#8, 0x60#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_33 : FnMachBlock :=
  { startOff := 1028,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 28#5) (.gpr 27#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffec#64 } }

private def mainSort_blkBytes_34 : List (BitVec 8) :=
  [0x54#8, 0x03#8, 0x40#8, 0xb9#8, 0xf4#8, 0xfe#8, 0xaf#8, 0x37#8]

@[expose] def mainSort_blk_34 : FnMachBlock :=
  { startOff := 1036,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.gpr 26#5) 0x0#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 20#5) 21 0xffffffffffffffdc#64 } }

private def mainSort_blkBytes_35 : List (BitVec 8) :=
  [0x48#8, 0x07#8, 0x40#8, 0xb9#8, 0x08#8, 0x79#8, 0x0a#8, 0x12#8, 0x15#8, 0x05#8, 0x00#8, 0x51#8, 0xbf#8, 0x02#8, 0x14#8, 0x6b#8, 0x4d#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_35 : FnMachBlock :=
  { startOff := 1044,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 26#5) 0x4#64) },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0xffdfffffffdfffff#64 },
      { inst := .addSubImm .W32 .SUB (.gpr 21#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 21#5) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xffffffffffffffc8#64 } }

private def mainSort_blkBytes_36 : List (BitVec 8) :=
  [0xe9#8, 0x2f#8, 0x40#8, 0xb9#8, 0x3f#8, 0x11#8, 0x00#8, 0x71#8, 0x6a#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_36 : FnMachBlock :=
  { startOff := 1064,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 4#12 false }
    ],
    term := some { inst := .bCond .GE 0x4c#64 } }

private def mainSort_blkBytes_37 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x13#8, 0x2a#8, 0xf3#8, 0x13#8, 0x40#8, 0xf9#8, 0xe0#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe3#8, 0x3f#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x03#8, 0x14#8, 0x2a#8, 0xe5#8, 0x03#8, 0x15#8, 0x2a#8, 0xe6#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xb9#8, 0xc8#8, 0x12#8, 0xf8#8, 0x37#8]

@[expose] def mainSort_blk_37 : FnMachBlock :=
  { startOff := 1076,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.sp) 0x3c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom mainQSort3AtomId 0) 7 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 31 0x258#64 } }

private def mainSort_blkBytes_38 : List (BitVec 8) :=
  [0x28#8, 0x03#8, 0x14#8, 0x4b#8, 0x54#8, 0x03#8, 0x40#8, 0xb9#8, 0xef#8, 0x03#8, 0x01#8, 0x91#8, 0x08#8, 0x01#8, 0x15#8, 0x0b#8, 0x13#8, 0x05#8, 0x00#8, 0x11#8, 0xdd#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_38 : FnMachBlock :=
  { startOff := 1124,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 25#5) (.gpr 20#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.gpr 26#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 15#5) (.sp) 64#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 19#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffff74#64 } }

private def mainSort_blkBytes_39 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x05#8, 0x01#8, 0x14#8, 0x4b#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x20#8, 0x01#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1b#8, 0x2a#8, 0xe4#8, 0x03#8, 0x13#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe5#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_39 : FnMachBlock :=
  { startOff := 1148,
    insts := [
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 5 (.sym "stderr" false) (0) (.gpr 9#5) },
      { inst := .addSubShift .W32 .SUB (.gpr 5#5) (.gpr 8#5) (.gpr 20#5) .LSL 0 },
      { inst := .nop, reloc := .adrpAdd 6 (.atom str1_1_offebAtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "fprintf" false) 8 0 }
    ],
    term := some { inst := .b 0xffffffffffffff94#64 } }

private def mainSort_blkBytes_40 : List (BitVec 8) :=
  [0x94#8, 0x7f#8, 0x40#8, 0x93#8, 0xfc#8, 0x03#8, 0x21#8, 0x91#8, 0xfa#8, 0x3f#8, 0x40#8, 0xb9#8, 0x88#8, 0x6b#8, 0x74#8, 0x38#8, 0x88#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def mainSort_blk_40 : FnMachBlock :=
  { startOff := 1188,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 20#5) (.gpr 28#5) 0 31 },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 2112#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.sp) 0x3c#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 28#5) (.gpr 20#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x10#64 } }

private def mainSort_blkBytes_41 : List (BitVec 8) :=
  [0xc0#8, 0x7d#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xef#8, 0x03#8, 0x01#8, 0x91#8]

@[expose] def mainSort_blk_41 : FnMachBlock :=
  { startOff := 1208,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3ee#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 15#5) (.sp) 64#12 false }
    ],
    term := none }

private def mainSort_blkBytes_42 : List (BitVec 8) :=
  [0xc8#8, 0x12#8, 0x00#8, 0x91#8, 0xf9#8, 0x1b#8, 0x40#8, 0xf9#8, 0xfb#8, 0x0b#8, 0x40#8, 0xf9#8, 0x08#8, 0x09#8, 0x14#8, 0x8b#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0xed#8, 0x03#8, 0x11#8, 0x91#8]

@[expose] def mainSort_blk_42 : FnMachBlock :=
  { startOff := 1220,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 22#5) 4#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 20#5) .LSL 2 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 13#5) (.sp) 1088#12 false }
    ],
    term := none }

private def mainSort_blkBytes_43 : List (BitVec 8) :=
  [0x0a#8, 0xad#8, 0x7f#8, 0x29#8, 0x08#8, 0x01#8, 0x10#8, 0x91#8, 0x4a#8, 0x79#8, 0x0a#8, 0x12#8, 0xaa#8, 0x69#8, 0x29#8, 0xb8#8, 0x6a#8, 0x79#8, 0x0a#8, 0x12#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xea#8, 0x69#8, 0x29#8, 0xb8#8, 0x29#8, 0x11#8, 0x00#8, 0x91#8, 0x3f#8, 0x01#8, 0x10#8, 0xf1#8, 0xe1#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_43 : FnMachBlock :=
  { startOff := 1244,
    insts := [
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 8#5) 0xfffffffffffffffc#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1024#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 10#5) 0xffdfffffffdfffff#64 },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 13#5) (.gpr 9#5) .UXTX 0) },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 11#5) 0xffdfffffffdfffff#64 },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 15#5) (.gpr 9#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 4#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 9#5) 1024#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffdc#64 } }

private def mainSort_blkBytes_44 : List (BitVec 8) :=
  [0xe8#8, 0x0f#8, 0x40#8, 0xf9#8, 0xc9#8, 0x7a#8, 0xa8#8, 0xb8#8, 0xa8#8, 0x79#8, 0x74#8, 0xb8#8, 0x29#8, 0xf9#8, 0x6a#8, 0x92#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0xcb#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_44 : FnMachBlock :=
  { startOff := 1284,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 13#5) (.gpr 20#5) .UXTX 2) },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 9#5) 0xffffffffffdfffff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0x38#64 } }

private def mainSort_blkBytes_45 : List (BitVec 8) :=
  [0xe9#8, 0x0f#8, 0x40#8, 0xf9#8, 0x35#8, 0x01#8, 0x04#8, 0x11#8, 0xc9#8, 0xda#8, 0x75#8, 0xb8#8, 0x2a#8, 0x79#8, 0x0a#8, 0x12#8, 0xe9#8, 0x79#8, 0x74#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0x6d#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_45 : FnMachBlock :=
  { startOff := 1308,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x18#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 21#5) (.gpr 9#5) 256#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 22#5) (.gpr 21#5) .SXTW 2) },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 9#5) 0xffdfffffffdfffff#64 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 15#5) (.gpr 20#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x8c#64 } }

private def mainSort_blkBytes_46 : List (BitVec 8) :=
  [0x2b#8, 0xcb#8, 0x2a#8, 0x8b#8, 0x14#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSort_blk_46 : FnMachBlock :=
  { startOff := 1340,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 11#5) (.gpr 25#5) (.gpr 10#5) .SXTW 2 }
    ],
    term := some { inst := .b 0x50#64 } }

private def mainSort_blkBytes_47 : List (BitVec 8) :=
  [0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0xc1#8, 0x28#8, 0xeb#8, 0x8a#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_47 : FnMachBlock :=
  { startOff := 1348,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubExt .W64 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .SXTW 0 }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffd0#64 } }

private def mainSort_blkBytes_48 : List (BitVec 8) :=
  [0x2a#8, 0x7b#8, 0x69#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x4b#8, 0x7f#8, 0x8a#8, 0x0a#8, 0x6a#8, 0x01#8, 0x0a#8, 0x0b#8, 0x0b#8, 0xcb#8, 0x6a#8, 0x38#8, 0x8c#8, 0x6b#8, 0x6b#8, 0x38#8, 0xec#8, 0xfe#8, 0xff#8, 0x35#8]

@[expose] def mainSort_blk_48 : FnMachBlock :=
  { startOff := 1360,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 25#5) (.gpr 9#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .logicalShift .W32 .AND (.gpr 11#5) (.gpr 26#5) (.gpr 10#5) .ASR 31 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 24#5) (.gpr 10#5) .SXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 28#5) (.gpr 11#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 12#5) 0xffffffffffffffdc#64 } }

private def mainSort_blkBytes_49 : List (BitVec 8) :=
  [0xac#8, 0x79#8, 0xab#8, 0xb8#8, 0x88#8, 0x05#8, 0x00#8, 0x11#8, 0xa8#8, 0x79#8, 0x2b#8, 0xb8#8, 0xa8#8, 0x79#8, 0x74#8, 0xb8#8, 0x2a#8, 0x7b#8, 0x2c#8, 0xb8#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_49 : FnMachBlock :=
  { startOff := 1388,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 12#5) (.RegOffset (.gpr 13#5) (.gpr 11#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 13#5) (.gpr 11#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 13#5) (.gpr 20#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 25#5) (.gpr 12#5) .UXTX 2) }
    ],
    term := some { inst := .b 0xffffffffffffffc4#64 } }

private def mainSort_blkBytes_50 : List (BitVec 8) :=
  [0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0xcd#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_50 : FnMachBlock :=
  { startOff := 1412,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x38#64 } }

private def mainSort_blkBytes_51 : List (BitVec 8) :=
  [0x6c#8, 0xc5#8, 0x5f#8, 0xb8#8, 0x8c#8, 0x05#8, 0x00#8, 0x51#8, 0x4d#8, 0x7f#8, 0x8c#8, 0x0a#8, 0xac#8, 0x01#8, 0x0c#8, 0x0b#8, 0x0d#8, 0xcb#8, 0x6c#8, 0x38#8, 0x8e#8, 0x6b#8, 0x6d#8, 0x38#8, 0xee#8, 0xfe#8, 0xff#8, 0x35#8]

@[expose] def mainSort_blk_51 : FnMachBlock :=
  { startOff := 1424,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.PostIndex (.gpr 11#5) 0xfffffffffffffffc#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .logicalShift .W32 .AND (.gpr 13#5) (.gpr 26#5) (.gpr 12#5) .ASR 31 },
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 13#5) (.gpr 12#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 24#5) (.gpr 12#5) .SXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 28#5) (.gpr 13#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 14#5) 0xffffffffffffffdc#64 } }

private def mainSort_blkBytes_52 : List (BitVec 8) :=
  [0xee#8, 0x79#8, 0xad#8, 0xb8#8, 0xc9#8, 0x05#8, 0x00#8, 0x51#8, 0xe9#8, 0x79#8, 0x2d#8, 0xb8#8, 0xe9#8, 0x79#8, 0x74#8, 0xb8#8, 0x2c#8, 0x7b#8, 0x2e#8, 0xb8#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_52 : FnMachBlock :=
  { startOff := 1452,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.RegOffset (.gpr 15#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 15#5) (.gpr 13#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 15#5) (.gpr 20#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 12#5) (.RegOffset (.gpr 25#5) (.gpr 14#5) .UXTX 2) }
    ],
    term := some { inst := .b 0xffffffffffffffc4#64 } }

private def mainSort_blkBytes_53 : List (BitVec 8) :=
  [0x0a#8, 0x05#8, 0x00#8, 0x51#8, 0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_53 : FnMachBlock :=
  { startOff := 1476,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x20#64 } }

private def mainSort_blkBytes_54 : List (BitVec 8) :=
  [0x88#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def mainSort_blk_54 : FnMachBlock :=
  { startOff := 1488,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x10#64 } }

private def mainSort_blkBytes_55 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x40#8, 0xf9#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_55 : FnMachBlock :=
  { startOff := 1492,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x10#64 } }

private def mainSort_blkBytes_56 : List (BitVec 8) :=
  [0xe0#8, 0x7d#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xef#8, 0x03#8, 0x01#8, 0x91#8]

@[expose] def mainSort_blk_56 : FnMachBlock :=
  { startOff := 1504,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3ef#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 15#5) (.sp) 64#12 false }
    ],
    term := none }

private def mainSort_blkBytes_57 : List (BitVec 8) :=
  [0xc8#8, 0x0a#8, 0x14#8, 0x8b#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def mainSort_blk_57 : FnMachBlock :=
  { startOff := 1516,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 22#5) (.gpr 20#5) .LSL 2 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def mainSort_blkBytes_58 : List (BitVec 8) :=
  [0x0a#8, 0x69#8, 0x69#8, 0xb8#8, 0x4a#8, 0x01#8, 0x0b#8, 0x32#8, 0x0a#8, 0x69#8, 0x29#8, 0xb8#8, 0x29#8, 0x01#8, 0x10#8, 0x91#8, 0x3f#8, 0x01#8, 0x41#8, 0xf1#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_58 : FnMachBlock :=
  { startOff := 1524,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 0) },
      { inst := .logicalImm .W32 .ORR (.gpr 10#5) (.gpr 10#5) 0x20000000200000#64 },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1024#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 9#5) 64#12 true }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def mainSort_blkBytes_59 : List (BitVec 8) :=
  [0x7f#8, 0xff#8, 0x03#8, 0xf1#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x88#8, 0x6b#8, 0x34#8, 0x38#8, 0xa0#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_59 : FnMachBlock :=
  { startOff := 1548,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 27#5) 255#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 28#5) (.gpr 20#5) .UXTX 0) }
    ],
    term := some { inst := .bCond .EQ 0x94#64 } }

private def mainSort_blkBytes_60 : List (BitVec 8) :=
  [0xe8#8, 0x0f#8, 0x40#8, 0xf9#8, 0xc9#8, 0xda#8, 0x75#8, 0xb8#8, 0xcc#8, 0xff#8, 0x9f#8, 0x52#8, 0xc8#8, 0x7a#8, 0xa8#8, 0xb8#8, 0x0b#8, 0xf9#8, 0x6a#8, 0x92#8, 0x28#8, 0x79#8, 0x0a#8, 0x12#8, 0x0a#8, 0x01#8, 0x0b#8, 0x4b#8, 0x08#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def mainSort_blk_60 : FnMachBlock :=
  { startOff := 1564,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 22#5) (.gpr 21#5) .SXTW 2) },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0xfffe#16 0 },
      { inst := .ldr .W64 .W32 true (.gpr 8#5) (.RegOffset (.gpr 22#5) (.gpr 8#5) .UXTX 2) },
      { inst := .logicalImm .W64 .AND (.gpr 11#5) (.gpr 8#5) 0xffffffffffdfffff#64 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 9#5) 0xffdfffffffdfffff#64 },
      { inst := .addSubShift .W32 .SUB (.gpr 10#5) (.gpr 8#5) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 }
    ],
    term := none }

private def mainSort_blkBytes_61 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x49#8, 0x29#8, 0xc8#8, 0x1a#8, 0x3f#8, 0x01#8, 0x0c#8, 0x6b#8, 0xac#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_61 : FnMachBlock :=
  { startOff := 1596,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .ASRV (.gpr 9#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffff4#64 } }

private def mainSort_blkBytes_62 : List (BitVec 8) :=
  [0x49#8, 0x05#8, 0x00#8, 0x71#8, 0x0b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_62 : FnMachBlock :=
  { startOff := 1612,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.gpr 9#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x40#64 } }

private def mainSort_blkBytes_63 : List (BitVec 8) :=
  [0xec#8, 0x07#8, 0x40#8, 0xf9#8, 0x8b#8, 0x09#8, 0x0b#8, 0x8b#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSort_blk_63 : FnMachBlock :=
  { startOff := 1620,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 2 }
    ],
    term := some { inst := .b 0x10#64 } }

private def mainSort_blkBytes_64 : List (BitVec 8) :=
  [0x4c#8, 0x05#8, 0x00#8, 0x91#8, 0x9f#8, 0x05#8, 0x00#8, 0xf1#8, 0x49#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_64 : FnMachBlock :=
  { startOff := 1632,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 12#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 12#5) 1#12 false }
    ],
    term := some { inst := .bCond .LS 0x28#64 } }

private def mainSort_blkBytes_65 : List (BitVec 8) :=
  [0x6c#8, 0x79#8, 0xaa#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0xd1#8, 0x4d#8, 0x25#8, 0xc8#8, 0x1a#8, 0x9f#8, 0x85#8, 0x00#8, 0x71#8, 0xed#8, 0x7a#8, 0x2c#8, 0x78#8, 0x0c#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_65 : FnMachBlock :=
  { startOff := 1644,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 12#5) (.RegOffset (.gpr 11#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 13#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 33#12 false },
      { inst := .str .H16 (.gpr 13#5) (.RegOffset (.gpr 23#5) (.gpr 12#5) .UXTX 1) }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffe0#64 } }

private def mainSort_blkBytes_66 : List (BitVec 8) :=
  [0x8c#8, 0x01#8, 0x1a#8, 0x0b#8, 0xed#8, 0xda#8, 0x2c#8, 0x78#8, 0xf5#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_66 : FnMachBlock :=
  { startOff := 1668,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 26#5) .LSL 0 },
      { inst := .str .H16 (.gpr 13#5) (.RegOffset (.gpr 23#5) (.gpr 12#5) .SXTW 1) }
    ],
    term := some { inst := .b 0xffffffffffffffd4#64 } }

private def mainSort_blkBytes_67 : List (BitVec 8) :=
  [0x28#8, 0x29#8, 0xc8#8, 0x1a#8, 0x1f#8, 0x41#8, 0x40#8, 0x71#8, 0x4b#8, 0xe9#8, 0xff#8, 0x54#8]

@[expose] def mainSort_blk_67 : FnMachBlock :=
  { startOff := 1680,
    insts := [
      { inst := .dataProc2 .W32 .ASRV (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 16#12 true }
    ],
    term := some { inst := .bCond .LT 0xfffffffffffffd28#64 } }

private def mainSort_blkBytes_68 : List (BitVec 8) :=
  [0x40#8, 0x7d#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xef#8, 0x03#8, 0x01#8, 0x91#8, 0x46#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_68 : FnMachBlock :=
  { startOff := 1692,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3ea#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 15#5) (.sp) 64#12 false }
    ],
    term := some { inst := .b 0xfffffffffffffd18#64 } }

private def mainSort_blkBytes_69 : List (BitVec 8) :=
  [0xe8#8, 0x2f#8, 0x40#8, 0xb9#8, 0x1f#8, 0x11#8, 0x00#8, 0x71#8, 0x2a#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def mainSort_blk_69 : FnMachBlock :=
  { startOff := 1708,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 4#12 false }
    ],
    term := some { inst := .bCond .GE 0x64#64 } }

private def mainSort_blkBytes_70 : List (BitVec 8) :=
  [0xff#8, 0x43#8, 0x35#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def mainSort_blk_70 : FnMachBlock :=
  { startOff := 1720,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 3408#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def mainSort_blkBytes_71 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x01#8, 0x40#8, 0xf9#8, 0x21#8, 0x04#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x54#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_71 : FnMachBlock :=
  { startOff := 1752,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 5 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 7 (.atom str1_1_offc9AtomId 0) 0 (.gpr 0#5) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x21#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fwrite" false) 4 1 }
    ],
    term := some { inst := .b 0xfffffffffffff950#64 } }

private def mainSort_blkBytes_72 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x01#8, 0x40#8, 0xf9#8, 0x61#8, 0x03#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x94#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def mainSort_blk_72 : FnMachBlock :=
  { startOff := 1784,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 5 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 8 (.atom str1_1_off5cAtomId 0) 0 (.gpr 0#5) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1b#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fwrite" false) 4 1 }
    ],
    term := some { inst := .b 0xfffffffffffffa50#64 } }

private def mainSort_blkBytes_73 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0xe2#8, 0x3f#8, 0x40#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0xe3#8, 0x03#8, 0x13#8, 0x2a#8, 0x44#8, 0x00#8, 0x13#8, 0x4b#8, 0xff#8, 0x43#8, 0x35#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def mainSort_blk_73 : FnMachBlock :=
  { startOff := 1816,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 5 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.sp) 0x3c#64) },
      { inst := .nop, reloc := .adrpAdd 9 (.atom str1_1_off11bAtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 4#5) (.gpr 2#5) (.gpr 19#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 3408#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 2 (.sym "fprintf" false) 8 } }

@[expose] def mainSortMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bz__AssertH__fail" false, 1, 0), (.atom mainQSort3AtomId 0, 7, 0), (.sym "fprintf" false, 8, 0), (.sym "fwrite" false, 4, 1), (.sym "memset" false, 3, 1), (.sym "stderr" false, 0, 0), (.atom str1_1_offebAtomId 0, 0, 0), (.atom str1_1_offc9AtomId 0, 0, 0), (.atom str1_1_off5cAtomId 0, 0, 0), (.atom str1_1_off11bAtomId 0, 0, 0)],
    blocks := (List.append (List.append (List.append [mainSort_blk_0, mainSort_blk_1, mainSort_blk_2, mainSort_blk_3, mainSort_blk_4, mainSort_blk_5, mainSort_blk_6, mainSort_blk_7, mainSort_blk_8] [mainSort_blk_9, mainSort_blk_10, mainSort_blk_11, mainSort_blk_12, mainSort_blk_13, mainSort_blk_14, mainSort_blk_15, mainSort_blk_16, mainSort_blk_17]) (List.append [mainSort_blk_18, mainSort_blk_19, mainSort_blk_20, mainSort_blk_21, mainSort_blk_22, mainSort_blk_23, mainSort_blk_24, mainSort_blk_25, mainSort_blk_26] [mainSort_blk_27, mainSort_blk_28, mainSort_blk_29, mainSort_blk_30, mainSort_blk_31, mainSort_blk_32, mainSort_blk_33, mainSort_blk_34, mainSort_blk_35, mainSort_blk_36])) (List.append (List.append [mainSort_blk_37, mainSort_blk_38, mainSort_blk_39, mainSort_blk_40, mainSort_blk_41, mainSort_blk_42, mainSort_blk_43, mainSort_blk_44, mainSort_blk_45] [mainSort_blk_46, mainSort_blk_47, mainSort_blk_48, mainSort_blk_49, mainSort_blk_50, mainSort_blk_51, mainSort_blk_52, mainSort_blk_53, mainSort_blk_54]) (List.append [mainSort_blk_55, mainSort_blk_56, mainSort_blk_57, mainSort_blk_58, mainSort_blk_59, mainSort_blk_60, mainSort_blk_61, mainSort_blk_62, mainSort_blk_63] [mainSort_blk_64, mainSort_blk_65, mainSort_blk_66, mainSort_blk_67, mainSort_blk_68, mainSort_blk_69, mainSort_blk_70, mainSort_blk_71, mainSort_blk_72, mainSort_blk_73]))) }

@[expose] def mainSort_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 12#5, .i64), (.gpr 24#5, .i64), (.gpr 13#5, .i64), (.gpr 22#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 12#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 24#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 9#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 9#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false }
]

@[expose] def mainSort_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 9#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 10#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5, .i64), (.gpr 9#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 22#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 15#5, .i64), (.gpr 9#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 9#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 18#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 9#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 11#5, .entrySp (-1128)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 16#5, .i64), (.gpr 15#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false }
]

@[expose] def mainSort_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 3, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.gpr 24#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.slot 3, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.slot 2, .i64), (.gpr 20#5, .i64), (.slot 3, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.slot 2, .i64), (.gpr 20#5, .i64), (.slot 3, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 13#5, .entrySp (-2416)), (.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 13#5, .entrySp (-2416)), (.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 13#5, .entrySp (-2416)), (.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false }
]

@[expose] def mainSort_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-3504), symLocs := [(.gpr 13#5, .entrySp (-2416)), (.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.slot 3, .i64), (.gpr 22#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 13#5, .entrySp (-2416)), (.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.slot 0, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.slot 0, .i64), (.gpr 9#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.slot 3, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.gpr 28#5, .entrySp (-1392)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 20#5, .i64), (.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.slot 3, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.slot 1, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 8#5, .i64), (.slot 1, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.slot 1, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 9#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64)], hasFlags := false }
]

@[expose] def mainSort_blockIns_c4 : List FnBlockInHint := [
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 23#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr 9#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.gpr 15#5, .entrySp (-3440)), (.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.slot 4, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.slot 1, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.slot 4, .i64), (.gpr 23#5, .i64), (.slot 0, .i64)], hasFlags := false },
  { spOff := (-3504), symLocs := [(.slot 5, .savedCallee .x29), (.slot 6, .savedCallee .x30), (.slot 7, .savedCallee .x28), (.slot 8, .savedCallee .x27), (.slot 9, .savedCallee .x26), (.slot 10, .savedCallee .x25), (.slot 11, .savedCallee .x24), (.slot 12, .savedCallee .x23), (.slot 13, .savedCallee .x22), (.slot 14, .savedCallee .x21), (.slot 15, .savedCallee .x20), (.slot 16, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def mainSortHints : FnHints :=
  { layout := {
      frameSize := 3504,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8, .slot 4 32 8, .pad 40 4, .alloca 0 44 3364, .slot 5 3408 8, .slot 6 3416 8, .slot 7 3424 8, .slot 8 3432 8, .slot 9 3440 8, .slot 10 3448 8, .slot 11 3456 8, .slot 12 3464 8, .slot 13 3472 8, .slot 14 3480 8, .slot 15 3488 8, .slot 16 3496 8] },
    blockIns := (List.append (List.append mainSort_blockIns_c0 mainSort_blockIns_c1) (List.append mainSort_blockIns_c2 (List.append mainSort_blockIns_c3 mainSort_blockIns_c4))),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def mainSort_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [3],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 7],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 10],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 16],  -- %17
      .pure .trunc64to32 [12],  -- %18
      .pure (.const32 0x4#32) [],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .subFlags32 [2, 1],  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure .trunc64to32 [17],  -- %23
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [14],  -- %24
      .pure .zext32to64 [15]  -- %25
    ],
    term := .condBr (.flags .GE 4) 71 [14, 1, 10, 12, 8, 19] 1 [14, 0, 10, 12, 8, 19] }

-- Block 1 (%0=x22, %1=x26, %2=x24, %3=x23, %4=x25, %5=slot4)
@[expose] def mainSort_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x40004#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [3],  -- %14
      .pure .zext32to64 [1],  -- %15
      .call 4 [8, 1, 0] 1,  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure (.shl32Imm 1) [0],  -- %18
      .load .B8 false false 16,  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .zext32to64 [3],  -- %26
      .pure (.const32 0x2#32) [],  -- %27
      .pure .sub32 [9, 0],  -- %28
      .pure .zext32to64 [0],  -- %29
      .pure .add64 [0, 26],  -- %30
      .pure (.const64 0x8#64) [],  -- %31
      .pure .sub64 [1, 0],  -- %32
      .pure .zext32to64 [7],  -- %33
      .pure .zext32to64 [14]  -- %34
    ],
    term := .jump 2 [31, 1, 32, 0, 34, 2, 33, 30, 29, 8] }

-- Block 2 (%0=x23, %1=x12, %2=x24, %3=x13, %4=x22, %5=x11, %6=x26, %7=x25, %8=slot4, %9=slot0)
@[expose] def mainSort_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 1) [8],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .store .H16 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .pure .add64 [12, 13],  -- %15
      .load .B8 false false 0,  -- %16
      .pure (.const64 0x1#64) [],  -- %17
      .pure .sub64 [16, 0],  -- %18
      .pure (.const64 0x6#64) [],  -- %19
      .pure .sub64 [5, 0],  -- %20
      .pure .subFlags64 [6, 1],  -- %21
      .pure (.shl64Imm 1) [3],  -- %22
      .pure .add64 [22, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .store .H16 1 0,  -- effect
      .pure .trunc64to32 [21],  -- %25
      .pure (.shl32Imm 8) [9],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure (.shl64Imm 2) [0],  -- %29
      .pure .add64 [25, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .add32 [1, 0],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure (.shl64Imm 2) [0],  -- %35
      .pure .add64 [31, 0],  -- %36
      .store .W32 0 3,  -- effect
      .pure .add64 [34, 18],  -- %37
      .load .B8 false false 0,  -- %38
      .pure (.const64 0x2#64) [],  -- %39
      .pure .sub64 [25, 0],  -- %40
      .pure (.shl64Imm 1) [0],  -- %41
      .pure .add64 [41, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .store .H16 1 0,  -- effect
      .pure (.shl32Imm 8) [5],  -- %44
      .pure .or32 [28, 0],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure (.shl64Imm 2) [0],  -- %47
      .pure .add64 [43, 0],  -- %48
      .load .W32 false false 0,  -- %49
      .pure (.const32 0x1#32) [],  -- %50
      .pure .add32 [1, 0],  -- %51
      .pure .zext32to64 [6],  -- %52
      .pure (.shl64Imm 2) [0],  -- %53
      .pure .add64 [49, 0],  -- %54
      .store .W32 0 3,  -- effect
      .pure .add64 [52, 14],  -- %55
      .load .B8 false false 0,  -- %56
      .pure (.const64 0x3#64) [],  -- %57
      .pure .sub64 [43, 0],  -- %58
      .pure (.shl64Imm 1) [0],  -- %59
      .pure .add64 [59, 0],  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .store .H16 1 0,  -- effect
      .pure (.shl32Imm 8) [5],  -- %62
      .pure .or32 [24, 0],  -- %63
      .pure .zext32to64 [0],  -- %64
      .pure (.shl64Imm 2) [0],  -- %65
      .pure .add64 [61, 0],  -- %66
      .load .W32 false false 0,  -- %67
      .pure (.const32 0x1#32) [],  -- %68
      .pure .add32 [1, 0],  -- %69
      .pure .zext32to64 [6],  -- %70
      .pure (.shl64Imm 2) [0],  -- %71
      .pure .add64 [67, 0],  -- %72
      .store .W32 0 3,  -- effect
      .pure (.const64 0x0#64) [],  -- %73
      .pure .or64 [0, 68],  -- %74
      .pure .add64 [72, 16],  -- %75
      .load .B8 false false 0,  -- %76
      .pure (.shl32Imm 8) [0],  -- %77
      .pure .or32 [21, 0],  -- %78
      .pure .zext32to64 [0],  -- %79
      .pure (.shl64Imm 2) [0],  -- %80
      .pure .add64 [76, 0],  -- %81
      .load .W32 false false 0,  -- %82
      .pure (.const32 0x1#32) [],  -- %83
      .pure .add32 [1, 0],  -- %84
      .pure .zext32to64 [6],  -- %85
      .pure (.shl64Imm 2) [0],  -- %86
      .pure .add64 [82, 0],  -- %87
      .store .W32 0 3,  -- effect
      .pure (.const64 0x4#64) [],  -- %88
      .pure .sub64 [74, 0],  -- %89
      .pure (.const64 0x8#64) [],  -- %90
      .pure .sub64 [16, 0],  -- %91
      .pure .zext32to64 [15],  -- %92
      .pure .zext32to64 [14]  -- %93
    ],
    term := .condBr (.flags .HI 72) 2 [93, 4, 91, 1, 89, 2, 87, 86, 85, 84] 3 [79, 87, 91, 4, 93, 19, 0, 89, 86, 85, 84] }

-- Block 3 (%0=x9, %1=x26, %2=x24, %3=x12, %4=x23, %5=x10, %6=x8, %7=x22, %8=x25, %9=slot4, %10=slot0)
@[expose] def mainSort_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %11
      .pure .sub64 [11, 0],  -- %12
      .pure .subFlags64 [12, 1]  -- %13
    ],
    term := .condBr (.flags .CC 0) 6 [12, 11, 9, 6, 5, 4, 3] 4 [11, 10, 8, 7, 6, 12, 9, 5, 4, 3] }

-- Block 4 (%0=x24, %1=x12, %2=x10, %3=x8, %4=x22, %5=x26, %6=x23, %7=x25, %8=slot4, %9=slot0)
@[expose] def mainSort_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11]  -- %13
    ],
    term := .jump 5 [11, 0, 2, 12, 10, 9, 8, 13, 7, 6, 5, 4] }

-- Block 5 (%0=x10, %1=x11, %2=x9, %3=x12, %4=x8, %5=x22, %6=x26, %7=x24, %8=x23, %9=x25, %10=slot4, %11=slot0)
@[expose] def mainSort_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .store .H16 14 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 14],  -- %16
      .pure .add64 [14, 13],  -- %17
      .load .B8 false false 0,  -- %18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .sub64 [17, 0],  -- %20
      .pure (.shl32Imm 8) [2],  -- %21
      .pure .trunc64to32 [17],  -- %22
      .pure (.lsr32Imm 8) [0],  -- %23
      .pure .or32 [2, 0],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [21, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .zext32to64 [6],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [27, 0],  -- %33
      .store .W32 0 3,  -- effect
      .pure (.const64 0x1#64) [],  -- %34
      .pure .sub64 [18, 0],  -- %35
      .pure .zext32to64 [11]  -- %36
    ],
    term := .condBr (.neZero64 20) 5 [23, 1, 16, 33, 0, 31, 30, 29, 28, 27, 26, 25] 6 [30, 29, 28, 31, 27, 26, 25] }

-- Block 6 (%0=x26, %1=x24, %2=x23, %3=x22, %4=x25, %5=slot4, %6=slot0)
@[expose] def mainSort_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .zext32to64 [0]  -- %13
    ],
    term := .jump 7 [12, 4, 0, 11, 10, 13, 9, 8, 7] }

-- Block 7 (%0=x24, %1=x8, %2=x9, %3=x23, %4=x22, %5=x26, %6=x25, %7=slot4, %8=slot0)
@[expose] def mainSort_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [8, 7],  -- %9
      .load .B8 false false 0,  -- %10
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .pure .add64 [12, 10],  -- %13
      .store .B8 0 3,  -- effect
      .pure (.const64 0x22#64) [],  -- %14
      .pure .sub64 [2, 0],  -- %15
      .pure .subFlags64 [3, 1],  -- %16
      .pure (.shl64Imm 1) [14],  -- %17
      .pure .add64 [14, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .store .H16 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %20
      .pure .add64 [18, 0]  -- %21
    ],
    term := .condBr (.flags .NE 5) 7 [21, 9, 0, 18, 17, 16, 15, 14, 13] 8 [17, 21, 16, 15, 14, 18, 13] }

-- Block 8 (%0=x22, %1=x24, %2=x26, %3=x25, %4=slot4, %5=x23, %6=slot0)
@[expose] def mainSort_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x4#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .GE 0) 72 [11, 10, 9, 8, 7, 6, 5] 9 [11, 10, 9, 8, 7, 6, 5] }

-- Block 9 (%0=x22, %1=x24, %2=x26, %3=x25, %4=slot4, %5=x23, %6=slot0)
@[expose] def mainSort_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure (.const64 0x4#64) [],  -- %12
      .pure .add64 [4, 0],  -- %13
      .load .W32 false false 5,  -- %14
      .pure .zext32to64 [0]  -- %15
    ],
    term := .jump 10 [2, 4, 0, 14, 13, 15, 12, 11, 10, 9] }

-- Block 10 (%0=x8, %1=x10, %2=x9, %3=x24, %4=x26, %5=x22, %6=x25, %7=slot4, %8=x23, %9=slot0)
@[expose] def mainSort_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [9, 8],  -- %10
      .load .W32 false false 0,  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure .add64 [13, 12],  -- %14
      .store .W32 0 1,  -- effect
      .pure (.const64 0x4#64) [],  -- %15
      .pure .add64 [14, 0],  -- %16
      .pure (.const64 0x40000#64) [],  -- %17
      .pure .sub64 [1, 0],  -- %18
      .pure .subFlags64 [2, 1],  -- %19
      .pure .zext32to64 [6]  -- %20
    ],
    term := .condBr (.flags .NE 1) 10 [20, 4, 0, 17, 16, 15, 14, 13, 12, 11] 11 [17, 16, 15, 14, 13, 12, 11] }

-- Block 11 (%0=x24, %1=x26, %2=x22, %3=x25, %4=slot4, %5=x23, %6=slot0)
@[expose] def mainSort_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 6,  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure (.const32 0x5#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure (.shl32Imm 8) [6],  -- %14
      .pure .zext32to64 [1],  -- %15
      .pure .zext32to64 [1],  -- %16
      .pure .zext32to64 [6]  -- %17
    ],
    term := .jump 12 [2, 17, 1, 15, 14, 0, 16, 13, 12, 11] }

-- Block 12 (%0=x11, %1=x24, %2=x12, %3=x22, %4=x25, %5=x9, %6=x26, %7=slot4, %8=x23, %9=slot0)
@[expose] def mainSort_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure .add64 [10, 11],  -- %12
      .load .B8 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure (.shl32Imm 16) [0],  -- %15
      .pure (.const64 0x6#64) [],  -- %16
      .pure .sub64 [5, 0],  -- %17
      .pure .subFlags64 [6, 1],  -- %18
      .pure (.extr32 24) [5, 3],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure (.const64 0xffff#64) [],  -- %21
      .pure .and64 [1, 0],  -- %22
      .pure (.shl32Imm 16) [3],  -- %23
      .pure (.shl64Imm 2) [1],  -- %24
      .pure .add64 [21, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure (.shl64Imm 2) [6],  -- %29
      .pure .add64 [26, 0],  -- %30
      .store .W32 0 2,  -- effect
      .pure (.const64 0x1#64) [],  -- %31
      .pure .sub64 [20, 0],  -- %32
      .pure .sext32to64 [4],  -- %33
      .pure (.shl64Imm 2) [0],  -- %34
      .pure .add64 [30, 0],  -- %35
      .pure .trunc64to32 [24],  -- %36
      .store .W32 1 0,  -- effect
      .pure .add64 [35, 4],  -- %37
      .load .B8 false false 0,  -- %38
      .pure (.extr32 24) [0, 15],  -- %39
      .pure .zext32to64 [0],  -- %40
      .pure (.const64 0xffff#64) [],  -- %41
      .pure .and64 [1, 0],  -- %42
      .pure (.shl32Imm 16) [3],  -- %43
      .pure (.shl64Imm 2) [1],  -- %44
      .pure .add64 [41, 0],  -- %45
      .load .W32 false false 0,  -- %46
      .pure (.const32 0x1#32) [],  -- %47
      .pure .sub32 [1, 0],  -- %48
      .pure (.shl64Imm 2) [6],  -- %49
      .pure .add64 [46, 0],  -- %50
      .store .W32 0 2,  -- effect
      .pure .sext32to64 [2],  -- %51
      .pure (.shl64Imm 2) [0],  -- %52
      .pure .add64 [48, 0],  -- %53
      .pure .trunc64to32 [21],  -- %54
      .store .W32 1 0,  -- effect
      .pure (.const64 0x2#64) [],  -- %55
      .pure .sub64 [44, 0],  -- %56
      .pure .add64 [55, 0],  -- %57
      .load .B8 false false 0,  -- %58
      .pure (.extr32 24) [0, 15],  -- %59
      .pure .zext32to64 [0],  -- %60
      .pure (.const64 0xffff#64) [],  -- %61
      .pure .and64 [1, 0],  -- %62
      .pure (.shl32Imm 16) [3],  -- %63
      .pure (.shl64Imm 2) [1],  -- %64
      .pure .add64 [61, 0],  -- %65
      .load .W32 false false 0,  -- %66
      .pure (.const32 0x1#32) [],  -- %67
      .pure .sub32 [1, 0],  -- %68
      .pure (.shl64Imm 2) [6],  -- %69
      .pure .add64 [66, 0],  -- %70
      .store .W32 0 2,  -- effect
      .pure .sext32to64 [2],  -- %71
      .pure (.shl64Imm 2) [0],  -- %72
      .pure .add64 [68, 0],  -- %73
      .pure .trunc64to32 [17],  -- %74
      .store .W32 1 0,  -- effect
      .pure (.const64 0x3#64) [],  -- %75
      .pure .sub64 [64, 0],  -- %76
      .pure .add64 [75, 0],  -- %77
      .load .B8 false false 0,  -- %78
      .pure (.extr32 24) [0, 15],  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure .trunc64to32 [75],  -- %81
      .pure .or32 [1, 0],  -- %82
      .pure .zext32to64 [3],  -- %83
      .pure (.const64 0xffff#64) [],  -- %84
      .pure .and64 [1, 0],  -- %85
      .pure (.shl64Imm 2) [0],  -- %86
      .pure .add64 [83, 0],  -- %87
      .load .W32 false false 0,  -- %88
      .pure (.const32 0x1#32) [],  -- %89
      .pure .sub32 [1, 0],  -- %90
      .pure (.shl64Imm 2) [5],  -- %91
      .pure .add64 [88, 0],  -- %92
      .store .W32 0 2,  -- effect
      .pure .sext32to64 [2],  -- %93
      .pure (.shl64Imm 2) [0],  -- %94
      .pure .add64 [90, 0],  -- %95
      .pure .trunc64to32 [19],  -- %96
      .store .W32 1 0,  -- effect
      .pure (.const64 0x4#64) [],  -- %97
      .pure .sub64 [86, 0],  -- %98
      .pure (.const32 0x4#32) [],  -- %99
      .pure .sub32 [17, 0],  -- %100
      .pure .zext32to64 [21],  -- %101
      .pure .zext32to64 [1],  -- %102
      .pure .zext32to64 [23],  -- %103
      .pure .zext32to64 [21]  -- %104
    ],
    term := .condBr (.flags .HI 86) 12 [6, 103, 3, 101, 100, 2, 98, 97, 96, 95] 13 [93, 103, 6, 1, 101, 100, 0, 98, 97, 96, 95] }

-- Block 13 (%0=x8, %1=x24, %2=x11, %3=x12, %4=x22, %5=x25, %6=x10, %7=x26, %8=slot4, %9=x23, %10=slot0)
@[expose] def mainSort_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %11
      .pure .sub64 [11, 0],  -- %12
      .pure .subFlags64 [12, 1]  -- %13
    ],
    term := .condBr (.flags .CC 0) 16 [8, 6, 9, 5, 12, 4, 3] 14 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 14 (%0=x24, %1=x11, %2=x12, %3=x22, %4=x25, %5=x10, %6=x26, %7=slot4, %8=x23, %9=slot0)
@[expose] def mainSort_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11]  -- %13
    ],
    term := .jump 15 [2, 12, 11, 10, 0, 9, 8, 7, 6, 13, 5, 4] }

-- Block 15 (%0=x8, %1=x11, %2=x12, %3=x22, %4=x9, %5=x25, %6=x10, %7=x26, %8=slot4, %9=x24, %10=x23, %11=slot0)
@[expose] def mainSort_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [11, 10],  -- %12
      .load .B8 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure (.shl32Imm 16) [0],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .sub64 [16, 0],  -- %17
      .pure (.extr32 24) [4, 2],  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure (.const64 0xffff#64) [],  -- %20
      .pure .and64 [1, 0],  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [19, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure (.shl64Imm 2) [5],  -- %27
      .pure .add64 [24, 0],  -- %28
      .store .W32 0 2,  -- effect
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 25],  -- %30
      .pure .sext32to64 [4],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [27, 0],  -- %33
      .pure .trunc64to32 [27],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %35
      .pure .sub64 [31, 0],  -- %36
      .pure .trunc64to32 [30],  -- %37
      .pure (.const32 0x1#32) [],  -- %38
      .pure .sub32 [1, 0],  -- %39
      .pure .zext32to64 [21],  -- %40
      .pure .zext32to64 [1]  -- %41
    ],
    term := .condBr (.neZero64 11) 15 [24, 40, 1, 38, 5, 36, 0, 34, 33, 32, 31, 30] 16 [36, 34, 38, 33, 32, 31, 30] }

-- Block 16 (%0=x25, %1=x26, %2=x22, %3=slot4, %4=x24, %5=x23, %6=slot0)
@[expose] def mainSort_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const128 0x0#128) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.allocaAddr 0 2308) [],  -- %11
      .storeQ 0 4,  -- effect
      .pure (.allocaAddr 0 2292) [],  -- %12
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 2276) [],  -- %13
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 2260) [],  -- %14
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 2244) [],  -- %15
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 2228) [],  -- %16
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 2212) [],  -- %17
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 2196) [],  -- %18
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 2180) [],  -- %19
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 2164) [],  -- %20
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 2148) [],  -- %21
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 2132) [],  -- %22
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 2116) [],  -- %23
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 2100) [],  -- %24
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 2084) [],  -- %25
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 2068) [],  -- %26
      .storeQ 0 19  -- effect
    ],
    term := .jump 17 [16, 26, 25, 24, 23, 22, 21, 20] }

-- Block 17 (%0=x8, %1=x25, %2=x26, %3=x22, %4=slot4, %5=x24, %6=x23, %7=slot0)
@[expose] def mainSort_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2332) [],  -- %8
      .pure (.shl64Imm 2) [8],  -- %9
      .pure .add64 [1, 0],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const64 0x100#64) [],  -- %14
      .pure .sub64 [1, 0],  -- %15
      .pure .subFlags64 [2, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 17 [3, 15, 14, 13, 12, 11, 10, 9] 18 [15, 14, 13, 12, 11, 10, 9] }

-- Block 18 (%0=x25, %1=x26, %2=x22, %3=slot4, %4=x24, %5=x23, %6=slot0)
@[expose] def mainSort_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x5556#32) [],  -- %7
      .pure (.const32 0x16c#32) [],  -- %8
      .pure (.const32 0xff#32) [],  -- %9
      .pure (.const32 0xffff#32) [],  -- %10
      .pure .and32 [3, 0],  -- %11
      .pure (.const32 0x55550000#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [5],  -- %14
      .pure .zext32to64 [1],  -- %15
      .pure .zext32to64 [6]  -- %16
    ],
    term := .jump 20 [2, 1, 0, 16, 15, 14, 13, 12, 11, 10] }

-- Block 19 (%0=x9, %1=x12, %2=x25, %3=x26, %4=x8, %5=x22, %6=x10, %7=slot4, %8=x24, %9=x23, %10=slot0)
@[expose] def mainSort_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0x3#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure (.const32 0x2#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure .zext32to64 [0]  -- %20
    ],
    term := .condBr (.flags .LS 4) 28 [18, 17, 15, 13, 12, 11, 10] 20 [0, 16, 14, 18, 17, 15, 13, 12, 11, 10] }

-- Block 20 (%0=x9, %1=x8, %2=x10, %3=x25, %4=x26, %5=x22, %6=slot4, %7=x24, %8=x23, %9=slot0)
@[expose] def mainSort_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .smaddl [2, 1, 0],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x2ff#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure (.lsr64Imm 32) [4],  -- %18
      .pure (.lsr64Imm 63) [5],  -- %19
      .pure .add64 [1, 0]  -- %20
    ],
    term := .condBr (.flags .GT 3) 19 [20, 0, 17, 16, 19, 15, 18, 14, 13, 12, 11] 21 [0, 18, 15, 20, 17, 16, 19, 14, 13, 12, 11] }

-- Block 21 (%0=x12, %1=x10, %2=x22, %3=x9, %4=x25, %5=x26, %6=x8, %7=slot4, %8=x24, %9=x23, %10=slot0)
@[expose] def mainSort_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0xff#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .subFlags32 [2, 1],  -- %14
      .pure (.sbfm64 0 31) [14],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure (.csel32 .GT) [1, 0, 6],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure .zext32to64 [5],  -- %24
      .pure .zext32to64 [1]  -- %25
    ],
    term := .jump 24 [10, 23, 1, 25, 0, 22, 21, 20, 19, 24, 18, 17, 16, 15] }

-- Block 22 (%0=x2, %1=x14, %2=x13, %3=x16, %4=x15, %5=x9, %6=x12, %7=x22, %8=x25, %9=x26, %10=x8, %11=x10, %12=slot4, %13=x24, %14=x23, %15=slot0)
@[expose] def mainSort_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 16]  -- %17
    ],
    term := .jump 23 [16, 15, 0, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 23 (%0=x14, %1=x13, %2=x0, %3=x16, %4=x15, %5=x9, %6=x12, %7=x22, %8=x25, %9=x26, %10=x8, %11=x10, %12=slot4, %13=x24, %14=x23, %15=slot0)
@[expose] def mainSort_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.allocaAddr 0 2332) [],  -- %21
      .pure (.shl64Imm 2) [19],  -- %22
      .pure .add64 [1, 0],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .store .W32 1 0,  -- effect
      .pure .sub64 [7, 20],  -- %25
      .pure .subFlags64 [8, 21],  -- %26
      .pure .zext32to64 [6]  -- %27
    ],
    term := .condBr (.flags .EQ 1) 19 [22, 21, 19, 18, 17, 20, 16, 15, 14, 13, 12] 24 [10, 20, 0, 21, 23, 22, 19, 18, 17, 16, 15, 14, 13, 12] }

-- Block 24 (%0=x14, %1=x22, %2=x13, %3=x12, %4=x15, %5=x9, %6=x25, %7=x26, %8=x8, %9=x10, %10=slot4, %11=x24, %12=x23, %13=slot0)
@[expose] def mainSort_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2332) [],  -- %14
      .pure (.shl64Imm 2) [14],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.shl32Imm 8) [0],  -- %18
      .pure (.const32 0x100#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure .sext32to64 [2],  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [21, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure .sext32to64 [4],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [25, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure .sub32 [0, 4],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure .zext32to64 [4],  -- %34
      .pure .zext32to64 [17]  -- %35
    ],
    term := .jump 25 [2, 32, 34, 1, 35, 33, 0, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22] }

-- Block 25 (%0=x18, %1=x12, %2=x22, %3=x17, %4=x14, %5=x13, %6=x16, %7=x15, %8=x9, %9=x25, %10=x26, %11=x8, %12=x10, %13=slot4, %14=x24, %15=x23, %16=slot0)
@[expose] def mainSort_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2332) [],  -- %17
      .pure .trunc64to32 [17],  -- %18
      .pure .sext32to64 [0],  -- %19
      .pure (.shl64Imm 2) [0],  -- %20
      .pure .add64 [3, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure (.shl32Imm 8) [3],  -- %26
      .pure (.const32 0x100#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .sext32to64 [2],  -- %29
      .pure (.shl64Imm 2) [0],  -- %30
      .pure .add64 [28, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure .sext32to64 [4],  -- %33
      .pure (.shl64Imm 2) [0],  -- %34
      .pure .add64 [32, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure .sub32 [0, 4],  -- %37
      .pure .zext32to64 [12],  -- %38
      .pure (.sbfm64 0 31) [0],  -- %39
      .pure .trunc64to32 [36],  -- %40
      .pure .sub32 [3, 0],  -- %41
      .pure .subFlags32 [4, 1],  -- %42
      .pure .zext32to64 [20]  -- %43
    ],
    term := .condBr (.flags .LS 1) 22 [4, 39, 38, 37, 36, 35, 42, 41, 34, 33, 32, 31, 30, 29, 28, 27] 26 [43, 4, 0, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27] }

-- Block 26 (%0=x18, %1=x2, %2=x1, %3=x12, %4=x22, %5=x17, %6=x14, %7=x13, %8=x16, %9=x15, %10=x9, %11=x25, %12=x26, %13=x8, %14=x10, %15=slot4, %16=x24, %17=x23, %18=slot0)
@[expose] def mainSort_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [18],  -- %19
      .pure (.allocaAddr 0 2332) [],  -- %20
      .pure (.shl64Imm 2) [19],  -- %21
      .pure .add64 [1, 0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [4],  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1],  -- %27
      .pure .zext32to64 [1]  -- %28
    ],
    term := .condBr (.flags .GE 1) 25 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 27 [22, 21, 9, 20, 19, 18, 25, 24, 17, 16, 15, 14, 13, 12, 11, 10] }

-- Block 27 (%0=x14, %1=x13, %2=x0, %3=x16, %4=x15, %5=x9, %6=x12, %7=x22, %8=x25, %9=x26, %10=x8, %11=x10, %12=slot4, %13=x24, %14=x23, %15=slot0)
@[expose] def mainSort_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 23 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 28 (%0=x25, %1=x26, %2=x22, %3=slot4, %4=x24, %5=x23, %6=slot0)
@[expose] def mainSort_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x4#64) [],  -- %13
      .pure .sub64 [13, 0],  -- %14
      .pure (.allocaAddr 0 16) [],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4) [],  -- %17
      .store .X64 0 17,  -- effect
      .pure .zext32to64 [5]  -- %18
    ],
    term := .jump 30 [9, 16, 0, 15, 14, 13, 12, 4] }

-- Block 29 (%0=x27, %1=x22, %2=x19, %3=slot4, %4=x24, %5=x23, %6=slot0, %7=slot1)
@[expose] def mainSort_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure (.const64 0x100#64) [],  -- %10
      .pure .sub64 [1, 0],  -- %11
      .pure .subFlags64 [2, 1]  -- %12
    ],
    term := .condBr (.flags .EQ 0) 69 [10] 30 [3, 11, 10, 9, 8, 7, 6, 5] }

-- Block 30 (%0=x27, %1=x22, %2=x19, %3=slot4, %4=x24, %5=x23, %6=slot0, %7=slot1)
@[expose] def mainSort_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 2332) [],  -- %8
      .pure (.shl64Imm 2) [8],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.shl32Imm 8) [0],  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure (.sbfm64 0 31) [0],  -- %14
      .pure .sext32to64 [2],  -- %15
      .pure (.shl64Imm 2) [0],  -- %16
      .pure .add64 [15, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [1, 0],  -- %20
      .pure .zext32to64 [9]  -- %21
    ],
    term := .jump 33 [0, 1, 4, 20, 21, 19, 18, 17, 16, 7, 15, 14] }

-- Block 31 (%0=x20, %1=x26, %2=x27, %3=x28, %4=x22, %5=slot2, %6=slot3, %7=x24, %8=x19, %9=slot4, %10=x23, %11=slot0, %12=slot1)
@[expose] def mainSort_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x200000#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .store .W32 14 0  -- effect
    ],
    term := .jump 32 [13, 14, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 32 (%0=x27, %1=x26, %2=x28, %3=x22, %4=slot2, %5=slot3, %6=x24, %7=x19, %8=slot4, %9=x23, %10=slot0, %11=slot1)
@[expose] def mainSort_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const64 0x4#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .pure (.const64 0x100#64) [],  -- %16
      .pure .sub64 [3, 0],  -- %17
      .pure .subFlags64 [4, 1]  -- %18
    ],
    term := .condBr (.flags .EQ 0) 40 [16, 15, 14, 13, 12, 8, 11, 7, 9, 10] 33 [16, 5, 3, 15, 14, 11, 10, 12, 9, 13, 8, 7] }

-- Block 33 (%0=x28, %1=x27, %2=x26, %3=x22, %4=slot2, %5=x19, %6=slot4, %7=x24, %8=x23, %9=slot3, %10=slot0, %11=slot1)
@[expose] def mainSort_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [11, 10],  -- %12
      .pure .subFlags64 [12, 11]  -- %13
    ],
    term := .condBr (.flags .EQ 0) 32 [12, 11, 13, 10, 9, 4, 6, 8, 7, 5, 3, 2] 34 [11, 12, 13, 8, 7, 6, 5, 10, 9, 4, 3, 2] }

-- Block 34 (%0=x26, %1=x27, %2=x28, %3=x19, %4=slot4, %5=x24, %6=x23, %7=x22, %8=slot2, %9=slot3, %10=slot0, %11=slot1)
@[expose] def mainSort_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 11,  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure .zext32to64 [1],  -- %14
      .pure .zext32to64 [2]  -- %15
    ],
    term := .condBr (.bitOne64 2 21) 31 [1, 15, 14, 13, 8, 7, 6, 10, 12, 11, 9, 5, 4] 35 [15, 0, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 35 (%0=x26, %1=x20, %2=x27, %3=x28, %4=x19, %5=slot4, %6=x24, %7=x23, %8=x22, %9=slot2, %10=slot3, %11=slot0, %12=slot1)
@[expose] def mainSort_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0xffdfffff#32) [],  -- %16
      .pure .and32 [1, 0],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .pure .zext32to64 [5],  -- %23
      .pure .zext32to64 [4]  -- %24
    ],
    term := .condBr (.flags .LE 2) 31 [23, 24, 22, 21, 16, 15, 14, 18, 20, 19, 17, 13, 12] 36 [1, 23, 21, 22, 20, 19, 18, 17, 0, 24, 16, 15, 14, 13, 12] }

-- Block 36 (%0=x8, %1=x20, %2=x28, %3=x27, %4=x19, %5=slot4, %6=x24, %7=x23, %8=x21, %9=x26, %10=x22, %11=slot2, %12=slot3, %13=slot0, %14=slot1)
@[expose] def mainSort_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const32 0x4#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1]  -- %19
    ],
    term := .condBr (.flags .GE 0) 39 [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] 37 [15, 14, 13, 12, 18, 11, 10, 16, 17, 9, 8, 7, 6, 5] }

-- Block 37 (%0=x19, %1=slot4, %2=x24, %3=x23, %4=x20, %5=x21, %6=x26, %7=x27, %8=x28, %9=x22, %10=slot2, %11=slot3, %12=slot0, %13=slot1)
@[expose] def mainSort_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.allocaAddr 0 4) [],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.allocaAddr 0 16) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 19],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 20],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [21],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [23],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 30],  -- %32
      .pure .zext32to64 [12],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [4],  -- %35
      .call 1 [17, 13, 11, 2, 1, 0, 3] 0,  -- call (void)
      .load .W32 false false 34,  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure .zext32to64 [21]  -- %38
    ],
    term := .condBr (.bitOne64 1 31) 70 [] 38 [0, 34, 32, 33, 31, 30, 29, 28, 27, 36, 37, 35, 26, 25] }

-- Block 38 (%0=x25, %1=x20, %2=x26, %3=x21, %4=x27, %5=x28, %6=x22, %7=slot2, %8=slot3, %9=x24, %10=slot4, %11=x23, %12=slot0, %13=slot1)
@[expose] def mainSort_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .load .W32 false false 14,  -- %17
      .pure .trunc64to32 [14],  -- %18
      .pure .add32 [2, 0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .zext32to64 [4],  -- %22
      .pure .zext32to64 [1]  -- %23
    ],
    term := .jump 31 [1, 21, 19, 18, 17, 16, 15, 14, 0, 13, 12, 11, 10] }

-- Block 39 (%0=x8, %1=x20, %2=x28, %3=x27, %4=x19, %5=slot4, %6=x24, %7=x23, %8=x21, %9=x26, %10=x22, %11=slot2, %12=slot3, %13=slot0, %14=slot1)
@[expose] def mainSort_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure (.symAddr 6 0) [],  -- %18
      .pure (.symAddr 5 0) [],  -- %19
      .load .X64 false true 0,  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [23],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure .zext32to64 [6],  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [2],  -- %32
      .pure .zext32to64 [15],  -- %33
      .undef64,  -- %34
      .undef64,  -- %35
      .call 2 [15, 17, 5, 4, 3, 2, 1, 0] 0  -- call (void)
    ],
    term := .jump 37 [31, 30, 29, 28, 34, 27, 26, 32, 33, 25, 24, 23, 22, 21] }

-- Block 40 (%0=x28, %1=x22, %2=slot2, %3=slot3, %4=x24, %5=slot0, %6=x19, %7=slot1, %8=x23, %9=slot4)
@[expose] def mainSort_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [9],  -- %10
      .pure (.allocaAddr 0 16) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.allocaAddr 0 2068) [],  -- %13
      .pure .add64 [0, 3],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .zext32to64 [4]  -- %17
    ],
    term := .condBr (.eqZero32 2) 42 [16, 15, 7, 14, 1, 13, 12, 11, 10, 9, 8] 41 [16, 15, 7, 14, 0, 13, 12, 11, 10, 9, 8] }

-- Block 41 (%0=x22, %1=slot2, %2=x20, %3=slot3, %4=x26, %5=x24, %6=slot0, %7=x19, %8=slot1, %9=x23, %10=slot4)
@[expose] def mainSort_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x3ee#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 42 [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 42 (%0=x22, %1=slot2, %2=x20, %3=slot3, %4=x26, %5=x24, %6=slot0, %7=x19, %8=slot1, %9=x23, %10=slot4)
@[expose] def mainSort_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.allocaAddr 0 4) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.shl64Imm 2) [12],  -- %15
      .pure .add64 [3, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [1, 0]  -- %19
    ],
    term := .jump 43 [3, 0, 16, 19, 17, 5, 15, 14, 13, 18, 12, 11, 10, 9] }

-- Block 43 (%0=x8, %1=x9, %2=slot3, %3=x22, %4=x20, %5=x25, %6=x26, %7=x24, %8=slot0, %9=x27, %10=x19, %11=slot1, %12=x23, %13=slot4)
@[expose] def mainSort_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .X64 false true 0,  -- %16
      .pure .trunc64to32 [0],  -- %17
      .pure (.lsr64Imm 32) [1],  -- %18
      .pure .trunc64to32 [0],  -- %19
      .pure (.const64 0x400#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .pure (.const32 0xffdfffff#32) [],  -- %22
      .pure .and32 [5, 0],  -- %23
      .pure (.allocaAddr 0 1044) [],  -- %24
      .pure .add64 [0, 23],  -- %25
      .store .W32 0 2,  -- effect
      .pure (.const32 0xffdfffff#32) [],  -- %26
      .pure .and32 [7, 0],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure (.allocaAddr 0 20) [],  -- %30
      .pure .add64 [0, 29],  -- %31
      .store .W32 0 2,  -- effect
      .pure (.const64 0x4#64) [],  -- %32
      .pure .add64 [31, 0],  -- %33
      .pure (.const64 0x400#64) [],  -- %34
      .pure .sub64 [1, 0],  -- %35
      .pure .subFlags64 [2, 1]  -- %36
    ],
    term := .condBr (.flags .NE 0) 43 [15, 3, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23] 44 [34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23] }

-- Block 44 (%0=slot3, %1=x22, %2=x20, %3=x25, %4=x26, %5=x24, %6=slot0, %7=x27, %8=x19, %9=slot1, %10=x23, %11=slot4)
@[expose] def mainSort_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [11],  -- %12
      .pure .add64 [11, 0],  -- %13
      .load .W32 true true 0,  -- %14
      .pure (.allocaAddr 0 1044) [],  -- %15
      .pure (.shl64Imm 2) [13],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.const64 0xffffffffffdfffff#64) [],  -- %19
      .pure .and64 [5, 0],  -- %20
      .pure .trunc64to32 [0],  -- %21
      .pure .sub32 [0, 3],  -- %22
      .pure .subFlags32 [1, 4],  -- %23
      .pure .zext32to64 [5],  -- %24
      .pure .zext32to64 [6]  -- %25
    ],
    term := .condBr (.flags .LT 2) 48 [22, 5, 21, 20, 1, 23, 25, 24, 19, 18, 17, 16, 15, 14] 45 [25, 24, 23, 0, 22, 21, 20, 19, 18, 17, 16, 15, 14] }

-- Block 45 (%0=slot3, %1=x22, %2=x20, %3=x8, %4=x25, %5=x26, %6=x24, %7=slot0, %8=x27, %9=x19, %10=slot1, %11=x23, %12=slot4)
@[expose] def mainSort_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x100#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .sext32to64 [0],  -- %16
      .pure (.shl64Imm 2) [0],  -- %17
      .pure .add64 [16, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const32 0xffdfffff#32) [],  -- %20
      .pure .and32 [1, 0],  -- %21
      .pure (.allocaAddr 0 20) [],  -- %22
      .pure (.shl64Imm 2) [20],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .sub32 [5, 0],  -- %27
      .pure .sub32 [0, 2],  -- %28
      .pure .subFlags32 [1, 3],  -- %29
      .pure .zext32to64 [4],  -- %30
      .pure .zext32to64 [15],  -- %31
      .pure .zext32to64 [4],  -- %32
      .pure .zext32to64 [7],  -- %33
      .pure .zext32to64 [18]  -- %34
    ],
    term := .condBr (.flags .LE 5) 53 [31, 4, 33, 32, 27, 26, 34, 3, 25, 24, 23, 29, 22, 28] 46 [30, 2, 29, 28, 1, 32, 31, 33, 27, 26, 34, 0, 25, 24, 23, 22] }

-- Block 46 (%0=x25, %1=x10, %2=x26, %3=x24, %4=x9, %5=x20, %6=x8, %7=x22, %8=slot0, %9=x27, %10=slot3, %11=x21, %12=x19, %13=slot1, %14=x23, %15=slot4)
@[expose] def mainSort_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %16
      .pure .sext32to64 [0],  -- %17
      .pure (.shl64Imm 2) [0],  -- %18
      .pure .add64 [18, 0]  -- %19
    ],
    term := .jump 51 [0, 17, 16, 18, 15, 14, 19, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 47 (%0=x9, %1=x8, %2=slot3, %3=x22, %4=x20, %5=x25, %6=x26, %7=x24, %8=slot0, %9=x27, %10=x19, %11=slot1, %12=x23, %13=slot4)
@[expose] def mainSort_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sext32to64 [0],  -- %17
      .pure .sub64 [2, 0],  -- %18
      .pure .subFlags64 [3, 1]  -- %19
    ],
    term := .condBr (.flags .GE 0) 45 [17, 16, 15, 18, 14, 13, 12, 11, 10, 9, 8, 7, 6] 48 [14, 4, 13, 12, 18, 15, 17, 16, 11, 10, 9, 8, 7, 6] }

-- Block 48 (%0=x25, %1=x9, %2=x26, %3=x24, %4=x8, %5=x20, %6=slot3, %7=x22, %8=slot0, %9=x27, %10=x19, %11=slot1, %12=x23, %13=slot4)
@[expose] def mainSort_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure (.asr32Imm 31) [1],  -- %20
      .pure .and32 [1, 0],  -- %21
      .pure .add32 [0, 3],  -- %22
      .pure .sext32to64 [0],  -- %23
      .pure .add64 [20, 0],  -- %24
      .load .B8 false false 0,  -- %25
      .pure (.allocaAddr 0 2068) [],  -- %26
      .pure .zext32to64 [1],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure .zext32to64 [4],  -- %30
      .pure .zext32to64 [8]  -- %31
    ],
    term := .condBr (.neZero32 2) 47 [30, 27, 25, 24, 26, 31, 29, 28, 23, 22, 21, 20, 19, 18] 49 [1, 26, 31, 0, 30, 25, 24, 29, 28, 23, 22, 21, 20, 19, 18] }

-- Block 49 (%0=x11, %1=x20, %2=x25, %3=x10, %4=x9, %5=slot3, %6=x22, %7=x26, %8=x24, %9=slot0, %10=x27, %11=x19, %12=slot1, %13=x23, %14=slot4)
@[expose] def mainSort_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1044) [],  -- %15
      .pure (.shl64Imm 2) [15],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .W32 true true 0,  -- %18
      .pure .trunc64to32 [0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure (.allocaAddr 0 1044) [],  -- %22
      .pure (.shl64Imm 2) [22],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .W32 0 3,  -- effect
      .pure (.allocaAddr 0 1044) [],  -- %25
      .pure (.shl64Imm 2) [24],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.shl64Imm 2) [10],  -- %29
      .pure .add64 [27, 0],  -- %30
      .pure .trunc64to32 [27],  -- %31
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3]  -- %32
    ],
    term := .jump 47 [28, 0, 27, 26, 31, 30, 25, 24, 23, 22, 21, 20, 19, 18] }

-- Block 50 (%0=x10, %1=x9, %2=x8, %3=x11, %4=x26, %5=x24, %6=x22, %7=x20, %8=x25, %9=slot0, %10=x27, %11=slot3, %12=x21, %13=x19, %14=slot1, %15=x23, %16=slot4)
@[expose] def mainSort_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .pure .zext32to64 [3]  -- %23
    ],
    term := .condBr (.flags .LE 1) 53 [21, 22, 17, 16, 14, 13, 12, 11, 10, 9, 8, 19, 7, 18] 51 [20, 19, 18, 0, 22, 16, 15, 21, 17, 14, 13, 12, 11, 10, 9, 8, 7] }

-- Block 51 (%0=x11, %1=x26, %2=x24, %3=x10, %4=x9, %5=x20, %6=x25, %7=x8, %8=x22, %9=slot0, %10=x27, %11=slot3, %12=x21, %13=x19, %14=slot1, %15=x23, %16=slot4)
@[expose] def mainSort_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .W32 false false 18,  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure (.asr32Imm 31) [1],  -- %23
      .pure .and32 [1, 0],  -- %24
      .pure .add32 [0, 3],  -- %25
      .pure .sext32to64 [0],  -- %26
      .pure .add64 [24, 0],  -- %27
      .load .B8 false false 0,  -- %28
      .pure (.allocaAddr 0 2068) [],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure .zext32to64 [4],  -- %33
      .pure .zext32to64 [8]  -- %34
    ],
    term := .condBr (.neZero32 2) 50 [31, 30, 27, 16, 33, 32, 26, 29, 28, 25, 24, 23, 22, 21, 20, 19, 18] 52 [1, 29, 28, 0, 31, 27, 16, 33, 32, 26, 25, 24, 23, 22, 21, 20, 19, 18] }

-- Block 52 (%0=x13, %1=x20, %2=x25, %3=x12, %4=x10, %5=x8, %6=x11, %7=x26, %8=x24, %9=x22, %10=slot0, %11=x27, %12=slot3, %13=x21, %14=x19, %15=slot1, %16=x23, %17=slot4)
@[expose] def mainSort_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 20) [],  -- %18
      .pure (.shl64Imm 2) [18],  -- %19
      .pure .add64 [1, 0],  -- %20
      .load .W32 true true 0,  -- %21
      .pure .trunc64to32 [0],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure (.allocaAddr 0 20) [],  -- %25
      .pure (.shl64Imm 2) [25],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .W32 0 3,  -- effect
      .pure (.allocaAddr 0 20) [],  -- %28
      .pure (.shl64Imm 2) [27],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.shl64Imm 2) [10],  -- %32
      .pure .add64 [30, 0],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3]  -- %35
    ],
    term := .jump 50 [31, 0, 30, 29, 28, 27, 26, 34, 33, 25, 24, 23, 22, 21, 20, 19, 18] }

-- Block 53 (%0=x8, %1=x9, %2=x22, %3=x20, %4=slot0, %5=x27, %6=slot3, %7=x21, %8=x19, %9=slot1, %10=x23, %11=x26, %12=slot4, %13=x24)
@[expose] def mainSort_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1]  -- %19
    ],
    term := .condBr (.flags .EQ 0) 57 [17, 16, 14, 13, 12, 11, 10, 9, 8, 7, 6, 15] 54 [19, 15, 18, 17, 16, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

-- Block 54 (%0=x8, %1=slot0, %2=x9, %3=x22, %4=x20, %5=x27, %6=slot3, %7=x21, %8=x19, %9=slot1, %10=x23, %11=x26, %12=slot4, %13=x24)
@[expose] def mainSort_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13]  -- %14
    ],
    term := .condBr (.neZero32 0) 56 [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 13] 55 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] }

-- Block 55 (%0=slot0, %1=x9, %2=x22, %3=x20, %4=x27, %5=slot3, %6=x21, %7=x19, %8=slot1, %9=x23, %10=x26, %11=slot4, %12=x24)
@[expose] def mainSort_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 57 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 16] 56 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 16] }

-- Block 56 (%0=x22, %1=x20, %2=x27, %3=slot3, %4=x21, %5=x19, %6=slot1, %7=x23, %8=x26, %9=slot4, %10=x24, %11=slot0)
@[expose] def mainSort_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x3ef#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 57 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 57 (%0=x22, %1=x20, %2=x27, %3=slot3, %4=x21, %5=x19, %6=slot1, %7=x23, %8=x26, %9=slot4, %10=x24, %11=slot0)
@[expose] def mainSort_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [10],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [1, 0]  -- %16
    ],
    term := .jump 58 [3, 0, 14, 15, 13, 16, 12, 11, 10, 9, 8, 7, 6, 5] }

-- Block 58 (%0=x8, %1=x9, %2=x27, %3=x20, %4=slot3, %5=x22, %6=x21, %7=x19, %8=slot1, %9=x23, %10=x26, %11=slot4, %12=x24, %13=slot0)
@[expose] def mainSort_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [13, 12],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0x200000#32) [],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure .add64 [17, 16],  -- %18
      .store .W32 0 1,  -- effect
      .pure (.const64 0x400#64) [],  -- %19
      .pure .add64 [18, 0],  -- %20
      .pure (.const64 0x40000#64) [],  -- %21
      .pure .sub64 [1, 0],  -- %22
      .pure .subFlags64 [2, 1]  -- %23
    ],
    term := .condBr (.flags .NE 0) 58 [23, 3, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 59 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

-- Block 59 (%0=x27, %1=x20, %2=slot3, %3=x22, %4=x21, %5=x19, %6=slot1, %7=x23, %8=x26, %9=slot4, %10=x24, %11=slot0)
@[expose] def mainSort_ir_59 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xff#64) [],  -- %12
      .pure .sub64 [12, 0],  -- %13
      .pure .subFlags64 [13, 1],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure (.allocaAddr 0 2068) [],  -- %16
      .pure .add64 [0, 15],  -- %17
      .store .B8 0 2  -- effect
    ],
    term := .condBr (.flags .EQ 3) 69 [12] 60 [15, 14, 13, 11, 17, 10, 9, 12, 8, 7, 6] }

-- Block 60 (%0=slot3, %1=x22, %2=x21, %3=slot1, %4=x27, %5=x23, %6=x26, %7=x19, %8=slot4, %9=x24, %10=slot0)
@[expose] def mainSort_ir_60 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %11
      .pure .sext32to64 [0],  -- %12
      .pure (.shl64Imm 2) [0],  -- %13
      .pure .add64 [12, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0xfffe#32) [],  -- %16
      .pure (.shl64Imm 2) [16],  -- %17
      .pure .add64 [16, 0],  -- %18
      .load .W32 true true 0,  -- %19
      .pure (.const64 0xffffffffffdfffff#64) [],  -- %20
      .pure .and64 [1, 0],  -- %21
      .pure (.const32 0xffdfffff#32) [],  -- %22
      .pure .and32 [7, 0],  -- %23
      .pure .trunc64to32 [2],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure (.const32 0xffffffff#32) [],  -- %26
      .pure .zext32to64 [0],  -- %27
      .pure .zext32to64 [2],  -- %28
      .pure .zext32to64 [12]  -- %29
    ],
    term := .jump 61 [2, 1, 0, 26, 8, 25, 24, 28, 23, 22, 21, 20, 19] }

-- Block 61 (%0=x8, %1=x10, %2=x12, %3=slot1, %4=x11, %5=x27, %6=x23, %7=x22, %8=x26, %9=x19, %10=slot4, %11=x24, %12=slot0)
@[expose] def mainSort_ir_61 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .asr32 [0, 1],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .subFlags32 [2, 1],  -- %20
      .pure .zext32to64 [5],  -- %21
      .pure .zext32to64 [6]  -- %22
    ],
    term := .condBr (.flags .GT 2) 61 [1, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 62 [21, 0, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

-- Block 62 (%0=x10, %1=x8, %2=slot1, %3=x11, %4=x27, %5=x23, %6=x22, %7=x26, %8=x19, %9=slot4, %10=x24, %11=slot0)
@[expose] def mainSort_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure .zext32to64 [1],  -- %16
      .pure .zext32to64 [2]  -- %17
    ],
    term := .condBr (.flags .LT 2) 67 [1, 16, 13, 11, 9, 8, 7, 12, 6, 15] 63 [15, 14, 17, 16, 12, 10, 0, 13, 11, 9, 8, 7, 6] }

-- Block 63 (%0=slot1, %1=x11, %2=x10, %3=x8, %4=x23, %5=x26, %6=x9, %7=x27, %8=x22, %9=x19, %10=slot4, %11=x24, %12=slot0)
@[expose] def mainSort_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [11],  -- %13
      .pure .add64 [13, 0]  -- %14
    ],
    term := .jump 65 [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 14] }

-- Block 64 (%0=x10, %1=x9, %2=x8, %3=x11, %4=x23, %5=x27, %6=x26, %7=x22, %8=x19, %9=slot4, %10=x24, %11=slot0, %12=slot1)
@[expose] def mainSort_ir_64 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.const64 0x1#64) [],  -- %15
      .pure .sub64 [1, 0],  -- %16
      .pure .subFlags64 [2, 1]  -- %17
    ],
    term := .condBr (.flags .LS 0) 67 [16, 15, 12, 10, 9, 8, 7, 13, 6, 5] 65 [14, 17, 15, 13, 11, 16, 12, 10, 9, 8, 7, 6, 5] }

-- Block 65 (%0=x11, %1=x10, %2=x8, %3=x23, %4=x26, %5=x9, %6=x27, %7=x22, %8=x19, %9=slot4, %10=x24, %11=slot0, %12=slot1)
@[expose] def mainSort_ir_65 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [11],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 true true 0,  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .sub64 [15, 0],  -- %17
      .pure .trunc64to32 [0],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .lsr32 [1, 0],  -- %20
      .pure .trunc64to32 [5],  -- %21
      .pure (.const32 0x21#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure (.shl64Imm 1) [9],  -- %25
      .pure .add64 [22, 0],  -- %26
      .store .H16 0 6,  -- effect
      .pure .zext32to64 [6]  -- %27
    ],
    term := .condBr (.flags .GT 3) 64 [10, 22, 25, 27, 24, 21, 23, 20, 19, 18, 17, 16, 15] 66 [12, 23, 24, 0, 10, 22, 25, 27, 21, 20, 19, 18, 17, 16, 15] }

-- Block 66 (%0=x12, %1=x26, %2=x23, %3=x13, %4=x10, %5=x9, %6=x8, %7=x11, %8=x27, %9=x22, %10=x19, %11=slot4, %12=x24, %13=slot0, %14=slot1)
@[expose] def mainSort_ir_66 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .sext32to64 [0],  -- %18
      .pure (.shl64Imm 1) [0],  -- %19
      .pure .add64 [17, 0],  -- %20
      .pure .trunc64to32 [17],  -- %21
      .store .H16 1 0  -- effect
    ],
    term := .jump 64 [17, 16, 15, 14, 19, 13, 20, 12, 11, 10, 9, 8, 7] }

-- Block 67 (%0=x9, %1=x8, %2=x27, %3=x22, %4=x19, %5=slot4, %6=x24, %7=x23, %8=slot0, %9=slot1)
@[expose] def mainSort_ir_67 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .asr32 [1, 0],  -- %12
      .pure (.const32 0x10000#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1]  -- %15
    ],
    term := .condBr (.flags .LT 0) 29 [13, 12, 11, 10, 9, 8, 7, 6] 68 [13, 12, 11, 10, 9, 8, 7, 6] }

-- Block 68 (%0=x27, %1=x22, %2=x19, %3=slot4, %4=x24, %5=x23, %6=slot0, %7=slot1)
@[expose] def mainSort_ir_68 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x3ea#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 29 [9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 69 (%0=x19)
@[expose] def mainSort_ir_69 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %1
      .load .W32 false false 0,  -- %2
      .pure (.const32 0x4#32) [],  -- %3
      .pure .sub32 [1, 0],  -- %4
      .pure .subFlags32 [2, 1]  -- %5
    ],
    term := .condBr (.flags .GE 0) 73 [5] 70 [] }

-- Block 70 (no params)
@[expose] def mainSort_ir_70 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 71 (%0=x22, %1=x26, %2=x24, %3=x23, %4=x25, %5=slot4)
@[expose] def mainSort_ir_71 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %6
      .pure (.symAddr 5 0) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const32 0x21#32) [],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [1],  -- %11
      .pure .zext32to64 [1],  -- %12
      .call 3 [6, 1, 0, 4] 1  -- %13
    ],
    term := .jump 1 [13, 12, 11, 10, 9, 8] }

-- Block 72 (%0=x22, %1=x24, %2=x26, %3=x25, %4=slot4, %5=x23, %6=slot0)
@[expose] def mainSort_ir_72 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 8 0) [],  -- %7
      .pure (.symAddr 5 0) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const32 0x1b#32) [],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [1],  -- %12
      .pure .zext32to64 [1],  -- %13
      .call 3 [6, 1, 0, 4] 1  -- %14
    ],
    term := .jump 9 [14, 13, 12, 11, 10, 9, 8] }

-- Block 73 (%0=x19)
@[expose] def mainSort_ir_73 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %1
      .load .W32 false false 0,  -- %2
      .pure (.symAddr 9 0) [],  -- %3
      .pure (.symAddr 5 0) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .trunc64to32 [6],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure .trunc64to32 [8],  -- %9
      .pure .sub32 [7, 0],  -- %10
      .pure .zext32to64 [8],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .zext32to64 [2],  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .undef64  -- %16
    ],
    term := .tailCall 2 [11, 13, 5, 4, 3, 2, 1, 0] }

@[expose] def mainSortIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [3364],
    blocks := (List.append (List.append (List.append [mainSort_ir_0, mainSort_ir_1, mainSort_ir_2, mainSort_ir_3, mainSort_ir_4, mainSort_ir_5, mainSort_ir_6, mainSort_ir_7, mainSort_ir_8] [mainSort_ir_9, mainSort_ir_10, mainSort_ir_11, mainSort_ir_12, mainSort_ir_13, mainSort_ir_14, mainSort_ir_15, mainSort_ir_16, mainSort_ir_17]) (List.append [mainSort_ir_18, mainSort_ir_19, mainSort_ir_20, mainSort_ir_21, mainSort_ir_22, mainSort_ir_23, mainSort_ir_24, mainSort_ir_25, mainSort_ir_26] [mainSort_ir_27, mainSort_ir_28, mainSort_ir_29, mainSort_ir_30, mainSort_ir_31, mainSort_ir_32, mainSort_ir_33, mainSort_ir_34, mainSort_ir_35, mainSort_ir_36])) (List.append (List.append [mainSort_ir_37, mainSort_ir_38, mainSort_ir_39, mainSort_ir_40, mainSort_ir_41, mainSort_ir_42, mainSort_ir_43, mainSort_ir_44, mainSort_ir_45] [mainSort_ir_46, mainSort_ir_47, mainSort_ir_48, mainSort_ir_49, mainSort_ir_50, mainSort_ir_51, mainSort_ir_52, mainSort_ir_53, mainSort_ir_54]) (List.append [mainSort_ir_55, mainSort_ir_56, mainSort_ir_57, mainSort_ir_58, mainSort_ir_59, mainSort_ir_60, mainSort_ir_61, mainSort_ir_62, mainSort_ir_63] [mainSort_ir_64, mainSort_ir_65, mainSort_ir_66, mainSort_ir_67, mainSort_ir_68, mainSort_ir_69, mainSort_ir_70, mainSort_ir_71, mainSort_ir_72, mainSort_ir_73]))) }

private def mainSortBlockOffs : List Nat := (List.append (List.append (List.append [0, 68, 116, 248, 256, 264, 308, 316, 344] [356, 368, 392, 408, 572, 580, 588, 640, 716]) (List.append [732, 756, 772, 792, 816, 820, 840, 868, 908] [924, 928, 960, 972, 1004, 1012, 1028, 1036, 1044, 1064])) (List.append (List.append [1076, 1124, 1148, 1188, 1208, 1220, 1244, 1284, 1308] [1340, 1348, 1360, 1388, 1412, 1424, 1452, 1476, 1488]) (List.append [1492, 1504, 1516, 1524, 1548, 1564, 1596, 1612, 1620] [1632, 1644, 1668, 1680, 1692, 1708, 1720, 1752, 1784, 1816])))

private def mainSortChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], mainSort_blkBytes_0), ([], mainSort_blkBytes_1), ([], mainSort_blkBytes_2), ([], mainSort_blkBytes_3), ([], mainSort_blkBytes_4), ([], mainSort_blkBytes_5), ([], mainSort_blkBytes_6), ([], mainSort_blkBytes_7), ([], mainSort_blkBytes_8)] [([], mainSort_blkBytes_9), ([], mainSort_blkBytes_10), ([], mainSort_blkBytes_11), ([], mainSort_blkBytes_12), ([], mainSort_blkBytes_13), ([], mainSort_blkBytes_14), ([], mainSort_blkBytes_15), ([], mainSort_blkBytes_16), ([], mainSort_blkBytes_17)]) (List.append [([], mainSort_blkBytes_18), ([], mainSort_blkBytes_19), ([], mainSort_blkBytes_20), ([], mainSort_blkBytes_21), ([], mainSort_blkBytes_22), ([], mainSort_blkBytes_23), ([], mainSort_blkBytes_24), ([], mainSort_blkBytes_25), ([], mainSort_blkBytes_26)] [([], mainSort_blkBytes_27), ([], mainSort_blkBytes_28), ([], mainSort_blkBytes_29), ([], mainSort_blkBytes_30), ([], mainSort_blkBytes_31), ([], mainSort_blkBytes_32), ([], mainSort_blkBytes_33), ([], mainSort_blkBytes_34), ([], mainSort_blkBytes_35), ([], mainSort_blkBytes_36)])) (List.append (List.append [([], mainSort_blkBytes_37), ([], mainSort_blkBytes_38), ([], mainSort_blkBytes_39), ([], mainSort_blkBytes_40), ([], mainSort_blkBytes_41), ([], mainSort_blkBytes_42), ([], mainSort_blkBytes_43), ([], mainSort_blkBytes_44), ([], mainSort_blkBytes_45)] [([], mainSort_blkBytes_46), ([], mainSort_blkBytes_47), ([], mainSort_blkBytes_48), ([], mainSort_blkBytes_49), ([], mainSort_blkBytes_50), ([], mainSort_blkBytes_51), ([], mainSort_blkBytes_52), ([], mainSort_blkBytes_53), ([], mainSort_blkBytes_54)]) (List.append [([], mainSort_blkBytes_55), ([], mainSort_blkBytes_56), ([], mainSort_blkBytes_57), ([], mainSort_blkBytes_58), ([], mainSort_blkBytes_59), ([], mainSort_blkBytes_60), ([], mainSort_blkBytes_61), ([], mainSort_blkBytes_62), ([], mainSort_blkBytes_63)] [([], mainSort_blkBytes_64), ([], mainSort_blkBytes_65), ([], mainSort_blkBytes_66), ([], mainSort_blkBytes_67), ([], mainSort_blkBytes_68), ([], mainSort_blkBytes_69), ([], mainSort_blkBytes_70), ([], mainSort_blkBytes_71), ([], mainSort_blkBytes_72), ([], mainSort_blkBytes_73)])))

private def mainSortTail : List (BitVec 8) := []

private theorem mainSort_meta_ok :
    checkFnCertMeta mainSortAtom mainSortMachCFG mainSortHints mainSortIR mainSortChunks mainSortTail mainSortBlockOffs = true := by
  decide +kernel

private theorem mainSort_blk0_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_0 mainSort_blk_0 = true := by
  decide +kernel
private theorem mainSort_blk0_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 0 mainSort_blk_0 == some mainSort_ir_0) = true := by
  decide +kernel
private theorem mainSort_blk1_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_1 mainSort_blk_1 = true := by
  decide +kernel
private theorem mainSort_blk1_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 1 mainSort_blk_1 == some mainSort_ir_1) = true := by
  decide +kernel
private theorem mainSort_blk2_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_2 mainSort_blk_2 = true := by
  decide +kernel
private theorem mainSort_blk2_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 2 mainSort_blk_2 == some mainSort_ir_2) = true := by
  decide +kernel
private theorem mainSort_blk3_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_3 mainSort_blk_3 = true := by
  decide +kernel
private theorem mainSort_blk3_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 3 mainSort_blk_3 == some mainSort_ir_3) = true := by
  decide +kernel
private theorem mainSort_blk4_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_4 mainSort_blk_4 = true := by
  decide +kernel
private theorem mainSort_blk4_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 4 mainSort_blk_4 == some mainSort_ir_4) = true := by
  decide +kernel
private theorem mainSort_blk5_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_5 mainSort_blk_5 = true := by
  decide +kernel
private theorem mainSort_blk5_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 5 mainSort_blk_5 == some mainSort_ir_5) = true := by
  decide +kernel
private theorem mainSort_blk6_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_6 mainSort_blk_6 = true := by
  decide +kernel
private theorem mainSort_blk6_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 6 mainSort_blk_6 == some mainSort_ir_6) = true := by
  decide +kernel
private theorem mainSort_blk7_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_7 mainSort_blk_7 = true := by
  decide +kernel
private theorem mainSort_blk7_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 7 mainSort_blk_7 == some mainSort_ir_7) = true := by
  decide +kernel
private theorem mainSort_blk8_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_8 mainSort_blk_8 = true := by
  decide +kernel
private theorem mainSort_blk8_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 8 mainSort_blk_8 == some mainSort_ir_8) = true := by
  decide +kernel
private theorem mainSort_blk9_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_9 mainSort_blk_9 = true := by
  decide +kernel
private theorem mainSort_blk9_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 9 mainSort_blk_9 == some mainSort_ir_9) = true := by
  decide +kernel
private theorem mainSort_blk10_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_10 mainSort_blk_10 = true := by
  decide +kernel
private theorem mainSort_blk10_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 10 mainSort_blk_10 == some mainSort_ir_10) = true := by
  decide +kernel
private theorem mainSort_blk11_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_11 mainSort_blk_11 = true := by
  decide +kernel
private theorem mainSort_blk11_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 11 mainSort_blk_11 == some mainSort_ir_11) = true := by
  decide +kernel
private theorem mainSort_blk12_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_12 mainSort_blk_12 = true := by
  decide +kernel
private theorem mainSort_blk12_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 12 mainSort_blk_12 == some mainSort_ir_12) = true := by
  decide +kernel
private theorem mainSort_blk13_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_13 mainSort_blk_13 = true := by
  decide +kernel
private theorem mainSort_blk13_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 13 mainSort_blk_13 == some mainSort_ir_13) = true := by
  decide +kernel
private theorem mainSort_blk14_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_14 mainSort_blk_14 = true := by
  decide +kernel
private theorem mainSort_blk14_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 14 mainSort_blk_14 == some mainSort_ir_14) = true := by
  decide +kernel
private theorem mainSort_blk15_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_15 mainSort_blk_15 = true := by
  decide +kernel
private theorem mainSort_blk15_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 15 mainSort_blk_15 == some mainSort_ir_15) = true := by
  decide +kernel
private theorem mainSort_blk16_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_16 mainSort_blk_16 = true := by
  decide +kernel
private theorem mainSort_blk16_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 16 mainSort_blk_16 == some mainSort_ir_16) = true := by
  decide +kernel
private theorem mainSort_blk17_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_17 mainSort_blk_17 = true := by
  decide +kernel
private theorem mainSort_blk17_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 17 mainSort_blk_17 == some mainSort_ir_17) = true := by
  decide +kernel
private theorem mainSort_blk18_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_18 mainSort_blk_18 = true := by
  decide +kernel
private theorem mainSort_blk18_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 18 mainSort_blk_18 == some mainSort_ir_18) = true := by
  decide +kernel
private theorem mainSort_blk19_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_19 mainSort_blk_19 = true := by
  decide +kernel
private theorem mainSort_blk19_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 19 mainSort_blk_19 == some mainSort_ir_19) = true := by
  decide +kernel
private theorem mainSort_blk20_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_20 mainSort_blk_20 = true := by
  decide +kernel
private theorem mainSort_blk20_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 20 mainSort_blk_20 == some mainSort_ir_20) = true := by
  decide +kernel
private theorem mainSort_blk21_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_21 mainSort_blk_21 = true := by
  decide +kernel
private theorem mainSort_blk21_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 21 mainSort_blk_21 == some mainSort_ir_21) = true := by
  decide +kernel
private theorem mainSort_blk22_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_22 mainSort_blk_22 = true := by
  decide +kernel
private theorem mainSort_blk22_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 22 mainSort_blk_22 == some mainSort_ir_22) = true := by
  decide +kernel
private theorem mainSort_blk23_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_23 mainSort_blk_23 = true := by
  decide +kernel
private theorem mainSort_blk23_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 23 mainSort_blk_23 == some mainSort_ir_23) = true := by
  decide +kernel
private theorem mainSort_blk24_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_24 mainSort_blk_24 = true := by
  decide +kernel
private theorem mainSort_blk24_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 24 mainSort_blk_24 == some mainSort_ir_24) = true := by
  decide +kernel
private theorem mainSort_blk25_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_25 mainSort_blk_25 = true := by
  decide +kernel
private theorem mainSort_blk25_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 25 mainSort_blk_25 == some mainSort_ir_25) = true := by
  decide +kernel
private theorem mainSort_blk26_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_26 mainSort_blk_26 = true := by
  decide +kernel
private theorem mainSort_blk26_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 26 mainSort_blk_26 == some mainSort_ir_26) = true := by
  decide +kernel
private theorem mainSort_blk27_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_27 mainSort_blk_27 = true := by
  decide +kernel
private theorem mainSort_blk27_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 27 mainSort_blk_27 == some mainSort_ir_27) = true := by
  decide +kernel
private theorem mainSort_blk28_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_28 mainSort_blk_28 = true := by
  decide +kernel
private theorem mainSort_blk28_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 28 mainSort_blk_28 == some mainSort_ir_28) = true := by
  decide +kernel
private theorem mainSort_blk29_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_29 mainSort_blk_29 = true := by
  decide +kernel
private theorem mainSort_blk29_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 29 mainSort_blk_29 == some mainSort_ir_29) = true := by
  decide +kernel
private theorem mainSort_blk30_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_30 mainSort_blk_30 = true := by
  decide +kernel
private theorem mainSort_blk30_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 30 mainSort_blk_30 == some mainSort_ir_30) = true := by
  decide +kernel
private theorem mainSort_blk31_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_31 mainSort_blk_31 = true := by
  decide +kernel
private theorem mainSort_blk31_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 31 mainSort_blk_31 == some mainSort_ir_31) = true := by
  decide +kernel
private theorem mainSort_blk32_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_32 mainSort_blk_32 = true := by
  decide +kernel
private theorem mainSort_blk32_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 32 mainSort_blk_32 == some mainSort_ir_32) = true := by
  decide +kernel
private theorem mainSort_blk33_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_33 mainSort_blk_33 = true := by
  decide +kernel
private theorem mainSort_blk33_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 33 mainSort_blk_33 == some mainSort_ir_33) = true := by
  decide +kernel
private theorem mainSort_blk34_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_34 mainSort_blk_34 = true := by
  decide +kernel
private theorem mainSort_blk34_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 34 mainSort_blk_34 == some mainSort_ir_34) = true := by
  decide +kernel
private theorem mainSort_blk35_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_35 mainSort_blk_35 = true := by
  decide +kernel
private theorem mainSort_blk35_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 35 mainSort_blk_35 == some mainSort_ir_35) = true := by
  decide +kernel
private theorem mainSort_blk36_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_36 mainSort_blk_36 = true := by
  decide +kernel
private theorem mainSort_blk36_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 36 mainSort_blk_36 == some mainSort_ir_36) = true := by
  decide +kernel
private theorem mainSort_blk37_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_37 mainSort_blk_37 = true := by
  decide +kernel
private theorem mainSort_blk37_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 37 mainSort_blk_37 == some mainSort_ir_37) = true := by
  decide +kernel
private theorem mainSort_blk38_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_38 mainSort_blk_38 = true := by
  decide +kernel
private theorem mainSort_blk38_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 38 mainSort_blk_38 == some mainSort_ir_38) = true := by
  decide +kernel
private theorem mainSort_blk39_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_39 mainSort_blk_39 = true := by
  decide +kernel
private theorem mainSort_blk39_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 39 mainSort_blk_39 == some mainSort_ir_39) = true := by
  decide +kernel
private theorem mainSort_blk40_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_40 mainSort_blk_40 = true := by
  decide +kernel
private theorem mainSort_blk40_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 40 mainSort_blk_40 == some mainSort_ir_40) = true := by
  decide +kernel
private theorem mainSort_blk41_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_41 mainSort_blk_41 = true := by
  decide +kernel
private theorem mainSort_blk41_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 41 mainSort_blk_41 == some mainSort_ir_41) = true := by
  decide +kernel
private theorem mainSort_blk42_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_42 mainSort_blk_42 = true := by
  decide +kernel
private theorem mainSort_blk42_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 42 mainSort_blk_42 == some mainSort_ir_42) = true := by
  decide +kernel
private theorem mainSort_blk43_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_43 mainSort_blk_43 = true := by
  decide +kernel
private theorem mainSort_blk43_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 43 mainSort_blk_43 == some mainSort_ir_43) = true := by
  decide +kernel
private theorem mainSort_blk44_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_44 mainSort_blk_44 = true := by
  decide +kernel
private theorem mainSort_blk44_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 44 mainSort_blk_44 == some mainSort_ir_44) = true := by
  decide +kernel
private theorem mainSort_blk45_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_45 mainSort_blk_45 = true := by
  decide +kernel
private theorem mainSort_blk45_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 45 mainSort_blk_45 == some mainSort_ir_45) = true := by
  decide +kernel
private theorem mainSort_blk46_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_46 mainSort_blk_46 = true := by
  decide +kernel
private theorem mainSort_blk46_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 46 mainSort_blk_46 == some mainSort_ir_46) = true := by
  decide +kernel
private theorem mainSort_blk47_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_47 mainSort_blk_47 = true := by
  decide +kernel
private theorem mainSort_blk47_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 47 mainSort_blk_47 == some mainSort_ir_47) = true := by
  decide +kernel
private theorem mainSort_blk48_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_48 mainSort_blk_48 = true := by
  decide +kernel
private theorem mainSort_blk48_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 48 mainSort_blk_48 == some mainSort_ir_48) = true := by
  decide +kernel
private theorem mainSort_blk49_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_49 mainSort_blk_49 = true := by
  decide +kernel
private theorem mainSort_blk49_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 49 mainSort_blk_49 == some mainSort_ir_49) = true := by
  decide +kernel
private theorem mainSort_blk50_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_50 mainSort_blk_50 = true := by
  decide +kernel
private theorem mainSort_blk50_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 50 mainSort_blk_50 == some mainSort_ir_50) = true := by
  decide +kernel
private theorem mainSort_blk51_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_51 mainSort_blk_51 = true := by
  decide +kernel
private theorem mainSort_blk51_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 51 mainSort_blk_51 == some mainSort_ir_51) = true := by
  decide +kernel
private theorem mainSort_blk52_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_52 mainSort_blk_52 = true := by
  decide +kernel
private theorem mainSort_blk52_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 52 mainSort_blk_52 == some mainSort_ir_52) = true := by
  decide +kernel
private theorem mainSort_blk53_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_53 mainSort_blk_53 = true := by
  decide +kernel
private theorem mainSort_blk53_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 53 mainSort_blk_53 == some mainSort_ir_53) = true := by
  decide +kernel
private theorem mainSort_blk54_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_54 mainSort_blk_54 = true := by
  decide +kernel
private theorem mainSort_blk54_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 54 mainSort_blk_54 == some mainSort_ir_54) = true := by
  decide +kernel
private theorem mainSort_blk55_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_55 mainSort_blk_55 = true := by
  decide +kernel
private theorem mainSort_blk55_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 55 mainSort_blk_55 == some mainSort_ir_55) = true := by
  decide +kernel
private theorem mainSort_blk56_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_56 mainSort_blk_56 = true := by
  decide +kernel
private theorem mainSort_blk56_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 56 mainSort_blk_56 == some mainSort_ir_56) = true := by
  decide +kernel
private theorem mainSort_blk57_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_57 mainSort_blk_57 = true := by
  decide +kernel
private theorem mainSort_blk57_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 57 mainSort_blk_57 == some mainSort_ir_57) = true := by
  decide +kernel
private theorem mainSort_blk58_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_58 mainSort_blk_58 = true := by
  decide +kernel
private theorem mainSort_blk58_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 58 mainSort_blk_58 == some mainSort_ir_58) = true := by
  decide +kernel
private theorem mainSort_blk59_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_59 mainSort_blk_59 = true := by
  decide +kernel
private theorem mainSort_blk59_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 59 mainSort_blk_59 == some mainSort_ir_59) = true := by
  decide +kernel
private theorem mainSort_blk60_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_60 mainSort_blk_60 = true := by
  decide +kernel
private theorem mainSort_blk60_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 60 mainSort_blk_60 == some mainSort_ir_60) = true := by
  decide +kernel
private theorem mainSort_blk61_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_61 mainSort_blk_61 = true := by
  decide +kernel
private theorem mainSort_blk61_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 61 mainSort_blk_61 == some mainSort_ir_61) = true := by
  decide +kernel
private theorem mainSort_blk62_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_62 mainSort_blk_62 = true := by
  decide +kernel
private theorem mainSort_blk62_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 62 mainSort_blk_62 == some mainSort_ir_62) = true := by
  decide +kernel
private theorem mainSort_blk63_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_63 mainSort_blk_63 = true := by
  decide +kernel
private theorem mainSort_blk63_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 63 mainSort_blk_63 == some mainSort_ir_63) = true := by
  decide +kernel
private theorem mainSort_blk64_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_64 mainSort_blk_64 = true := by
  decide +kernel
private theorem mainSort_blk64_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 64 mainSort_blk_64 == some mainSort_ir_64) = true := by
  decide +kernel
private theorem mainSort_blk65_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_65 mainSort_blk_65 = true := by
  decide +kernel
private theorem mainSort_blk65_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 65 mainSort_blk_65 == some mainSort_ir_65) = true := by
  decide +kernel
private theorem mainSort_blk66_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_66 mainSort_blk_66 = true := by
  decide +kernel
private theorem mainSort_blk66_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 66 mainSort_blk_66 == some mainSort_ir_66) = true := by
  decide +kernel
private theorem mainSort_blk67_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_67 mainSort_blk_67 = true := by
  decide +kernel
private theorem mainSort_blk67_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 67 mainSort_blk_67 == some mainSort_ir_67) = true := by
  decide +kernel
private theorem mainSort_blk68_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_68 mainSort_blk_68 = true := by
  decide +kernel
private theorem mainSort_blk68_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 68 mainSort_blk_68 == some mainSort_ir_68) = true := by
  decide +kernel
private theorem mainSort_blk69_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_69 mainSort_blk_69 = true := by
  decide +kernel
private theorem mainSort_blk69_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 69 mainSort_blk_69 == some mainSort_ir_69) = true := by
  decide +kernel
private theorem mainSort_blk70_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_70 mainSort_blk_70 = true := by
  decide +kernel
private theorem mainSort_blk70_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 70 mainSort_blk_70 == some mainSort_ir_70) = true := by
  decide +kernel
private theorem mainSort_blk71_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_71 mainSort_blk_71 = true := by
  decide +kernel
private theorem mainSort_blk71_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 71 mainSort_blk_71 == some mainSort_ir_71) = true := by
  decide +kernel
private theorem mainSort_blk72_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_72 mainSort_blk_72 = true := by
  decide +kernel
private theorem mainSort_blk72_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 72 mainSort_blk_72 == some mainSort_ir_72) = true := by
  decide +kernel
private theorem mainSort_blk73_mach :
    checkFnMachBlockBytes mainSortAtom.relocs mainSort_blkBytes_73 mainSort_blk_73 = true := by
  decide +kernel
private theorem mainSort_blk73_lift :
    (liftFnBlockFast mainSortBlockOffs mainSortHints 73 mainSort_blk_73 == some mainSort_ir_73) = true := by
  decide +kernel

theorem mainSort_decompiled :
    checkFnDecompiled mainSortAtom mainSortMachCFG mainSortHints mainSortIR = true :=
  checkFnDecompiled_of_perBlock mainSortChunks mainSortTail mainSortBlockOffs mainSort_meta_ok
    (ListForall2.append (ListForall2.append (ListForall2.append (.cons mainSort_blk0_mach (.cons mainSort_blk1_mach (.cons mainSort_blk2_mach (.cons mainSort_blk3_mach (.cons mainSort_blk4_mach (.cons mainSort_blk5_mach (.cons mainSort_blk6_mach (.cons mainSort_blk7_mach (.cons mainSort_blk8_mach .nil))))))))) (.cons mainSort_blk9_mach (.cons mainSort_blk10_mach (.cons mainSort_blk11_mach (.cons mainSort_blk12_mach (.cons mainSort_blk13_mach (.cons mainSort_blk14_mach (.cons mainSort_blk15_mach (.cons mainSort_blk16_mach (.cons mainSort_blk17_mach .nil)))))))))) (ListForall2.append (.cons mainSort_blk18_mach (.cons mainSort_blk19_mach (.cons mainSort_blk20_mach (.cons mainSort_blk21_mach (.cons mainSort_blk22_mach (.cons mainSort_blk23_mach (.cons mainSort_blk24_mach (.cons mainSort_blk25_mach (.cons mainSort_blk26_mach .nil))))))))) (.cons mainSort_blk27_mach (.cons mainSort_blk28_mach (.cons mainSort_blk29_mach (.cons mainSort_blk30_mach (.cons mainSort_blk31_mach (.cons mainSort_blk32_mach (.cons mainSort_blk33_mach (.cons mainSort_blk34_mach (.cons mainSort_blk35_mach (.cons mainSort_blk36_mach .nil)))))))))))) (ListForall2.append (ListForall2.append (.cons mainSort_blk37_mach (.cons mainSort_blk38_mach (.cons mainSort_blk39_mach (.cons mainSort_blk40_mach (.cons mainSort_blk41_mach (.cons mainSort_blk42_mach (.cons mainSort_blk43_mach (.cons mainSort_blk44_mach (.cons mainSort_blk45_mach .nil))))))))) (.cons mainSort_blk46_mach (.cons mainSort_blk47_mach (.cons mainSort_blk48_mach (.cons mainSort_blk49_mach (.cons mainSort_blk50_mach (.cons mainSort_blk51_mach (.cons mainSort_blk52_mach (.cons mainSort_blk53_mach (.cons mainSort_blk54_mach .nil)))))))))) (ListForall2.append (.cons mainSort_blk55_mach (.cons mainSort_blk56_mach (.cons mainSort_blk57_mach (.cons mainSort_blk58_mach (.cons mainSort_blk59_mach (.cons mainSort_blk60_mach (.cons mainSort_blk61_mach (.cons mainSort_blk62_mach (.cons mainSort_blk63_mach .nil))))))))) (.cons mainSort_blk64_mach (.cons mainSort_blk65_mach (.cons mainSort_blk66_mach (.cons mainSort_blk67_mach (.cons mainSort_blk68_mach (.cons mainSort_blk69_mach (.cons mainSort_blk70_mach (.cons mainSort_blk71_mach (.cons mainSort_blk72_mach (.cons mainSort_blk73_mach .nil)))))))))))))
    (ListForall2.append_zipIdx 37 (ListForall2.append_zipIdx 18 (ListForall2.append_zipIdx 9 (.cons mainSort_blk0_lift (.cons mainSort_blk1_lift (.cons mainSort_blk2_lift (.cons mainSort_blk3_lift (.cons mainSort_blk4_lift (.cons mainSort_blk5_lift (.cons mainSort_blk6_lift (.cons mainSort_blk7_lift (.cons mainSort_blk8_lift .nil))))))))) (.cons mainSort_blk9_lift (.cons mainSort_blk10_lift (.cons mainSort_blk11_lift (.cons mainSort_blk12_lift (.cons mainSort_blk13_lift (.cons mainSort_blk14_lift (.cons mainSort_blk15_lift (.cons mainSort_blk16_lift (.cons mainSort_blk17_lift .nil)))))))))) (ListForall2.append_zipIdx 27 (.cons mainSort_blk18_lift (.cons mainSort_blk19_lift (.cons mainSort_blk20_lift (.cons mainSort_blk21_lift (.cons mainSort_blk22_lift (.cons mainSort_blk23_lift (.cons mainSort_blk24_lift (.cons mainSort_blk25_lift (.cons mainSort_blk26_lift .nil))))))))) (.cons mainSort_blk27_lift (.cons mainSort_blk28_lift (.cons mainSort_blk29_lift (.cons mainSort_blk30_lift (.cons mainSort_blk31_lift (.cons mainSort_blk32_lift (.cons mainSort_blk33_lift (.cons mainSort_blk34_lift (.cons mainSort_blk35_lift (.cons mainSort_blk36_lift .nil)))))))))))) (ListForall2.append_zipIdx 55 (ListForall2.append_zipIdx 46 (.cons mainSort_blk37_lift (.cons mainSort_blk38_lift (.cons mainSort_blk39_lift (.cons mainSort_blk40_lift (.cons mainSort_blk41_lift (.cons mainSort_blk42_lift (.cons mainSort_blk43_lift (.cons mainSort_blk44_lift (.cons mainSort_blk45_lift .nil))))))))) (.cons mainSort_blk46_lift (.cons mainSort_blk47_lift (.cons mainSort_blk48_lift (.cons mainSort_blk49_lift (.cons mainSort_blk50_lift (.cons mainSort_blk51_lift (.cons mainSort_blk52_lift (.cons mainSort_blk53_lift (.cons mainSort_blk54_lift .nil)))))))))) (ListForall2.append_zipIdx 64 (.cons mainSort_blk55_lift (.cons mainSort_blk56_lift (.cons mainSort_blk57_lift (.cons mainSort_blk58_lift (.cons mainSort_blk59_lift (.cons mainSort_blk60_lift (.cons mainSort_blk61_lift (.cons mainSort_blk62_lift (.cons mainSort_blk63_lift .nil))))))))) (.cons mainSort_blk64_lift (.cons mainSort_blk65_lift (.cons mainSort_blk66_lift (.cons mainSort_blk67_lift (.cons mainSort_blk68_lift (.cons mainSort_blk69_lift (.cons mainSort_blk70_lift (.cons mainSort_blk71_lift (.cons mainSort_blk72_lift (.cons mainSort_blk73_lift .nil)))))))))))))

theorem mainSort_all64 : mainSortHints.allBlockIn64 = true := by
  decide +kernel

theorem mainSort_relocs_eq : mainSortAtom.relocs = [{ offset := 0x50, kind := .call26, target := .sym "memset" false, addend := 0 }, { offset := 0x458, kind := .call26, target := .atom mainQSort3AtomId 0, addend := 0 }, { offset := 0x47c, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x484, kind := .adrpHi21, target := .atom str1_1_offebAtomId 0, addend := 0 }, { offset := 0x488, kind := .addLo12, target := .atom str1_1_offebAtomId 0, addend := 0 }, { offset := 0x48c, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x49c, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x4bc, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x5e4, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x6a0, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x6d8, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x6dc, kind := .adrpHi21, target := .atom str1_1_offc9AtomId 0, addend := 0 }, { offset := 0x6e0, kind := .addLo12, target := .atom str1_1_offc9AtomId 0, addend := 0 }, { offset := 0x6e4, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x6f0, kind := .call26, target := .sym "fwrite" false, addend := 0 }, { offset := 0x6f8, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x6fc, kind := .adrpHi21, target := .atom str1_1_off5cAtomId 0, addend := 0 }, { offset := 0x700, kind := .addLo12, target := .atom str1_1_off5cAtomId 0, addend := 0 }, { offset := 0x704, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x710, kind := .call26, target := .sym "fwrite" false, addend := 0 }, { offset := 0x718, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x720, kind := .adrpHi21, target := .atom str1_1_off11bAtomId 0, addend := 0 }, { offset := 0x724, kind := .addLo12, target := .atom str1_1_off11bAtomId 0, addend := 0 }, { offset := 0x728, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x750, kind := .jump26, target := .sym "fprintf" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom mainQSort3AtomId 0 => [0x458]
--   .sym "BZ2_bz__AssertH__fail" false => [0x4bc, 0x5e4, 0x6a0]
--   .sym "fprintf" false => [0x49c, 0x750]
--   .sym "fwrite" false => [0x6f0, 0x710]
--   .sym "memset" false => [0x50]
theorem mainSort_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x50, 0x458, 0x49c, 0x4bc, 0x5e4, 0x6a0, 0x6f0, 0x710, 0x750], pl.veneerAt mainSortAtom.id off = none) :
    ∀ r ∈ mainSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt mainSortAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (mainSortAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x50, 0x458, 0x49c, 0x4bc, 0x5e4, 0x6a0, 0x6f0, 0x710, 0x750].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem mainSort_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt mainSortAtom.id off = none)
    (hoffs : (mainSortAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ mainSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt mainSortAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.mainSort
